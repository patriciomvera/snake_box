import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 841863304062557165278745624596)) (.fork (leaf 4588025) (leaf 4522433))) (.fork (.fork (leaf 46734412128261) (leaf 4440547)) (.fork (leaf 4489617) (leaf 101716973625397)))) (.fork (.fork (.fork (leaf 39729766433) (leaf 138003676356763)) (.fork (leaf 83022725570691) (leaf 121509793849541))) (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 121506572230805)) (.fork (leaf 747768376060085868192602603558) (leaf 85214231748627))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 56007327)) (.fork (leaf 136902151184565) (leaf 44562194537))) (.fork (.fork (leaf 68723570810925) (leaf 442166977231)) (.fork (leaf 57842559) (leaf 72022508068867)))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 141304224768221)) (.fork (leaf 62129454243881) (leaf 52615184480))) (.fork (.fork (leaf 131407143526599) (leaf 55597677)) (.fork (leaf 42548682827) (leaf 53418339))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 18 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bothC h 51 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 7 14 5 (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(monoC true 16 5 (by decide))⟩,⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 4 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 1228109365533442170262822191216)) (.fork (leaf 470490374939) (leaf 97318524526761))) (.fork (.fork (leaf 136903762043033) (leaf 107211444477955)) (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979)))) (.fork (.fork (.fork (leaf 139104396091565) (leaf 86322065858587)) (.fork (leaf 462973264647) (leaf 140200551768223))) (.fork (.fork (leaf 9328181252) (leaf 54516201)) (.fork (leaf 132505178595529) (leaf 931005867666333557036501762136))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 72018749857795)) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (.fork (leaf 125908377247941) (leaf 51004375112)) (.fork (leaf 1198399711211152762293703704676) (leaf 4473269)))) (.fork (.fork (.fork (leaf 41206341687) (leaf 434381398715)) (.fork (leaf 105014166282395) (leaf 57236277))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 141304358904001)) (.fork (leaf 87421576536091) (leaf 59930162339885))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 2 4 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(monoC true 25 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 56318661)) (.fork (leaf 103915996946589) (leaf 4391265))) (.fork (.fork (leaf 689) (leaf 113811198713999)) (.fork (leaf 443912020691) (leaf 62127843434513)))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 475457037097)) (.fork (leaf 54225993848) (leaf 135804115935383))) (.fork (.fork (leaf 55794309) (leaf 4407735)) (.fork (leaf 43219853397) (leaf 440421933773))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩,⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 472101184289)) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065))) (.fork (.fork (leaf 4473219) (leaf 4538825)) (.fork (leaf 56728311) (leaf 4399639)))) (.fork (.fork (.fork (leaf 125909316427875) (leaf 54860307)) (.fork (leaf 95119231787051) (leaf 137997098901563))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 58384713)) (.fork (leaf 4440491) (leaf 139105066770555))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 35 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 130307766132963)) (.fork (leaf 85222285795459) (leaf 99516876496949))) (.fork (.fork (leaf 601) (leaf 911196409186092210184163819568)) (.fork (leaf 4506095) (leaf 4489629)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 460020114175)) (.fork (leaf 673) (leaf 54139323))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 44535523155985)) (.fork (leaf 140204444672183) (leaf 89618989211651))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 113812943986823)) (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579))) (.fork (.fork (leaf 42817151055) (leaf 53598585)) (.fork (leaf 1138971334737397541162416439372) (leaf 4506097)))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 470893077275)) (.fork (leaf 132503030833321) (leaf 67626072629275))) (.fork (.fork (leaf 99509627953203) (leaf 136903762026649)) (.fork (leaf 107213323526147) (leaf 102815008776219))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 5 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 141304358510783) (leaf 4563499)) (.fork (leaf 54696447) (leaf 132505178579145))) (.fork (.fork (leaf 4489723) (leaf 4374807)) (.fork (leaf 51809779796) (leaf 4588005)))) (.fork (.fork (.fork (leaf 55450203) (leaf 42145980485)) (.fork (leaf 110511187370119) (leaf 435992208065))) (.fork (.fork (leaf 114912723574861) (leaf 57285435)) (.fork (leaf 4407727) (leaf 141304224686273))))) :=
  ⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(incC true 3 7 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 62125695672337) (leaf 16079800114231795843)) (.fork (leaf 62129454063689) (leaf 4456857))) (.fork (.fork (leaf 56367819) (leaf 106115691307167)) (.fork (leaf 124801751244899) (leaf 54352341)))) (.fork (.fork (.fork (leaf 4587983) (leaf 62127843418129)) (.fork (leaf 1242968575382764907675556429942) (leaf 100616656707719))) (.fork (.fork (leaf 476933612333) (leaf 131404458746027)) (.fork (leaf 140204578889951) (leaf 15976165094388424707))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 106115288719541)) (.fork (leaf 43756789853) (leaf 67624059232283))) (.fork (.fork (leaf 4407775) (leaf 94018647187587)) (.fork (leaf 4571523) (leaf 4440523)))) (.fork (.fork (.fork (leaf 4538779) (leaf 48453926946)) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 137996964618299) (leaf 1049843277505555235159850156072)) (.fork (leaf 4571561) (leaf 139105067229307))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4571585) (leaf 49796268086)) (.fork (leaf 4506083) (leaf 4538769))) (.fork (.fork (leaf 55220799) (leaf 134702591025205)) (.fork (leaf 40132468775) (leaf 138003407790235)))) (.fork (.fork (.fork (leaf 4407791) (leaf 1020129090227928585098253926428)) (.fork (leaf 57056031) (leaf 85216110829595))) (.fork (.fork (leaf 136905372803241) (leaf 119307280507017)) (.fork (leaf 18143082831881) (leaf 136901614280873))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 44964896879) (leaf 442301211343)) (.fork (leaf 4440533) (leaf 55614063))) (.fork (.fork (leaf 42682916941) (leaf 31339772813353)) (.fork (leaf 53565813) (leaf 1138976170883397857448144502860)))) (.fork (.fork (.fork (leaf 4424177) (leaf 88521357598865)) (.fork (leaf 57465681) (leaf 132503030849709))) (.fork (.fork (leaf 67626206978075) (leaf 107211712913411)) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))))) :=
  ⟨⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(incC true 7 14 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 120407060602907)) (.fork (leaf 56548065) (leaf 4374801))) (.fork (.fork (leaf 7194383321030331514884) (leaf 72022507954179)) (.fork (leaf 130303739125805) (leaf 1252872095844639916863203786938)))) (.fork (.fork (.fork (leaf 51407077454) (leaf 453979579121)) (.fork (leaf 42334217707533) (leaf 4571573))) (.fork (.fork (leaf 623) (leaf 92918464454791)) (.fork (leaf 53205321) (leaf 105014032031895))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 15 31 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 62125695672361) (leaf 16516610251866202171)) (.fork (leaf 4473321) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 461496689413) (leaf 106115691372719)) (.fork (leaf 42686259806) (leaf 113811198697607)))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 58203051)) (.fork (leaf 131403384971431) (leaf 4473239))) (.fork (.fork (leaf 457201197817) (leaf 4522423)) (.fork (leaf 55528894341157) (leaf 4587981))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 106113677861009)) (.fork (leaf 57662313) (leaf 4473267))) (.fork (.fork (leaf 575) (leaf 4530727)) (.fork (leaf 140203907735727) (leaf 4440475)))) (.fork (.fork (.fork (leaf 464852542219) (leaf 48051224604)) (.fork (leaf 127008828317795) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 54909465) (leaf 137997233119323)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 58384725) (leaf 4555179)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 140204578660475) (leaf 117111747322053)) (.fork (leaf 50601672770) (leaf 99516339658901))) (.fork (.fork (leaf 55269957) (leaf 14844279480323)) (.fork (leaf 1079557465668652625655670014100) (leaf 4972718)))) (.fork (.fork (.fork (leaf 53008689) (leaf 112713566101581)) (.fork (leaf 911196409186092210184164016208) (leaf 112707257344069))) (.fork (.fork (leaf 4571549) (leaf 57105189)) (.fork (leaf 85218258542619) (leaf 128107132035271))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (dblC h 22 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 15940171481205268579)) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (.fork (leaf 45636067449) (leaf 113809185431687)) (.fork (leaf 443643552467) (leaf 124805644050563)))) (.fork (.fork (.fork (leaf 58022805) (leaf 127007083520135)) (.fork (leaf 53823291506) (leaf 641))) (.fork (.fork (leaf 128106594902153) (leaf 4588017)) (.fork (leaf 88521223381137) (leaf 57613155))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 22541129293829) (leaf 132503030833297)) (.fork (leaf 4522497) (leaf 4432411))) (.fork (.fork (leaf 4456905) (leaf 120406926319643)) (.fork (leaf 464449839883) (leaf 129207986053219)))) (.fork (.fork (.fork (leaf 448207512287) (leaf 137997098901619)) (.fork (leaf 72020360519683) (leaf 4588027))) (.fork (.fork (leaf 52212482138) (leaf 631)) (.fork (leaf 110511187435657) (leaf 437334549187))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 121509793800269) (leaf 68727597867061)) (.fork (leaf 1228113899115946189564484649072) (leaf 4407711))) (.fork (.fork (leaf 4506031) (leaf 141303956250817)) (.fork (leaf 76425118900227) (leaf 138004481728715)))) (.fork (.fork (.fork (leaf 4538777) (leaf 53331750035473)) (.fork (leaf 105015642808479) (leaf 124801482776611))) (.fork (.fork (leaf 132505178595533) (leaf 100617059360903)) (.fork (leaf 58399683) (leaf 11545476112387))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 96218744217647) (leaf 140204578824383)) (.fork (leaf 85214097530891) (leaf 16079734143533146123))) (.fork (.fork (leaf 132506789388457) (leaf 655)) (.fork (leaf 67623924883483) (leaf 112711552868493)))) (.fork (.fork (.fork (leaf 53959077) (leaf 1030033819615609698666218127392)) (.fork (leaf 473577759523) (leaf 99517816021045))) (.fork (.fork (leaf 583) (leaf 101716972740661)) (.fork (leaf 83022322917507) (leaf 1223161534422098876556561989742))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 88521223397517) (leaf 56908557)) (.fork (leaf 4424129) (leaf 48856629288))) (.fork (.fork (leaf 133605897822307) (leaf 55073325)) (.fork (leaf 4497955) (leaf 4424105)))) (.fork (.fork (.fork (leaf 58384761) (leaf 4555177)) (.fork (leaf 140204713140347) (leaf 4555201))) (.fork (.fork (leaf 4473315) (leaf 4506001)) (.fork (leaf 101716973494325) (leaf 593))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 1223161534459014884902752075886)) (.fork (leaf 121506572230797) (leaf 105015105871919))) (.fork (.fork (leaf 4432411) (leaf 747768374289135386171611070478)) (.fork (leaf 70926889525345) (leaf 85214231748619)))) (.fork (.fork (.fork (leaf 101716973658265) (leaf 665)) (.fork (leaf 473846227747) (leaf 72022508199939))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 66527500755017)) (.fork (leaf 52883652708) (leaf 100615985488007))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [17, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 455456154355) (leaf 635)) (.fork (leaf 437603017411) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 4538783) (leaf 57449295)) (.fork (leaf 106114751783085) (leaf 80823433846787)))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767)) (.fork (leaf 16516663028425121947) (leaf 132507057627309))) (.fork (.fork (leaf 86322065793051) (leaf 56531679)) (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 80814775779332) (leaf 54532587)))))) :=
  ⟨⟨⟨⟨(incC true 16 32 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(monoC true 10 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 72019286728707)) (.fork (leaf 103915460059181) (leaf 138004481663099))) (.fork (.fork (leaf 134705007239381) (leaf 940910596906454227163330347068)) (.fork (leaf 55401045) (leaf 24740152582149)))) (.fork (.fork (.fork (leaf 4522421) (leaf 615)) (.fork (leaf 767577834835439090877182820374) (leaf 139103053652125))) (.fork (.fork (leaf 434515632827) (leaf 114912724033613)) (.fork (leaf 102814739554331) (leaf 68726792233005))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 139100905971885) (leaf 124801482793059)) (.fork (leaf 5014110) (leaf 96217938911367))) (.fork (.fork (leaf 4407759) (leaf 53331750395977)) (.fork (leaf 99517413531813) (leaf 58186665)))) (.fork (.fork (.fork (leaf 105015105904807) (leaf 141304358985975)) (.fork (leaf 62129453998121) (leaf 54494462076))) (.fork (.fork (leaf 4407703) (leaf 457066963705)) (.fork (leaf 645) (leaf 53778831))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 4506061)) (.fork (leaf 138005018599603) (leaf 57645927))) (.fork (.fork (leaf 40134925950981) (leaf 4407731)) (.fork (leaf 569) (leaf 4497955)))) (.fork (.fork (.fork (leaf 4587977) (leaf 1015176725534081272640691126410)) (.fork (leaf 464718308107) (leaf 46732801122309))) (.fork (.fork (leaf 54876693) (leaf 137997233119347)) (.fork (leaf 58384717) (leaf 4489643))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 140204578857083) (leaf 124808194449539)) (.fork (leaf 57731273482279) (leaf 134705812644067))) (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 40669405231) (leaf 965653078595662189055595044870)))) (.fork (.fork (.fork (leaf 52822711) (leaf 911196408632676376074215096368)) (.fork (leaf 4522397) (leaf 57088803))) (.fork (.fork (leaf 105015105675311) (leaf 85216110796811)) (.fork (leaf 128106595147973) (leaf 67627146567723))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 16408510665058967587) (leaf 56171187)) (.fork (leaf 138001394393243) (leaf 45501833335))) (.fork (.fork (leaf 87420906365063) (leaf 443509318355)) (.fork (leaf 1143928535060736335292688089166) (leaf 53331750412361)))) (.fork (.fork (.fork (leaf 4538785) (leaf 58006419)) (.fork (leaf 4555181) (leaf 4440573))) (.fork (.fork (leaf 4587989) (leaf 127008023060679)) (.fork (leaf 1084509830362490931464203714614) (leaf 639))))) :=
  ⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel)),(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel)),(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4530727)) (.fork (leaf 106114751766673) (leaf 53332555767885))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 136904835801289)) (.fork (leaf 16480616639220310139) (leaf 120407194820635)))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 4407743)) (.fork (leaf 46843117578) (leaf 448073278175))) (.fork (.fork (leaf 114912724066449) (leaf 141303956283625)) (.fork (leaf 4407719) (leaf 58384685))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(incC true 11 22 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel)),(endC h 21 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 130304007577645) (leaf 4522491)) (.fork (leaf 51944013910) (leaf 87421443301511))) (.fork (.fork (leaf 629) (leaf 110512261111943)) (.fork (leaf 436126442177) (leaf 130306960629957)))) (.fork (.fork (.fork (leaf 822024830477183337389646970892) (leaf 122608365592731)) (.fork (leaf 138004616012003) (leaf 4473241))) (.fork (.fork (leaf 140200686117039) (leaf 124802288115811)) (.fork (leaf 445254361817) (leaf 114912858317001))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 62128917192777) (leaf 4407799)) (.fork (leaf 58383297) (leaf 105015105904687))) (.fork (.fork (leaf 140204578889919) (leaf 96214716899343)) (.fork (leaf 70927023743073) (leaf 85214231765019)))) (.fork (.fork (.fork (leaf 15971660945005240323) (leaf 136905372803301)) (.fork (leaf 55958169) (leaf 101717107974313))) (.fork (.fork (leaf 653) (leaf 67624193450011)) (.fork (leaf 4456927) (.fork (leaf 111610833232003) (leaf 53942691)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 134705544077493) (leaf 4596271)) (.fork (leaf 4571547) (leaf 56892171))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 42336097181701)) (.fork (leaf 129207851311203) (leaf 55056939)))) (.fork (.fork (.fork (leaf 137996964552795) (leaf 4391251)) (.fork (leaf 4456953) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 139105067163771)) (.fork (leaf 95115071070253) (leaf 4596271))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 4571537)) (.fork (leaf 103915996749877) (leaf 599))) (.fork (.fork (leaf 91819355463811) (leaf 911196409186092209084383756336)) (.fork (leaf 112707257376845) (leaf 4456943)))) (.fork (.fork (.fork (leaf 96218475782191) (leaf 53332287332425)) (.fork (leaf 67627280851043) (leaf 132506789159081))) (.fork (.fork (leaf 56138415) (leaf 136901614280857)) (.fork (leaf 871577492225609516479488393296) (leaf 671))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 473980461859)) (.fork (leaf 4440493) (leaf 139105067180253))) (.fork (.fork (leaf 118211393167559) (leaf 57731273269289)) (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174)))) (.fork (.fork (.fork (leaf 5218380) (leaf 53582199)) (.fork (leaf 1138976170883411369896696709196) (leaf 4456945))) (.fork (.fork (leaf 106113677910169) (leaf 470758843163)) (.fork (leaf 106114751766697) (leaf 89620063739907))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 16476099295160590435)) (.fork (leaf 139104127393965) (leaf 87421577486363))) (.fork (.fork (leaf 125909315919971) (leaf 46440415236)) (.fork (leaf 54680061) (leaf 97318390243373)))) (.fork (.fork (.fork (leaf 4407803) (leaf 56630151028807)) (.fork (leaf 4506085) (leaf 55433817))) (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 110510650499207)) (.fork (leaf 435857973953) (leaf 121510062301261))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57269049) (leaf 1064700371882249584611865968782)) (.fork (leaf 141304224751809) (leaf 16512106102483017787))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4506089)) (.fork (leaf 56351433) (leaf 106115691372703)))) (.fork (.fork (.fork (leaf 5218911) (leaf 113811198828687)) (.fork (leaf 54335955) (leaf 4506063))) (.fork (.fork (leaf 62128917192781) (leaf 96218610196615)) (.fork (leaf 476799378221) (leaf 15976151900248694787))))) :=
  ⟨⟨⟨⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 10 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4522391) (leaf 55827081)) (.fork (leaf 43488321625) (leaf 1183547452611514839356069757022))) (.fork (.fork (leaf 85221614641283) (leaf 440690401997)) (.fork (leaf 136905641074869) (leaf 472369652513)))) (.fork (.fork (.fork (leaf 38655893521) (leaf 4538755)) (.fork (leaf 114912858317003) (leaf 132507191861423))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 48185458718)) (.fork (leaf 54431396159491) (leaf 127008828055651))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 137997233119291)) (.fork (leaf 1247920940039705221737177612408) (leaf 1049843277800734667185996234792))) (.fork (.fork (leaf 4571563) (leaf 140204578398331)) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261)))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 130307497681093)) (.fork (leaf 117110136316053) (leaf 14844413698051))) (.fork (.fork (leaf 4424117) (leaf 53002939)) (.fork (leaf 121510062301381) (leaf 88521357615255))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 467805692693) (leaf 66526963769417)) (.fork (leaf 141304358969537) (leaf 26941189365777))) (.fork (.fork (leaf 62129722466349) (leaf 15935667331822084195)) (.fork (leaf 1208304440598833875863278518376) (leaf 1010224360840251973481186525208)))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 681)) (.fork (leaf 96217938927759) (leaf 54172095))) (.fork (.fork (leaf 62128917192783) (leaf 124805778268291)) (.fork (leaf 475322802985) (leaf 4522493))))) :=
  ⟨⟨⟨⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel)),(monoC true 8 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(incC true 29 59 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 55777923) (leaf 43085619283)) (.fork (leaf 66524279119913) (leaf 53746059))) (.fork (.fork (leaf 4424141) (leaf 138005152948451)) (.fork (leaf 106113677893785) (leaf 40133315338245)))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 4555265)) (.fork (leaf 136903761928345) (leaf 4440451))) (.fork (.fork (leaf 4473289) (leaf 56711925)) (.fork (leaf 47245819920) (leaf 133606032564323))))) :=
  ⟨⟨⟨⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54729219) (leaf 132505178579089)) (.fork (leaf 137997098901611) (leaf 58384695))) (.fork (.fork (leaf 72022508003331) (leaf 141304224768245)) (.fork (leaf 4440517) (leaf 66528037642343)))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 100615582834823)) (.fork (leaf 42414448713) (leaf 110512261177481))) (.fork (.fork (leaf 53401953) (leaf 130305886822477)) (.fork (leaf 80823165411331) (leaf 62129856897103))))) :=
  ⟨⟨⟨⟨(monoC true 11 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 4 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 4571545)) (.fork (leaf 56498907) (leaf 140200551833775))) (.fork (.fork (leaf 124802288148579) (leaf 133)) (.fork (leaf 114912858316945) (leaf 62128917192721)))) (.fork (.fork (.fork (leaf 478410187567) (leaf 37933755179011)) (.fork (leaf 131403384971311) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 70926889590897) (leaf 85216110813211)) (.fork (leaf 4407751) (leaf 16084264681195659291))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 112711552966797) (leaf 442032743119)) (.fork (leaf 4440565) (leaf 57826173)))) (.fork (.fork (.fork (leaf 134702322573365) (leaf 134702322065461)) (.fork (leaf 91818415939715) (leaf 121506840682651))) (.fork (.fork (leaf 466194883345) (leaf 4456897)) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 23 47 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 451160662759) (leaf 139105066262651)) (.fork (leaf 4522489) (leaf 4456873))) (.fork (.fork (leaf 58384765) (leaf 1138976170883411369896294056012)) (.fork (leaf 470624609051) (leaf 97318524526737)))) (.fork (.fork (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800)) (.fork (leaf 62129856700463) (leaf 16512158879041937563))) (.fork (.fork (leaf 102814874558491) (leaf 463107498759)) (.fork (leaf 734096635537178628) (leaf 54548973))))) :=
  ⟨⟨⟨⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 61 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1044890913106860332580175134758) (leaf 58384657)) (.fork (leaf 72020360470531) (leaf 95119232573485))) (.fork (.fork (leaf 138004481400955) (leaf 4243757)) (.fork (leaf 1119166712108022117865006071876) (leaf 4440549)))) (.fork (.fork (.fork (leaf 55417431) (leaf 4555189)) (.fork (leaf 41743278143) (leaf 84122371432583))) (.fork (.fork (leaf 53188935) (leaf 53328528777233)) (.fork (leaf 130306960662733) (leaf 57252663))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 15 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 141304224751857) (leaf 26941055115281)) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))) (.fork (.fork (leaf 124801751228515) (leaf 5014111)) (.fork (leaf 113810124955783) (leaf 54319569)))) (.fork (.fork (.fork (leaf 4456911) (leaf 62127843418185)) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117))) (.fork (.fork (leaf 476665144109) (leaf 96218744414351)) (.fork (leaf 141304358985967) (leaf 1124119076801887445271303995462))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54628696190) (leaf 55810695)) (.fork (leaf 4473271) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 440556167885) (leaf 29140078338053)) (.fork (leaf 4538829) (leaf 139104933028021)))) (.fork (.fork (.fork (leaf 472235418401) (leaf 4440499)) (.fork (leaf 38521659407) (leaf 99513654517813))) (.fork (.fork (leaf 4505987) (leaf 1134023806189564056888371396682)) (.fork (leaf 140203907735759) (.fork (leaf 4407707) (leaf 54893079)))))) :=
  ⟨⟨⟨⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 6 13 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 27 55 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 137997233119339) (leaf 4506027)) (.fork (leaf 140204578791547) (leaf 688339999733882083300511727622))) (.fork (.fork (leaf 124808731320451) (leaf 65428391780451)) (.fork (leaf 50467438656) (leaf 128108474425541)))) (.fork (.fork (.fork (leaf 134702322327605) (leaf 4972590)) (.fork (leaf 4407687) (leaf 432904823479))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 4538781)) (.fork (leaf 467671458581) (leaf 131404458745903))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 141304358969585) (leaf 26941189365801)) (.fork (leaf 136905775325399) (leaf 62129722662957))) (.fork (.fork (leaf 16404006515675783203) (leaf 1208304440340565946931072008296)) (.fork (leaf 460154348287) (leaf 138001528610971)))) (.fork (.fork (.fork (leaf 679) (leaf 96216999387271)) (.fork (leaf 54155709) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 62127843434569) (leaf 136905775440055)) (.fork (leaf 475188568873) (leaf 4571565))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,⟨(incC true 29 59 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 53689057392)) (.fork (leaf 455858856691) (leaf 43433863553039))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249)))) (.fork (.fork (.fork (leaf 132504104607917) (leaf 4407683)) (.fork (leaf 16476112489837125755) (leaf 56695539))) (.fork (.fork (leaf 127008962797667) (leaf 54712833)) (.fork (leaf 137997233135739) (leaf 141303956283609))))) :=
  ⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 58384687) (leaf 72019286777859)) (.fork (leaf 4555259) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 100615985504407) (leaf 42280214599)) (.fork (leaf 4440541) (leaf 92919001391241)))) (.fork (.fork (.fork (leaf 53385567) (leaf 121509793800333)) (.fork (leaf 1025081454921766890906921844766) (leaf 138004750229731))) (.fork (.fork (leaf 4522393) (leaf 140200686117023)) (.fork (leaf 124801482776643) (leaf 54368727))))) :=
  ⟨⟨⟨⟨(endC h 22 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 4 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),(monoC true 9 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 53331750363153) (leaf 4456951)) (.fork (leaf 127004935774343) (leaf 478275953455))) (.fork (.fork (leaf 140204578824415) (leaf 85214097530899)) (.fork (leaf 119311441666247) (leaf 16084238292916330507)))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 55974555)) (.fork (leaf 101717107974297) (leaf 43891023967))) (.fork (.fork (leaf 95118293082253) (leaf 441898509007)) (.fork (leaf 1238016210762704572061983604852) (leaf 57809787))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 39058595863) (leaf 88521223397525)) (.fork (leaf 466060649233) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)) (.fork (leaf 451026428647) (leaf 137996964552763)))) (.fork (.fork (.fork (leaf 4473337) (leaf 1049828770395719859609753681960)) (.fork (leaf 58384753) (leaf 4407723))) (.fork (.fork (leaf 139105067032699) (leaf 124807791796355)) (.fork (leaf 4588003) (leaf 85222151577731))))) :=
  ⟨⟨⟨⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,⟨(incC true 23 47 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 55237185) (leaf 134702859460661)) (.fork (leaf 53332690001999) (leaf 40266702889))) (.fork (.fork (leaf 109411541508227) (leaf 52642485)) (.fork (leaf 130306960629963) (leaf 911196409186092210183895384112)))) (.fork (.fork (.fork (leaf 4440477) (leaf 57072417)) (.fork (leaf 66526963769429) (leaf 4260143))) (.fork (.fork (leaf 70926621089889) (leaf 85216110796819)) (.fork (leaf 136904835670185) (leaf 56154801))))) :=
  ⟨⟨⟨⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 45099130993) (leaf 62127843434573)) (.fork (leaf 57990033) (leaf 76424849481731))) (.fork (.fork (leaf 4489645) (leaf 1257824460501553204927940493436)) (.fork (leaf 53286355050) (leaf 127008828350631)))) (.fork (.fork (.fork (leaf 55630449) (leaf 66524279136309)) (.fork (leaf 1138976170440675999679115264076) (leaf 4489713))) (.fork (.fork (leaf 97318390276241) (leaf 1267728283084220674327277469824)) (.fork (leaf 119311307448473) (.fork (leaf 107212249784323) (leaf 61029808201775)))))) :=
  ⟨⟨⟨⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 87421577420827) (leaf 14844950634499)) (.fork (leaf 127008827564131) (leaf 46574649350))) (.fork (.fork (leaf 4440571) (leaf 114912724066501)) (.fork (leaf 4555237) (leaf 454113813233)))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 92919001325703)) (.fork (leaf 53221707) (leaf 130306155323469))) (.fork (.fork (leaf 105014032031887) (leaf 16084304263614980227)) (.fork (leaf 461630923525) (leaf 673482905652448238364382052364))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,⟨(incC true 20 41 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 985462537371051437238592258062)) (.fork (leaf 445120127705) (leaf 4538831))) (.fork (.fork (leaf 53331750395921) (leaf 1242968575382764907675556167798)) (.fork (leaf 127005338443943) (leaf 58219437)))) (.fork (.fork (.fork (leaf 105015105904783) (leaf 53332287348821)) (.fork (leaf 70927023808609) (leaf 15971647750865510403))) (.fork (.fork (leaf 136904835915945) (leaf 4538775)) (.fork (leaf 649) (leaf 85221748859011))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 577)) (.fork (leaf 4563499) (leaf 4522395))) (.fork (.fork (leaf 56875785) (leaf 1109271653573455062323789299776)) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)))) (.fork (.fork (.fork (leaf 55040553) (leaf 137996964618331)) (.fork (leaf 1049843277800703140339202981928) (leaf 58384737))) (.fork (.fork (leaf 138005018534011) (leaf 97318389293101)) (.fork (leaf 125908377215173) (leaf 65427854876743))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 23 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 134705544192197) (leaf 117110136348821)) (.fork (leaf 4440501) (leaf 121510330736797))) (.fork (.fork (leaf 53025075) (leaf 112707257475149)) (.fork (leaf 88521357615247) (leaf 62125695688749)))) (.fork (.fork (.fork (leaf 86322064891931) (leaf 128107668906183)) (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605))) (.fork (.fork (leaf 46173003905) (leaf 113810124972175)) (.fork (leaf 443777786579) (leaf 53331750412305))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 2 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 4268551) (leaf 4555261))) (.fork (.fork (leaf 119311441272983) (leaf 643)) (.fork (leaf 140202699514015) (leaf 53762445)))) (.fork (.fork (.fork (leaf 4440525) (leaf 138005287166179)) (.fork (leaf 57629541) (leaf 4465183))) (.fork (.fork (leaf 4506057) (leaf 120406926254107)) (.fork (leaf 464584073995) (leaf 47380054034))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 125909316690019) (leaf 137997098901595)) (.fork (leaf 836910939368709853920291733522) (leaf 4571559))) (.fork (.fork (leaf 72020360585219) (leaf 130304812884013)) (.fork (leaf 141304224768237) (leaf 62129454243913)))) (.fork (.fork (.fork (leaf 633) (leaf 110512261243017)) (.fork (leaf 437468783299) (leaf 112713163448397))) (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 99517815234611))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 89619258433539)) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071))) (.fork (.fork (leaf 16408563441617887363) (leaf 132507057823917)) (.fork (leaf 87421711769627) (leaf 56515293)))) (.fork (.fork (.fork (leaf 4260113) (leaf 1105924)) (.fork (leaf 4407695) (leaf 54499815))) (.fork (.fork (leaf 127005338427527) (leaf 7129)) (.fork (leaf 105015105872015) (leaf 70926889590881))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel)),(limitC h true)⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 16079760531812474907) (leaf 136904835899561)) (.fork (leaf 106115288703129) (leaf 53975463))) (.fork (.fork (leaf 4473333) (leaf 473711993635)) (.fork (leaf 103916265447477) (leaf 138003542139035)))) (.fork (.fork (.fork (leaf 109410601984131) (leaf 56924943)) (.fork (leaf 4489665) (leaf 49259331630))) (.fork (.fork (leaf 4407779) (leaf 4456849)) (.fork (leaf 55089711) (.fork (leaf 841863304062557166928214392852) (leaf 4473257)))))) :=
  ⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 841863304062557165278745624596)) (.fork (leaf 4588025) (leaf 4522433))) (.fork (.fork (leaf 46734412128261) (leaf 4440547)) (.fork (leaf 4489617) (leaf 101716973625397)))) (.fork (.fork (.fork (leaf 39729766433) (leaf 138003676356763)) (.fork (leaf 83022725570691) (leaf 121509793849541))) (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 121506572230805)) (.fork (leaf 747768376060085868192602603558) (leaf 85214231748627))))) (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 56007327)) (.fork (leaf 136902151184565) (leaf 44562194537))) (.fork (.fork (leaf 68723570810925) (leaf 442166977231)) (.fork (leaf 57842559) (leaf 72022508068867)))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 141304224768221)) (.fork (leaf 62129454243881) (leaf 52615184480))) (.fork (.fork (leaf 131407143526599) (leaf 55597677)) (.fork (leaf 42548682827) (leaf 53418339)))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 1228109365533442170262822191216)) (.fork (leaf 470490374939) (leaf 97318524526761))) (.fork (.fork (leaf 136903762043033) (leaf 107211444477955)) (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979)))) (.fork (.fork (.fork (leaf 139104396091565) (leaf 86322065858587)) (.fork (leaf 462973264647) (leaf 140200551768223))) (.fork (.fork (leaf 9328181252) (leaf 54516201)) (.fork (leaf 132505178595529) (leaf 931005867666333557036501762136))))) (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 72018749857795)) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (.fork (leaf 125908377247941) (leaf 51004375112)) (.fork (leaf 1198399711211152762293703704676) (leaf 4473269)))) (.fork (.fork (.fork (leaf 41206341687) (leaf 434381398715)) (.fork (leaf 105014166282395) (leaf 57236277))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 141304358904001)) (.fork (leaf 87421576536091) (leaf 59930162339885))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 56318661)) (.fork (leaf 103915996946589) (leaf 4391265))) (.fork (.fork (leaf 689) (leaf 113811198713999)) (.fork (leaf 443912020691) (leaf 62127843434513)))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 475457037097)) (.fork (leaf 54225993848) (leaf 135804115935383))) (.fork (.fork (leaf 55794309) (leaf 4407735)) (.fork (leaf 43219853397) (leaf 440421933773))))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 472101184289)) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065))) (.fork (.fork (leaf 4473219) (leaf 4538825)) (.fork (leaf 56728311) (leaf 4399639)))) (.fork (.fork (.fork (leaf 125909316427875) (leaf 54860307)) (.fork (leaf 95119231787051) (leaf 137997098901563))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 58384713)) (.fork (leaf 4440491) (leaf 139105066770555)))))) (.fork (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 130307766132963)) (.fork (leaf 85222285795459) (leaf 99516876496949))) (.fork (.fork (leaf 601) (leaf 911196409186092210184163819568)) (.fork (leaf 4506095) (leaf 4489629)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 460020114175)) (.fork (leaf 673) (leaf 54139323))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 44535523155985)) (.fork (leaf 140204444672183) (leaf 89618989211651))))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 113812943986823)) (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579))) (.fork (.fork (leaf 42817151055) (leaf 53598585)) (.fork (leaf 1138971334737397541162416439372) (leaf 4506097)))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 470893077275)) (.fork (leaf 132503030833321) (leaf 67626072629275))) (.fork (.fork (leaf 99509627953203) (leaf 136903762026649)) (.fork (leaf 107213323526147) (leaf 102815008776219)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358510783) (leaf 4563499)) (.fork (leaf 54696447) (leaf 132505178579145))) (.fork (.fork (leaf 4489723) (leaf 4374807)) (.fork (leaf 51809779796) (leaf 4588005)))) (.fork (.fork (.fork (leaf 55450203) (leaf 42145980485)) (.fork (leaf 110511187370119) (leaf 435992208065))) (.fork (.fork (leaf 114912723574861) (leaf 57285435)) (.fork (leaf 4407727) (leaf 141304224686273))))) (.fork (.fork (.fork (.fork (leaf 62125695672337) (leaf 16079800114231795843)) (.fork (leaf 62129454063689) (leaf 4456857))) (.fork (.fork (leaf 56367819) (leaf 106115691307167)) (.fork (leaf 124801751244899) (leaf 54352341)))) (.fork (.fork (.fork (leaf 4587983) (leaf 62127843418129)) (.fork (leaf 1242968575382764907675556429942) (leaf 100616656707719))) (.fork (.fork (leaf 476933612333) (leaf 131404458746027)) (.fork (leaf 140204578889951) (leaf 15976165094388424707)))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 106115288719541)) (.fork (leaf 43756789853) (leaf 67624059232283))) (.fork (.fork (leaf 4407775) (leaf 94018647187587)) (.fork (leaf 4571523) (leaf 4440523)))) (.fork (.fork (.fork (leaf 4538779) (leaf 48453926946)) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 137996964618299) (leaf 1049843277505555235159850156072)) (.fork (leaf 4571561) (leaf 139105067229307))))) (.fork (.fork (.fork (.fork (leaf 4571585) (leaf 49796268086)) (.fork (leaf 4506083) (leaf 4538769))) (.fork (.fork (leaf 55220799) (leaf 134702591025205)) (.fork (leaf 40132468775) (leaf 138003407790235)))) (.fork (.fork (.fork (leaf 4407791) (leaf 1020129090227928585098253926428)) (.fork (leaf 57056031) (leaf 85216110829595))) (.fork (.fork (leaf 136905372803241) (leaf 119307280507017)) (.fork (leaf 18143082831881) (leaf 136901614280873))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44964896879) (leaf 442301211343)) (.fork (leaf 4440533) (leaf 55614063))) (.fork (.fork (leaf 42682916941) (leaf 31339772813353)) (.fork (leaf 53565813) (leaf 1138976170883397857448144502860)))) (.fork (.fork (.fork (leaf 4424177) (leaf 88521357598865)) (.fork (leaf 57465681) (leaf 132503030849709))) (.fork (.fork (leaf 67626206978075) (leaf 107211712913411)) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))))) (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 120407060602907)) (.fork (leaf 56548065) (leaf 4374801))) (.fork (.fork (leaf 7194383321030331514884) (leaf 72022507954179)) (.fork (leaf 130303739125805) (leaf 1252872095844639916863203786938)))) (.fork (.fork (.fork (leaf 51407077454) (leaf 453979579121)) (.fork (leaf 42334217707533) (leaf 4571573))) (.fork (.fork (leaf 623) (leaf 92918464454791)) (.fork (leaf 53205321) (leaf 105014032031895)))))) (.fork (.fork (.fork (.fork (.fork (leaf 62125695672361) (leaf 16516610251866202171)) (.fork (leaf 4473321) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 461496689413) (leaf 106115691372719)) (.fork (leaf 42686259806) (leaf 113811198697607)))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 58203051)) (.fork (leaf 131403384971431) (leaf 4473239))) (.fork (.fork (leaf 457201197817) (leaf 4522423)) (.fork (leaf 55528894341157) (leaf 4587981))))) (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 106113677861009)) (.fork (leaf 57662313) (leaf 4473267))) (.fork (.fork (leaf 575) (leaf 4530727)) (.fork (leaf 140203907735727) (leaf 4440475)))) (.fork (.fork (.fork (leaf 464852542219) (leaf 48051224604)) (.fork (leaf 127008828317795) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 54909465) (leaf 137997233119323)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 58384725) (leaf 4555179)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578660475) (leaf 117111747322053)) (.fork (leaf 50601672770) (leaf 99516339658901))) (.fork (.fork (leaf 55269957) (leaf 14844279480323)) (.fork (leaf 1079557465668652625655670014100) (leaf 4972718)))) (.fork (.fork (.fork (leaf 53008689) (leaf 112713566101581)) (.fork (leaf 911196409186092210184164016208) (leaf 112707257344069))) (.fork (.fork (leaf 4571549) (leaf 57105189)) (.fork (leaf 85218258542619) (leaf 128107132035271))))) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 15940171481205268579)) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (.fork (leaf 45636067449) (leaf 113809185431687)) (.fork (leaf 443643552467) (leaf 124805644050563)))) (.fork (.fork (.fork (leaf 58022805) (leaf 127007083520135)) (.fork (leaf 53823291506) (leaf 641))) (.fork (.fork (leaf 128106594902153) (leaf 4588017)) (.fork (leaf 88521223381137) (leaf 57613155)))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541129293829) (leaf 132503030833297)) (.fork (leaf 4522497) (leaf 4432411))) (.fork (.fork (leaf 4456905) (leaf 120406926319643)) (.fork (leaf 464449839883) (leaf 129207986053219)))) (.fork (.fork (.fork (leaf 448207512287) (leaf 137997098901619)) (.fork (leaf 72020360519683) (leaf 4588027))) (.fork (.fork (leaf 52212482138) (leaf 631)) (.fork (leaf 110511187435657) (leaf 437334549187))))) (.fork (.fork (.fork (.fork (leaf 121509793800269) (leaf 68727597867061)) (.fork (leaf 1228113899115946189564484649072) (leaf 4407711))) (.fork (.fork (leaf 4506031) (leaf 141303956250817)) (.fork (leaf 76425118900227) (leaf 138004481728715)))) (.fork (.fork (.fork (leaf 4538777) (leaf 53331750035473)) (.fork (leaf 105015642808479) (leaf 124801482776611))) (.fork (.fork (leaf 132505178595533) (leaf 100617059360903)) (.fork (leaf 58399683) (leaf 11545476112387))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 96218744217647) (leaf 140204578824383)) (.fork (leaf 85214097530891) (leaf 16079734143533146123))) (.fork (.fork (leaf 132506789388457) (leaf 655)) (.fork (leaf 67623924883483) (leaf 112711552868493)))) (.fork (.fork (.fork (leaf 53959077) (leaf 1030033819615609698666218127392)) (.fork (leaf 473577759523) (leaf 99517816021045))) (.fork (.fork (leaf 583) (leaf 101716972740661)) (.fork (leaf 83022322917507) (leaf 1223161534422098876556561989742))))) (.fork (.fork (.fork (.fork (leaf 88521223397517) (leaf 56908557)) (.fork (leaf 4424129) (leaf 48856629288))) (.fork (.fork (leaf 133605897822307) (leaf 55073325)) (.fork (leaf 4497955) (leaf 4424105)))) (.fork (.fork (.fork (leaf 58384761) (leaf 4555177)) (.fork (leaf 140204713140347) (leaf 4555201))) (.fork (.fork (leaf 4473315) (leaf 4506001)) (.fork (leaf 101716973494325) (leaf 593)))))) (.fork (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 1223161534459014884902752075886)) (.fork (leaf 121506572230797) (leaf 105015105871919))) (.fork (.fork (leaf 4432411) (leaf 747768374289135386171611070478)) (.fork (leaf 70926889525345) (leaf 85214231748619)))) (.fork (.fork (.fork (leaf 101716973658265) (leaf 665)) (.fork (leaf 473846227747) (leaf 72022508199939))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 66527500755017)) (.fork (leaf 52883652708) (leaf 100615985488007))))) (.fork (.fork (.fork (.fork (leaf 455456154355) (leaf 635)) (.fork (leaf 437603017411) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 4538783) (leaf 57449295)) (.fork (leaf 106114751783085) (leaf 80823433846787)))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767)) (.fork (leaf 16516663028425121947) (leaf 132507057627309))) (.fork (.fork (leaf 86322065793051) (leaf 56531679)) (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 80814775779332) (leaf 54532587))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 72019286728707)) (.fork (leaf 103915460059181) (leaf 138004481663099))) (.fork (.fork (leaf 134705007239381) (leaf 940910596906454227163330347068)) (.fork (leaf 55401045) (leaf 24740152582149)))) (.fork (.fork (.fork (leaf 4522421) (leaf 615)) (.fork (leaf 767577834835439090877182820374) (leaf 139103053652125))) (.fork (.fork (leaf 434515632827) (leaf 114912724033613)) (.fork (leaf 102814739554331) (leaf 68726792233005))))) (.fork (.fork (.fork (.fork (leaf 139100905971885) (leaf 124801482793059)) (.fork (leaf 5014110) (leaf 96217938911367))) (.fork (.fork (leaf 4407759) (leaf 53331750395977)) (.fork (leaf 99517413531813) (leaf 58186665)))) (.fork (.fork (.fork (leaf 105015105904807) (leaf 141304358985975)) (.fork (leaf 62129453998121) (leaf 54494462076))) (.fork (.fork (leaf 4407703) (leaf 457066963705)) (.fork (leaf 645) (leaf 53778831)))))) (.fork (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 4506061)) (.fork (leaf 138005018599603) (leaf 57645927))) (.fork (.fork (leaf 40134925950981) (leaf 4407731)) (.fork (leaf 569) (leaf 4497955)))) (.fork (.fork (.fork (leaf 4587977) (leaf 1015176725534081272640691126410)) (.fork (leaf 464718308107) (leaf 46732801122309))) (.fork (.fork (leaf 54876693) (leaf 137997233119347)) (.fork (leaf 58384717) (leaf 4489643))))) (.fork (.fork (.fork (.fork (leaf 140204578857083) (leaf 124808194449539)) (.fork (leaf 57731273482279) (leaf 134705812644067))) (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 40669405231) (leaf 965653078595662189055595044870)))) (.fork (.fork (.fork (leaf 52822711) (leaf 911196408632676376074215096368)) (.fork (leaf 4522397) (leaf 57088803))) (.fork (.fork (leaf 105015105675311) (leaf 85216110796811)) (.fork (leaf 128106595147973) (leaf 67627146567723))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16408510665058967587) (leaf 56171187)) (.fork (leaf 138001394393243) (leaf 45501833335))) (.fork (.fork (leaf 87420906365063) (leaf 443509318355)) (.fork (leaf 1143928535060736335292688089166) (leaf 53331750412361)))) (.fork (.fork (.fork (leaf 4538785) (leaf 58006419)) (.fork (leaf 4555181) (leaf 4440573))) (.fork (.fork (leaf 4587989) (leaf 127008023060679)) (.fork (leaf 1084509830362490931464203714614) (leaf 639))))) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4530727)) (.fork (leaf 106114751766673) (leaf 53332555767885))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 136904835801289)) (.fork (leaf 16480616639220310139) (leaf 120407194820635)))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 4407743)) (.fork (leaf 46843117578) (leaf 448073278175))) (.fork (.fork (leaf 114912724066449) (leaf 141303956283625)) (.fork (leaf 4407719) (leaf 58384685)))))) (.fork (.fork (.fork (.fork (.fork (leaf 130304007577645) (leaf 4522491)) (.fork (leaf 51944013910) (leaf 87421443301511))) (.fork (.fork (leaf 629) (leaf 110512261111943)) (.fork (leaf 436126442177) (leaf 130306960629957)))) (.fork (.fork (.fork (leaf 822024830477183337389646970892) (leaf 122608365592731)) (.fork (leaf 138004616012003) (leaf 4473241))) (.fork (.fork (leaf 140200686117039) (leaf 124802288115811)) (.fork (leaf 445254361817) (leaf 114912858317001))))) (.fork (.fork (.fork (.fork (leaf 62128917192777) (leaf 4407799)) (.fork (leaf 58383297) (leaf 105015105904687))) (.fork (.fork (leaf 140204578889919) (leaf 96214716899343)) (.fork (leaf 70927023743073) (leaf 85214231765019)))) (.fork (.fork (.fork (leaf 15971660945005240323) (leaf 136905372803301)) (.fork (leaf 55958169) (leaf 101717107974313))) (.fork (.fork (leaf 653) (leaf 67624193450011)) (.fork (leaf 4456927) (.fork (leaf 111610833232003) (leaf 53942691))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705544077493) (leaf 4596271)) (.fork (leaf 4571547) (leaf 56892171))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 42336097181701)) (.fork (leaf 129207851311203) (leaf 55056939)))) (.fork (.fork (.fork (leaf 137996964552795) (leaf 4391251)) (.fork (leaf 4456953) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 139105067163771)) (.fork (leaf 95115071070253) (leaf 4596271))))) (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 4571537)) (.fork (leaf 103915996749877) (leaf 599))) (.fork (.fork (leaf 91819355463811) (leaf 911196409186092209084383756336)) (.fork (leaf 112707257376845) (leaf 4456943)))) (.fork (.fork (.fork (leaf 96218475782191) (leaf 53332287332425)) (.fork (leaf 67627280851043) (leaf 132506789159081))) (.fork (.fork (leaf 56138415) (leaf 136901614280857)) (.fork (leaf 871577492225609516479488393296) (leaf 671)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 473980461859)) (.fork (leaf 4440493) (leaf 139105067180253))) (.fork (.fork (leaf 118211393167559) (leaf 57731273269289)) (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174)))) (.fork (.fork (.fork (leaf 5218380) (leaf 53582199)) (.fork (leaf 1138976170883411369896696709196) (leaf 4456945))) (.fork (.fork (leaf 106113677910169) (leaf 470758843163)) (.fork (leaf 106114751766697) (leaf 89620063739907))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 16476099295160590435)) (.fork (leaf 139104127393965) (leaf 87421577486363))) (.fork (.fork (leaf 125909315919971) (leaf 46440415236)) (.fork (leaf 54680061) (leaf 97318390243373)))) (.fork (.fork (.fork (leaf 4407803) (leaf 56630151028807)) (.fork (leaf 4506085) (leaf 55433817))) (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 110510650499207)) (.fork (leaf 435857973953) (leaf 121510062301261))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57269049) (leaf 1064700371882249584611865968782)) (.fork (leaf 141304224751809) (leaf 16512106102483017787))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4506089)) (.fork (leaf 56351433) (leaf 106115691372703)))) (.fork (.fork (.fork (leaf 5218911) (leaf 113811198828687)) (.fork (leaf 54335955) (leaf 4506063))) (.fork (.fork (leaf 62128917192781) (leaf 96218610196615)) (.fork (leaf 476799378221) (leaf 15976151900248694787))))) (.fork (.fork (.fork (.fork (leaf 4522391) (leaf 55827081)) (.fork (leaf 43488321625) (leaf 1183547452611514839356069757022))) (.fork (.fork (leaf 85221614641283) (leaf 440690401997)) (.fork (leaf 136905641074869) (leaf 472369652513)))) (.fork (.fork (.fork (leaf 38655893521) (leaf 4538755)) (.fork (leaf 114912858317003) (leaf 132507191861423))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 48185458718)) (.fork (leaf 54431396159491) (leaf 127008828055651)))))) (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 137997233119291)) (.fork (leaf 1247920940039705221737177612408) (leaf 1049843277800734667185996234792))) (.fork (.fork (leaf 4571563) (leaf 140204578398331)) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261)))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 130307497681093)) (.fork (leaf 117110136316053) (leaf 14844413698051))) (.fork (.fork (leaf 4424117) (leaf 53002939)) (.fork (leaf 121510062301381) (leaf 88521357615255))))) (.fork (.fork (.fork (.fork (leaf 467805692693) (leaf 66526963769417)) (.fork (leaf 141304358969537) (leaf 26941189365777))) (.fork (.fork (leaf 62129722466349) (leaf 15935667331822084195)) (.fork (leaf 1208304440598833875863278518376) (leaf 1010224360840251973481186525208)))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 681)) (.fork (leaf 96217938927759) (leaf 54172095))) (.fork (.fork (leaf 62128917192783) (leaf 124805778268291)) (.fork (leaf 475322802985) (leaf 4522493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55777923) (leaf 43085619283)) (.fork (leaf 66524279119913) (leaf 53746059))) (.fork (.fork (leaf 4424141) (leaf 138005152948451)) (.fork (leaf 106113677893785) (leaf 40133315338245)))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 4555265)) (.fork (leaf 136903761928345) (leaf 4440451))) (.fork (.fork (leaf 4473289) (leaf 56711925)) (.fork (leaf 47245819920) (leaf 133606032564323))))) (.fork (.fork (.fork (.fork (leaf 54729219) (leaf 132505178579089)) (.fork (leaf 137997098901611) (leaf 58384695))) (.fork (.fork (leaf 72022508003331) (leaf 141304224768245)) (.fork (leaf 4440517) (leaf 66528037642343)))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 100615582834823)) (.fork (leaf 42414448713) (leaf 110512261177481))) (.fork (.fork (leaf 53401953) (leaf 130305886822477)) (.fork (leaf 80823165411331) (leaf 62129856897103)))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 4571545)) (.fork (leaf 56498907) (leaf 140200551833775))) (.fork (.fork (leaf 124802288148579) (leaf 133)) (.fork (leaf 114912858316945) (leaf 62128917192721)))) (.fork (.fork (.fork (leaf 478410187567) (leaf 37933755179011)) (.fork (leaf 131403384971311) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 70926889590897) (leaf 85216110813211)) (.fork (leaf 4407751) (leaf 16084264681195659291))))) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 112711552966797) (leaf 442032743119)) (.fork (leaf 4440565) (leaf 57826173)))) (.fork (.fork (.fork (leaf 134702322573365) (leaf 134702322065461)) (.fork (leaf 91818415939715) (leaf 121506840682651))) (.fork (.fork (leaf 466194883345) (leaf 4456897)) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 451160662759) (leaf 139105066262651)) (.fork (leaf 4522489) (leaf 4456873))) (.fork (.fork (leaf 58384765) (leaf 1138976170883411369896294056012)) (.fork (leaf 470624609051) (leaf 97318524526737)))) (.fork (.fork (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800)) (.fork (leaf 62129856700463) (leaf 16512158879041937563))) (.fork (.fork (leaf 102814874558491) (leaf 463107498759)) (.fork (leaf 734096635537178628) (leaf 54548973))))) (.fork (.fork (.fork (.fork (leaf 1044890913106860332580175134758) (leaf 58384657)) (.fork (leaf 72020360470531) (leaf 95119232573485))) (.fork (.fork (leaf 138004481400955) (leaf 4243757)) (.fork (leaf 1119166712108022117865006071876) (leaf 4440549)))) (.fork (.fork (.fork (leaf 55417431) (leaf 4555189)) (.fork (leaf 41743278143) (leaf 84122371432583))) (.fork (.fork (leaf 53188935) (leaf 53328528777233)) (.fork (leaf 130306960662733) (leaf 57252663)))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224751857) (leaf 26941055115281)) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))) (.fork (.fork (leaf 124801751228515) (leaf 5014111)) (.fork (leaf 113810124955783) (leaf 54319569)))) (.fork (.fork (.fork (leaf 4456911) (leaf 62127843418185)) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117))) (.fork (.fork (leaf 476665144109) (leaf 96218744414351)) (.fork (leaf 141304358985967) (leaf 1124119076801887445271303995462))))) (.fork (.fork (.fork (.fork (leaf 54628696190) (leaf 55810695)) (.fork (leaf 4473271) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 440556167885) (leaf 29140078338053)) (.fork (leaf 4538829) (leaf 139104933028021)))) (.fork (.fork (.fork (leaf 472235418401) (leaf 4440499)) (.fork (leaf 38521659407) (leaf 99513654517813))) (.fork (.fork (leaf 4505987) (leaf 1134023806189564056888371396682)) (.fork (leaf 140203907735759) (.fork (leaf 4407707) (leaf 54893079)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997233119339) (leaf 4506027)) (.fork (leaf 140204578791547) (leaf 688339999733882083300511727622))) (.fork (.fork (leaf 124808731320451) (leaf 65428391780451)) (.fork (leaf 50467438656) (leaf 128108474425541)))) (.fork (.fork (.fork (leaf 134702322327605) (leaf 4972590)) (.fork (leaf 4407687) (leaf 432904823479))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 4538781)) (.fork (leaf 467671458581) (leaf 131404458745903))))) (.fork (.fork (.fork (.fork (leaf 141304358969585) (leaf 26941189365801)) (.fork (leaf 136905775325399) (leaf 62129722662957))) (.fork (.fork (leaf 16404006515675783203) (leaf 1208304440340565946931072008296)) (.fork (leaf 460154348287) (leaf 138001528610971)))) (.fork (.fork (.fork (leaf 679) (leaf 96216999387271)) (.fork (leaf 54155709) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 62127843434569) (leaf 136905775440055)) (.fork (leaf 475188568873) (leaf 4571565)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 53689057392)) (.fork (leaf 455858856691) (leaf 43433863553039))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249)))) (.fork (.fork (.fork (leaf 132504104607917) (leaf 4407683)) (.fork (leaf 16476112489837125755) (leaf 56695539))) (.fork (.fork (leaf 127008962797667) (leaf 54712833)) (.fork (leaf 137997233135739) (leaf 141303956283609))))) (.fork (.fork (.fork (.fork (leaf 58384687) (leaf 72019286777859)) (.fork (leaf 4555259) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 100615985504407) (leaf 42280214599)) (.fork (leaf 4440541) (leaf 92919001391241)))) (.fork (.fork (.fork (leaf 53385567) (leaf 121509793800333)) (.fork (leaf 1025081454921766890906921844766) (leaf 138004750229731))) (.fork (.fork (leaf 4522393) (leaf 140200686117023)) (.fork (leaf 124801482776643) (leaf 54368727))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53331750363153) (leaf 4456951)) (.fork (leaf 127004935774343) (leaf 478275953455))) (.fork (.fork (leaf 140204578824415) (leaf 85214097530899)) (.fork (leaf 119311441666247) (leaf 16084238292916330507)))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 55974555)) (.fork (leaf 101717107974297) (leaf 43891023967))) (.fork (.fork (leaf 95118293082253) (leaf 441898509007)) (.fork (leaf 1238016210762704572061983604852) (leaf 57809787))))) (.fork (.fork (.fork (.fork (leaf 39058595863) (leaf 88521223397525)) (.fork (leaf 466060649233) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)) (.fork (leaf 451026428647) (leaf 137996964552763)))) (.fork (.fork (.fork (leaf 4473337) (leaf 1049828770395719859609753681960)) (.fork (leaf 58384753) (leaf 4407723))) (.fork (.fork (leaf 139105067032699) (leaf 124807791796355)) (.fork (leaf 4588003) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (.fork (leaf 55237185) (leaf 134702859460661)) (.fork (leaf 53332690001999) (leaf 40266702889))) (.fork (.fork (leaf 109411541508227) (leaf 52642485)) (.fork (leaf 130306960629963) (leaf 911196409186092210183895384112)))) (.fork (.fork (.fork (leaf 4440477) (leaf 57072417)) (.fork (leaf 66526963769429) (leaf 4260143))) (.fork (.fork (leaf 70926621089889) (leaf 85216110796819)) (.fork (leaf 136904835670185) (leaf 56154801))))) (.fork (.fork (.fork (.fork (leaf 45099130993) (leaf 62127843434573)) (.fork (leaf 57990033) (leaf 76424849481731))) (.fork (.fork (leaf 4489645) (leaf 1257824460501553204927940493436)) (.fork (leaf 53286355050) (leaf 127008828350631)))) (.fork (.fork (.fork (leaf 55630449) (leaf 66524279136309)) (.fork (leaf 1138976170440675999679115264076) (leaf 4489713))) (.fork (.fork (leaf 97318390276241) (leaf 1267728283084220674327277469824)) (.fork (leaf 119311307448473) (.fork (leaf 107212249784323) (leaf 61029808201775))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421577420827) (leaf 14844950634499)) (.fork (leaf 127008827564131) (leaf 46574649350))) (.fork (.fork (leaf 4440571) (leaf 114912724066501)) (.fork (leaf 4555237) (leaf 454113813233)))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 92919001325703)) (.fork (leaf 53221707) (leaf 130306155323469))) (.fork (.fork (leaf 105014032031887) (leaf 16084304263614980227)) (.fork (leaf 461630923525) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 985462537371051437238592258062)) (.fork (leaf 445120127705) (leaf 4538831))) (.fork (.fork (leaf 53331750395921) (leaf 1242968575382764907675556167798)) (.fork (leaf 127005338443943) (leaf 58219437)))) (.fork (.fork (.fork (leaf 105015105904783) (leaf 53332287348821)) (.fork (leaf 70927023808609) (leaf 15971647750865510403))) (.fork (.fork (leaf 136904835915945) (leaf 4538775)) (.fork (leaf 649) (leaf 85221748859011)))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 577)) (.fork (leaf 4563499) (leaf 4522395))) (.fork (.fork (leaf 56875785) (leaf 1109271653573455062323789299776)) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)))) (.fork (.fork (.fork (leaf 55040553) (leaf 137996964618331)) (.fork (leaf 1049843277800703140339202981928) (leaf 58384737))) (.fork (.fork (leaf 138005018534011) (leaf 97318389293101)) (.fork (leaf 125908377215173) (leaf 65427854876743))))) (.fork (.fork (.fork (.fork (leaf 134705544192197) (leaf 117110136348821)) (.fork (leaf 4440501) (leaf 121510330736797))) (.fork (.fork (leaf 53025075) (leaf 112707257475149)) (.fork (leaf 88521357615247) (leaf 62125695688749)))) (.fork (.fork (.fork (leaf 86322064891931) (leaf 128107668906183)) (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605))) (.fork (.fork (leaf 46173003905) (leaf 113810124972175)) (.fork (leaf 443777786579) (leaf 53331750412305))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 4268551) (leaf 4555261))) (.fork (.fork (leaf 119311441272983) (leaf 643)) (.fork (leaf 140202699514015) (leaf 53762445)))) (.fork (.fork (.fork (leaf 4440525) (leaf 138005287166179)) (.fork (leaf 57629541) (leaf 4465183))) (.fork (.fork (leaf 4506057) (leaf 120406926254107)) (.fork (leaf 464584073995) (leaf 47380054034))))) (.fork (.fork (.fork (.fork (leaf 125909316690019) (leaf 137997098901595)) (.fork (leaf 836910939368709853920291733522) (leaf 4571559))) (.fork (.fork (leaf 72020360585219) (leaf 130304812884013)) (.fork (leaf 141304224768237) (leaf 62129454243913)))) (.fork (.fork (.fork (leaf 633) (leaf 110512261243017)) (.fork (leaf 437468783299) (leaf 112713163448397))) (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 99517815234611)))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 89619258433539)) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071))) (.fork (.fork (leaf 16408563441617887363) (leaf 132507057823917)) (.fork (leaf 87421711769627) (leaf 56515293)))) (.fork (.fork (.fork (leaf 4260113) (leaf 1105924)) (.fork (leaf 4407695) (leaf 54499815))) (.fork (.fork (leaf 127005338427527) (leaf 7129)) (.fork (leaf 105015105872015) (leaf 70926889590881))))) (.fork (.fork (.fork (.fork (leaf 16079760531812474907) (leaf 136904835899561)) (.fork (leaf 106115288703129) (leaf 53975463))) (.fork (.fork (leaf 4473333) (leaf 473711993635)) (.fork (leaf 103916265447477) (leaf 138003542139035)))) (.fork (.fork (.fork (leaf 109410601984131) (leaf 56924943)) (.fork (leaf 4489665) (leaf 49259331630))) (.fork (.fork (leaf 4407779) (leaf 4456849)) (.fork (leaf 55089711) (.fork (leaf 841863304062557166928214392852) (leaf 4473257))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,118368613908542942973959,984185451737702101558333459,120139825651574157971477,984185451792022408108281879,120139825651606370488345,7826605089579885216636440620,7150500046082505088912561639473,15575365796859955,14183886583664692,116193165056885788726,868114404225655702935146579,127596536662731886680,7824188272165554867971133537,3961659608259595000986059673699,534547092327375986401070398986621039,127596536630518583419,24056914305658166284414,116292382422731106390143,8451416384296620163979120770,2520761214370643857659362973193361171407852240965786,8451416384296690532723298460,559878120757257931113495510918467772,126803903128046244038,147384471751,109803245768,78929162243978103665840319288393709218534827495628,8212023098997335974059544789,8313575523995877288760840415,3822993396831870252159535780064,4476666848432088471460022194401,36775956706,38386766051,38923702500,40534511845,43219194086,44830003431,45366939880,49125495017,51273240810,52884050155,53420986604,53957923053,54494859502,55568732399,56105668848,56642605297,57179541746,58253414643,59327287540,59864223989,62548906230,64159715575,64696652024,66307461369,66844397818,68992143611,170744811772,968393193505261577408765,971639856491031477457150,1895449268479,1901354979584,1907260625153,8451390126077147916300030229,127989809984170758423,70363060031578063471875343061281,15624128417435953,15575371702440242,1038482444534174224814389,8507328170868614942659023184,8451416384314775299976958299,567325449876820817689173205617578365,303476245283290184458277250,955101557795416447226244,14334971185566085,1761687081350,117432132180040552839,120541450633,120540664203,122688147853,146312696206,170726461839,305741993610885359085577106872766697872,150605435281,123761889683,148996395412,145238757783,124298760600,146312434073,86238722273439383881367815941645631050595296612770,147384996259,149531693476,32535183837254172122752486904107429,955102134256168750649767,265865153430275551564107400766810493352,281811264703101614960239757234191733161,972039519920986377785776,7826606123750494640187478450,3961659608259595000986055512499,281811021314179117142555161706762604980,2275064072654846713770461000619386356819918759701680578,133426352579,114098213318,88065688506734300762017215771376346345883749061072,118260847290719539666,103009051139467647226323,1200341533860421441271563722594016331220651531157606874,284473371815617910927690581047341781469,265862232644446756355356670395771523552,117432083801528930785,3963890824810677571505031184141108729090532,483873391730236352210668202659409039846,281815159004974887521045105129060307432,35858071237473721602616858312585561176642029,35857697722703153801887086249080729714659828,121503834853592470006,483873391730247233723600330648204874232,300828445445248601799600412216586702715098501631]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 23427217696915211570898094646296926414020881157852898877993355312338718255370164245380233333785564753117779104947243842963049917633031142557678826999680418195447919380689583955388799106389065668814700855842319030535151568853361322204207351177618173911696270980169967696475911836846970372028201245311752926180154250819224418011382000500284012632776068059895114335507943928407181813959381570733996103166546282315258994611056049523363068504834424685710092194020721497712918897802887887592788334045753799719859263756828323201851161108117367298544601671045767090747110546145311497286952832598681147875676473236271436685257082399611285688246363330250669167962348864492488576186926968377887173635190149447000254765756368059882895342295612264751676568807181377470922089475697530927881371289064146319190782021281835044306949602357163647722962409732331242033409501090900265160134300845835048826808240512097062087856837748568926267225662179453347949167625355363680606358038709169572655026050951181116717570301060015155645994087455111542204473988872549287650229860917022880021197332504957248650803155056168356557621858193229866741021314206574712621487913376418376692125265884019516396377227203658735049587440613413754547318674836835114715084065350167049437089141634372568897330877536763224643217154784279272079101154828448711133938614163305952567664706365300314053253761172039588876356384432900700354210125450823028820588433660442657323408687367894544327543888890516205268741758657014064300878428784531817688539833858028372008516561006553154028185977951949399304370823043129907532746344575864900665177618260854173025966681268671864402154605423973901209307143082738109461712612697890600303536892165633883616111742766698805488469301009360029943520838453021297098214521389612070764736629913277395814696375823209180712036570779383108659567659601574223657903169779920401353918329990744059622751892589740978180416954475242074895735668440404532868030164064954506249982136500653293596279820943002979271527554834099966481841535369067203935633389963260398337681344029252338773410613069534469300295673054074649321975075719057010681524741098469495422900711835153586603610027558829117312687869075313328610914284318317585827725611462369612609965848352156331200544332568943569339510195655162407891119720849354320122199821117129314468109651623551231767393063983225602532141215828623216337705440535328464523550709220511335992371754283917846408841377438406077143602508478266490140641563463000554628443867044769425348728040590142278886058198101223345875171744882219663356636634798594422779419751335941995823580411188188467500051538659359596931291572318334725203776375944512806317642663931426915788045050901036632902777232418742393242711229967746679775602610697625808909112243577708275338275016934335821282598971413788743636219746767577169836297052632839583492845249497218821052650829174388849085345456456118987840369494378154542843844398976467713798859645752112778434131638939732439229621858130542999248942143265610390177758264633197686684197879716107971113929069838241743551711962279606658947231799454217964328104071126197220256459404896491734145919961923775176463787645764690728780894614210163524919489117716595568688768201280032789868858359386928505027091919730494802630)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [401345111759039310357312667434474879900292667523323161148346571391999849399088110998311,1344012992422486294958008871585589908982561201649193779,244597424051107799771622916636940866369,4586566354429101257452281882572462297940,252573684006177816238196290913606439765,534321333806263712599065707111617368,4480886232054732832296550254974993535839,972335068211100192183142,567244319581955947308330195986781053,20257081341601603432632978507029706153822295395328431045,63878578895476778484060454491079,162145490456992729774618452445018295363841306784265581466586,281815158975264327168581929053797487579,88066000798850801097096315939297386024683879011294,265865153430275555696232120871325012959,148461097952,116292382422731106391009,709311807195013503340067282919370389487107537602337455121003650799662265963508,7923696383811969567811614184442,2394790304268740388899937030861137573575299552405623807]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 5642158992696612905242844099827441568727731654286842641061918013572669375584029412156855746086783953414022011658829694087323770992471760553957791425403043321511443725093767573236315618954970449000686135958863810642125182563871933276458293931803104247953047990067459281252124091964956013680572590112432319688234367837116732982943900868312439178145841296961760936438475433725810411240560617959522916090557793882399489789109663462253799934822808803229402845984158407499391838704549487206433941394832263881529040375718253415985593311065436197124100834703219764515468864874935114431815915837766461460338376792733925183460732056677820368921124295769071026027610349241747206630411384504791110621567437206394442264620959667383920836323710260625858069548012854599516180512380083662035381023696965638962296211596052582951685597443207780679518875467819232568530058145932738538491414128185069310667104508874267936776320084610824391914292502137399080142509396591342995647972751476613967753205971200372470162760475679941659727208435641214928523203310707691860531960090521271064565555539375343954277481040374768915572795014168260662764822598563182533148836149623453045480415733533599690663906320048231911838898079072667924735891314957677931320872583848838027168405686468405569900328679107087669785026235479142693237237964079842853790357549690012437076399728954124108247105445012817853222028241818520239532164643979466557414794803697257456964394207742152844369041433454534620558494812448534185378888807365999051332319154148452062484678080111410251832907398376751462867891597110946129463681082876750382083316110576880272672758991921529279165453978519763910419755603107971925124944007585061476209255062621506490015135940537390763512553133818175579437127903514651696543075951130742233225948849142471026226680906766699409394781327886741365093763434634244045011926423217162524179833073365683268611158288579781360378576162678042699550739671308806420341830286306015308272054387946942564475310429642579522821837865577387879481068624659234099314091341581460993291729641748374813919858472452703498473164640670643843689079658592801611542722948816680931943646240912671319497742397088575730747157795070822939765527593193899392681968445695621308039781934850991061770788107018244288321785485778931165303283125085316754167518552469079109900031292591997291005002130900178455055744127009645476234924473391896879878531340821128186489498609137262448216454989359587131228117021355291644857261556557388352373170121714382932030376812994623550854967917387488724484034225939840045131866574944139121759536532239891027971885147292181556643533094858622989951682817554944214225384713723615946509640038280822183107129874191509972774038790879249972943631765790197814235235060108114581082331821636062748)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [150606222488,1795209629370149441827180070257838513822689368581136843809372004707467961693095320439970130715926959552,1840079803841,959924146214113622600291779,1526123750102468,3644632100508856551023087982021,328339924373105307060460657119346496966,15324652449207754,1797660382669,15320253865825742,1031704150026294503216593,145237710293,1798198040023,1798735697368,150605698521,148997969370,126769088193474860508,567164715057864448183450861143332319,1846523041248,1852427900386,1834710439395,15478992077166054,1028742545615871454320105,1022249291701925692151275,15223485031093741,206045024979905363008398324755000399342,14634074856265199,14682453367887344,1786386159089,1792291739122,281811021314183953288591506789509633523,145776743924,337644682622688423273093138116352284149,15474204284392950,15421421283808759,15623744308811258,125940452402005906940,148459787773,123125328636371277310,567179788232706566055266257458238975]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 558002295291019800158906936170606669625506477828586686627303280743316190578715157431302991264532433627284826125115328629616739950513318697863332344232889065200691906134734739572823310753599922059789872905227765220947119998794407018551147800241339872113043654395182601661734717328804315776423233287295593544029348390641945053187083490925667549560205860686977570539524117005307374717795837262858799784956214758247436084676360512052860441695554139681758181658130502484886117184335142234853447728466240552660070481375053824075714774837205645396191494308105724581619776660729728874589300136784500090061854799278864226779392144014221474990944999807437258808969385694637302226028480317048573462949740081168523765166257602702731433602686436020020896418083239811536316332137938502315291658776421298098463929980039274156647236787362515610538241992718717578456369933029244428745303344998568368968236769521744903622624438173652161884710091754634078257326219386280845212482552631244170224060674647791805870395791695539701908788144580356899919548389375314220259659288337010976212430054102900312017380095756728912167992800583015086527347020410972713465924927276455389176763279344823199037358754829292503132400829336486815144390460206307349091237323762499575125766701584409563244057911329018177513932977329470238239706813916911320863986820322983250145875936767077114248066492814703690026563415119795313482522514390612396109390112761673907336446500843157780173642304833117262309031998553847729697757667460391302772748309607005458116575877177511561239872141672902037177096747488875504225235555639359210285262754956176686767895418244544682903756500563458498886211204109168847519894471667180111822843704092406878820015196839040123180725030694736290796716313482123816655497605186969172525653206397501558895176727929160085916855644199833960758650088702475392897047933564796968166753715175935866057309097202680863232071538198087665214187405660451926642028295491701171758914960352054856186313853413110205846723341505324484285934201178447945558394365686820505265454701776895034816480624538215030258342459968097371902269661454863348316821380170617759908086936478802688286955868585191741781708558976135725967818924891742232265951140133536517070809614411937899893591905323839056623451663247277229604734815731116708255280811441033126288073480965375902858312361406367260165542865974584610934152311946680556342655332432445746877798878594014331140107367362830282026415626185674653946439875247514464103597371649979616282289797277531127086498059346744117522292592585834543773454600720891523420916169057582480862305909468967106964734401052049110528657544536407142803917283966096448261089732519284269292565573690216871844511465975124638288386181824494102442709111398175851549542373978957077853821319856929506800061356628478869983922736626638500538112176659538564653075214374953143909001611630842712162628)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [119089606531404502529,126764729727234610690,70581075010332554258768285505040,147386045984,3693336544184604194,148995610147,122688935460,15025548778313256,148458739246,14928779943712305,122296565148254541362,127161046494980150846,1051739115552189626390079,8398524109233535368553403968,126372767029025150530,305740289611161949215212099532488087108,8451413137669663191098037845,45110495644783211040979675639322198,1041729071504341245630043,126764681347112179292,123918058929422538334,4971874301383395579727426819679,8451413137669733559842215520,150607009377,127161042247548442210,3367337155829698736964179203683,303082807363423605350829432214898611815,285804384960600707011213509683399038570,2439272292007333915841851488161085662434923,69235813985132034476676201387629,20402607729,1870148245106,15122317612914291,69907439983678096490954147075703,70581075010332608579074835453563,15623750214063742,271179793743935201531046476141237638790,145237972616,120674974606304745098,69235813991036703948119510980239,319266656012840417694990799296415254010321513602642796549289907869,120540927647,36429030089346940816746071636842144,65443336313468968690506539308706,133427140259,93181479624075225660707078188822138465730928055977,14730843690866346,297762730898501753850008625134205671084,145237186221,69235815202176403069772645078703,549169008486529847832570688017602237,147387619006,14590089022248639,43893531317140859200334999466350273,297767761025218769955777777254577215174,281815078043705989663732045959830705864,15623756119840457,121900248380509001418,4736713942984869075854294350433337349835,4179563652427549416711757436620,4446932103659464068746516371150,82949852973047826185738552011429001487106198214352,76006292801014731719675900597689718104484476098259,329669233399454743752807036890757109463,738882773297307725045615522933574619929870211503232406207181461224,9278111914186368618124499584624895065051240172,46710265581,148457953008,2047303558353575475705379100190985248478961,127596536630517536502,2439314162932649477057553701424044519200504,4480843395674999949610808080987297257233,1038482426519775446144788,297762730957926503398663511738679301909,534159074525792816249172330465564442,8615840331279570308735833889,36997412994932236559293698757728052,1798197319477,1785849222966,122296560900822832952,1051739561584473791108921,4646336825053666954309271387596708222797,14179337922352974,34400759437766595860423767918942052,1845984663398,1038482372476579113146215,1614323379843377491646106244968,1845986105193,995061456909910359775087,117468116996594407283,42269611266746657269405941041076085,117432079554097223557,1031663868564554741028742,534383686395550915159363859286955917,271180036934751020713509114522490378127,244597423456874819511891398246761240464,1031694024579704590014355,546815377375663098056462020116584345,36843219267795362675362925625846749074659241,118729327205619275690,766336932783065860375465984920075613780220479194404784,285803329829581245551024742556783187890,7932994252207748412946356147,1486435134994985301290420992038096234256313,8451637450077511537241462717,90882677954498416578978137637264352760433819955266139040275811398686656,26848259010003333121218534783640442190324427412313689565279704650437884740907760809030656825287,69927251863552292394157164566473,8207659807780135383183833690955486638293358539,127827493551936702940240828998767058860455869457235612300184733044679967747624499648763889,311059554541992192645243296406311114742,37484250259842012506902998250788857,2504638410930206115896554092240310257162235,120129773617205865191420,8560524006002730184617072639]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 14199118648561241887640635356335493702790993774942792910532979895121129828234210851004338281076814958189220294794548572392186285093890378343045447093455192215569924677115759170077125501032909291075643496884461254978645943143185296346914359826305724923812163744218860008593430774967703349122833599928116164243122813155572887547367581043581031476605249656880010573083878362993756403361645958690644714482036755190152014174375683895926734834514043449944665207207851391231507624810282083245716800763196283745550925773914634627278626588133836402014021436882975077037226904012173962712875124249645971968294449311064167961294376952834849361304064966946990737815029555927897471361286990591109592581938950886556920069855904495231866115177675312723083574952707691300958121844306414816178301881867021150940802460900871062366181448848544830219195825884548450064926212306784337429873791541627137017654908269730164033376428554709855039170893975420036931924591964506811722209634999643626869609231891832885205253268375854334354586022676767011090965508358249804694244068936546451729827500432460819347448973159694114986597971101645506098422986460587946524741798577130878270575581059350904577599167456722390071274652954648316909657497645358316602281359165380724574949979562234370258096059626838329894312934149993631682305078250644670605310307412177554837351225152804407710472772951194324369362414652719259233458669250355467436445165843949884634532912568900173235342850044475276261767213740290702500725559600862139017687277676105645973819019564805880226018231800915609241142165887383554176721707897463822227033275418786755523763506302411806729231331040461422898112138523503742424008061504922115479022315321161443901647268038951940448482224058856984075464159504891841812780575812508931671560707792165838483830640941590295240495522754621996544958352957043814669573404422980940123654871595803366323444687610758007217874782429378489686512513391099827072800532536632978346071774945163537097291526762094120499462169523401192946364503181666541994995119739638158223171372947158434378616200073078762633935563308427681972429120749362912595562790350871603532406072809084885687987951186628845647142128600057134611739252845770199740841784174518139965978598670048166874580027247473358932689998312643547245051632287360271942350916843847236304302428383349741536368218094436941371626919208204418568686262787280740156541611704584564750194353363856547968073296379875833521242465626267357309459004166265289449801894243285154385266986987573122503152651154041707335303403076860765079645240855743664429806825013700283134337341768479379073140354628421104678201759421618612343445208996851475007306992874358232497459682931063389754779152629493572936022694533533421436105508185418712129711309583841894474920110799856275000664463652326871168459551561354374915994316178758507239791525239106646606356876117663510569998642860995807709922061642717341406090951037748608968536898948585141275390222139458935175573179397482642902585513632227612820047098693919163824409651428399690777370888261068247782059662740503954188027593513714546362876723159467793421664662490234618096636683302801818230059071791818698626843612888878416309135570948464802355000256481258407176208607671054427530499923669275242446713167510112602707543318014907946062777131203031050100358859251778396)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [51026462678608655095074229082868519519081174370840294304356369,961890536075293865646105,546977953565142368477203972302673956,7824188272111236793998874661,64551332811331583524060245628971,962184530918231123269679,961889382942683026266171,962184530847862379092036,550709520772058891399688232024250444,128386078372599273552,550709520781730297956605265421899870,67205476255560015329380643477631,124841914806504200420610404838027666073983796649781895373527947139210026983021533479409809,3432042893955491144312756086796025732744467161436501860871833322218136633735977014678100121,3365401580276579734263934865544351740171006037229657266734811149314453261136297542356670619,1377623211850386526378156541195948244703420,283144549279841255679351079270186555581,4575714142308998702820921645246,9833197860365142662722582444608522269206364668666198792391,5358039045545741793034449819849,124314375698778888396,147385456845,120541911246,305741993333568655955527711118776998095,281811264752620426343080500554430126290,3961699507091521129016755230933,4337971620718603565688125331670,536268841294414286493359823623657692,274454940333379726998608099,37971137029051781328765050830297316,4833217761362263787724288039141,266528063735506930964549791254217922790,148459985127,123918058931033348329,4912455596463784758257938602218,297767842154853557047076794422966360300,303472702211391326654404849,1535223380142029082566175332594,8451637449356935600889207027,150883199098559647361244460374883932404,36347989608005851935649620457167093,4199311454362698736779508881654,29857420400348812579478538015906039,249909548939914125583305533325630413048,34400759437766595860423767918647546,36997413008230420575052420924676347,297762730957922875883280830919040047356,297767842154864438117323086832750041341,38782482959815263049639250856089855,297767842154857184562459473043582359808,9902581780405981551575732933939101596444891401,3961659608259324778411347679498,4912437462133768681051288770827,4516285764802221305012859181324,2693854246634682870958395889934,3644650234838908665829292251407,3248480404358026903089244674320,5070913132336882697309109885201,3644650234838872628229737814290,3644650234838908665822849800467,332327446071478709594743429250420480276,4120135278462438794664872515861,4991683760158784831759117457686,4991683760158820886948710455575,288462110706147077643479683010251004184,4516285765982939033117445462297,4516285765982939033117443496218,4516266421989107470946063882523,4516285765982939033116906625308,4516285765982812925730270484765,4635142516864261006841076128030,273838817444890227954842297307277170975,4338039321449963725853593114912,4833217762395335503453114079522,3961620920271913868842934475043,3961659608259595000986596546852,3961659608259595000986596677925,4575714140242945341170752362790,4912455596463820795857493039399,4912455596463820795851050588456,3367337155829644687171580991785,40242826342706877899512577476958506,89525584359738492650179589564653404568476220922158,10527187777519456040206032219439163946605877551,146526066145070976717710275041220724235848904055088,10125714474249002219938788087332641783094024497,8451637450077511537240414517,117023070021413378359,958948245615970334415160,1762224019770,1774036621627,1810011363644,1810548300093,1834173503806,1869611309375,1881960847680,1894310385985,5486784809631421341623958739266,44785719597174923942692205560666435,44947978874004137306083783570954564,368214167494012050789658402790545660229,44461379309302662587322272380754246,44785977091124784314196519618746695,43812421430149504133847051557017928,45434994447018386152554990564088137,44786076203709068153779755927017802,45435113311025921607346067968170315,44461557650050641426996599906441548,578212002633638396551788109022763341,38803245693227757678421519636638503999543630,146312173903,146312370512,146312960337,5397653126802873961831221795155,44217812128272677170821682524658005,44217990394058842542234905365322071,44218069622222537542325996582738265,44218049870799285927118155486927195,44218168734806821381909232891009373,528804429274476887153904025627367776,7883151592712914041070688611,145236924772,145237449061,145238235494,145238497639,145239284072,145239808361,43893095480028267547037878207060331,43893293574614250444038526504081773,43893650181148394655126076870433135,150606158192,5556109451831402637018309695858,45515886342906384077954306606963060,45516064608692549449367529447627126,45516143836856244449458620665043320,144158792057,144158988666,147384408443,147387095420,5437267208060006130627993770366,44542588175880964269109152603314560,44542568424457712653901311507503490,148459919747,148458936708,148460837253,148461033862,5476881289317138299424765745544,44867027501375695995801217406474634,44867086978116139380684467528079756,148998494605,45029286778204909359192795416762767,45029366006368604359283886634178960,45029465118952888198867122942450066,125503519517135870356,125539552712201345430,126296249811261004184,126332283006326479257,69235813992955435547764557420956,4540659061064159571798372628359486216606,127989809983096887711,8615846824533484254498003360,292899354162366956131766726384468797649504541089,118693294010553801122,119053577582696929700,123125280256248846758,302755973179337126349226649139652917342830172585,4569902563749258209527790273957743139243,4569903050527088698053324164229832481197,4599146553212187335782741809828089403823,124710789224084609456,125539504332078913970,308732703575593738945191283640811517761583946166,125503519518209743287,125539552713275218360,4601143073207005451210001295472451393979,4586521565253371375722615702271308929470,8424816474508384708024342977,127125013299914676675,127989761602974456260,8533633080181671171888519622,118296880485785016776,121467801658526996938,119053577583770802636,119089610778836277710,120710959421247789519,536106255205041478798066194101410256,7991968198422224904444123602,120711007801370221013,120674974607915555287,120711007802981030361,8100778310805555430850566620,3049092192575986951805936803254530429000158,2967424424514961720574726897470906058250721,3010980567480841843898038847222172389317092,3021869603222311874728866834659988972083687,14232080120682986,4476666850645913939685159311852,961889436930902973356528,27422946905149826026989548906584563,304413576891686011279253352534727825910,34401264526975211570229864595397112,34401264526975211570229864594414074,281815159004980933183323050757121481212,34401264523347696187571036261456381,34400789154372610601545474997754367]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1032435707213065250491104488636386666642318969929303707157518458367440643091757709265475523756615975943278915514669257539992290768815234551943890700253999985374780487016994002545815843233482911362939906785133823658356243083896861928271189090476174511842665930429408322292633991382655605467923276783666578946028583596374003761032559400785910961036900977504402892112140905664269572412287745461559181303659935922123039725718869071748319485634331259276257385237708570599651461433669952430864375356079922851999602939032725017393362901431982641290997773894791355985859546189289743848355805327023253277030253144656109356843879276234182223085793514273281453054270721821928108480963085402622332163541101986954271835521440405764558075158043601276708123246581473587479624777353858681369348005483911456671730342142832258377941649766318063791636033275011279090550231913268565380313207319454037011617112305930087191596169901787720707984790283398158165239300751409357195352472076239128143598130386073916332159951948162349481949122408479183891049503740285967910317072467249463314394527393067040037503849672420826677725103160778404281700616876566223776272033515332680727765685981245131427267770384456760014989091900788400990529332275378228566191986936190682818650000128929923702642268300619229390317817915494858854631553687587739051661459505272669240121156122407254323566778478982412228816213717943748351447919656558440724598117981415145075498461266341559918128854623197224019168384748679029518042607969701255665475447845415291465971728671691053552588939190116716034788013641146800023739249591059308653957950515094443896633635448588748597874115338679480273353740954664182018429419689331883725419871983114474637362414402018140897626914470335191800817349383157651045186984516868340456524405248022863869846576035155212303798265741559845517230424080743544604191528515942965824576552711641813722720519324913617176125789618557676978003067730676157339537110454783534176817020969095879414654880948225861205174837041940744391078881786260234926686807445645893349604597280928965484528321875813216717605352052399122534804968961001036241514981774873736834287082675010785052060564791827705085400515371820895756855926659450769926244710074930182755268967058100116796660831638464306278017765506309453404642200262663253410061547387732294928360966482118535576242394094363861083362132300275398440815725849086831949438852175463059914229790617474343875957127890931456503764548202576647016341402801313189502105637631928245970069006569948250205934830429121577588890289577200256011018288586415200829535258790001615390525394556842104414426105749409548278115136718948344956368061575515814955813400516670089001291282925237909934273896027421112518783955823732738780720304800439720580334286941758868292049426757430611781272167032177685807426351721472896246677991755871023426084048180493301759940298919543966046325833926160984306013549621623554236163541580770763580449088600304068944190771789042993083428220874297435564846762906992952995431319855848295208857943454399782207717825734761381753867429199246480538769412918803459513232463347647653158763312600022944071110821060962136009768337942602320786743287752716823984575649937976331974649496751850018944554226410213947990006109840741520955373320326309666785140090947039237436412412204837772858183086118842453260685084974569091905067938851323433663058834593409654296942921691650519145052845550340700860129475058244507933023870058799113763467841295731513317639685105702910087851309001341000267456689931086220945282608633632726146860328197790769877024647829549992491389667867782367834310196013502163619462954838316075539801990622602553620304769598151534321758791072070753752974920050725648426612696919891913607481)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [38782482959815263049639263740992001,40080557174451183692190109838809603,40080557174451331428278888808520196,36186334530542978556260243550870022,297767842154864438117377160818630597127,297767842154864438560189097180766673416,34238985495089327314007140776122890,34238985495089327422093531833014795,40080557174451331428278888807471629,22554891218279445370613413905013263,38620203875945421084130078857468433,36835133924361464179372770690439699,40729594281769217737377141439011348,32940752769725387986456499514874390,34401254644007079032566122948041241,271180036934749811787599425701745007132,3005520094411442905564027346306787143686686,2983742022928502843902371371431153978153504,3016409130152912936394855333744603726453282,2983762629694529639861422054052716298443300,3005544026357473576047363135114132470995494,2967408469316297797656129390274429104003625,2967429076082324593615180072895991424293420,362234994638955640049776236956856425007,2967429742644047912125308513112351477242418,2967432401262328468139465179081774431312437,3054520755248058044302753289776961766136379,2989207814126987973786964487987984642775614,3010985219048204716938492022647257755359809,3021877579969678622293605116270857345145412,1388512248159575844715641113946952346638918,29856826167367814509814035403676232,64571126554218657544724111563343,64571128972070332802779479939668,1312281020086024712950247761180644427930198,4757443903971652270412137347750317216869309838984313936472,1132582020774673485057561870645615002917466,78929162227644550053635273042151728061809953348187,8609122227331922005555764452183535065703127648,128285350109823019194969492106852178532,269850890078505622205132797574035642981,10005346179083137239206825704513470441249777844325100296809,34400878286055439148925267734698602,199138920914074981077034114235669564068797784889964,613662988083073577086339528817298108046152863773989490,8207632574555172661975951406373918421694552692,8207632574555659469516999989277182159923976822,9833179898875216803956658095132899612981051190829436902012,659893331653958006471979160826178525357322985371863069931754396286,64551319513147405644547854801540,4393631044447306821267556670860109388421,69909253375505328485190044752521,69691375927705657841269740214923,271180036964486970131713954655714941580,1807661689774316348168214275873845123881615,69451851455214804730135746550419,81963795899049060263582316836150626851599763541182996311448215,1200322533848503397653905543565075848527577961305217693,8478009210553279853588748962,567164715056655078543100153860987557,64551342486281788835875235404457,8151546701669182551951776430,4601143073207005451210001302069521160879,4269898485921684222,529029348137634969220248439609629441,68633302780296587675508196326012513050317384287969713722961320708426707930873027834050978216543361829,29856974733472189069246165476154151,28192702754384093925488298799192599172762630785447128963347019784085205467935934598137591733032,7879797824778237771868379946,7965365632212632336587397934,281816538684202956582497904731472632623,281816538684202956434923952141796219696,8534839054684247048303483701,1051739150345100408494903,536331471165347983835383557955623740,300738741176666288055925650976474120316059228996,237856277165989143844010588827378648319358671487061660170109524548350455114783910950954627022035789,2967408471263488363485682428203099401067342,34482057423933892470326353610349391,306680931532275529182439285133680273381558164306,572681986059797748611834502734256983,572681550304903623136531133438466908,1948301961160666671242950952481438813581509232675704907590353596491778104750711497468347600453482158951,5358034213089756912205003692904,306681029533598662746215479060755425707943893865,35977481769861031799774488034230877984758636,536169201976532284805793742913117040,5394935110573593478519119002736637102734289342815338765170,1892527067617583315990054313682664736802700519522407332700837972565721248304379333886987615770828184437,40242836246231324307301269732039542,559878120758468183801602772959042428,366887455121130308600791643515655134078,2989207147565264664949718650439538203859842,359576782283967649014792691971842218884,27471592018761685850950483840722120595885313826230872515228849224469677286416194785218727615365,559878120776602071095822210579635078,3644632099475280368362979761031,281815159470450015470008697354968144776,44866611522087620568610942036581258,2439314167962716772951626198374783740025739,32453598597003619623325372789300108,44217574414771062262949809348254606,8424816769656296485252340624,8478009210553350222332926867,47410067303607049274180023143375695614673243275308756244470686,658560318515705160008296009703722559315198462221196192,2945651004599384541626406700688271872793505,1038482426519775445097380,112692685562221422453917425194896618833640752834509375247129513,3441492035447277090513708349510815328706375828301651467503202137779106664179215148813228970,29031961576633902193032444521868350214312535484060368980437850461905797540589558503317952371631,29856974723800044138097053927775153,233290856784452992840232364397535226712117543575414655551783635462405885391393265856794380761930676,3464771155310204080327570399545015953158280059025522704921896805309365,8369199393371902091518122934,37687097604280335809252821072743749520563127,7965372125466544057556507576,4333808419854371565697646094834919906235,64571188210913269085731515636670,3354460469075564428136516456085121681688796001912115616951120941822803752202021808094944191,3332578246673533815881679637166661564724375931277032317383740526839504734333470339571489728,4333295112513194254597335537711774374850,2504638410930206119524807686988434405170117,1041729107541934894619590,7965372125466544049503443911,1048517509358860717890504,69909257002875335211928843459530,576495772315336434556851234006440909,65252272841234244872074148289487,29856826167367962137818616701557712,29856974723800044138110248872811473,84777220679661965473161648715970166599701682559956,69909253375505382526183864835031,314843924462270002837477530643717701785370500056,7965365632176601314775374810,10125600088190162515357003677597290469053799387,26844184938050664136380133852516678069343258429263153447254635619299192024643734880876983589854,1508699382626204477849620033423120786559797512203148256,6155208559730273670599878962157263625114503860514682444774,32453915548341664379815691530017767,217638076786845073642681345957011479268201430792173534501386749466970414907525210075838627272825832,316376953540660133341238693367346207721,4446978044907077190044716047338,10348678365438801206981567403352444600041348076,84777220636105822507281525392658216848435351493613,88065599320100354073239816266269853642661199715310,93546453385868145615297075396640019069253812493296,88065599303766800461034770020027872485936325565425,558077341935084575716324449880415219,561662972802375882612812632251276276,217638076786845073642681345957011477622294599497519809471841243284987872607239693457963213014539258,2529139779437025765581608476008156525506376157469695]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 817769839387490741560994307394935995439655579350872689217945176495376030617666332687816103344876629111819409767995253647265929851350967460974441145612313685775306001010182377382995549652849081081955742482000357514558520410895902274834949633001697276589603801379071190232719389458898898113244464574923655449819511969716804492110322085926459213281536119640127862819501278152869058527032255900014698382125184233569929829257257403652271619346421841408506761580466416067184593707683358093842738025110337252674361873139363752321441823046926871384537967654906792484893919988497341735881951042947281775528247698540890429454798737767464064941123875651765957235940329852685499127393435552689677696778051432651629454983205751440541250876358159813079762826426206866153124589474493116408795341085348223558979915609403093229695769427488882830386563580238465623326796589541248074722694567003114757472922658424128599765973295565855219684107957533347149065210456181365498101079246773248616757434133644243670273506810698354112138847654118482388719907781318520229974264484686712073841670517666712036189416792469173186608300253757567960349924437051072370710907579138504551006113798509602112690654344029354787815843057163082769285167620400755479153887072946189490332681393229191590688070156140552736300277599355856615375484437624686615052225817982981926233986127013834012123620368196102799580948076448642936608362889900041343293724976829640089212695406805128878114047742411416630333214451400362451091486953079998322642526441573428068455463241274341021091396786080130389102304891063862474970495408020253582305731885746151127918021234388955710412578553219240096327348316966514725193083357139934264677264699404798927971802404383061963178431485775864514544333233178001463602506510201711387133107189119024127975999320256646765690955651074827053753170366848872317622320699976239883303270195580488989450085088094818435590132764983520132090637504589421777347049795008592713816516996242445982301884480344021556350203031763160266228247009286217356968713346096561036266668346745828995855677877762905496596714236441545076763262373597979602248363482886521368315221536289849506035356765463351385856029803468450735849194158891569410183367755356396368677950035931253077850375375782795498023445321041169604320414884239860415461472364193094030504714900563704654014699496536620562164177120983358142176904139278738840007703996814507245822407462824967775241021081551064782239891490296167182525739331103955007743961415308541333117846461399313179213964927141495090818452644672105443053720052053611857794313007528211575431730806877677899671727363232977334715372660398844107433635810457037512953114308699484118035263380163043541412197774963847376294854655985613557100061101374252073495481910461489333537165555969513213294873215128928001455045480938673363203848696673744057889089911161985768769699927932712016165667325242838998792293472972084494176439823858931626209628857470975307756410141501820951742660375140175982361591702109790055757094370821335038450929069409733709775623791054219654274688838947994540965794324186165701317638515171693607128804743928438947617536989312620613220553796349573688657799400044714443911266524834232169426724151027519103951354801347104302732847072910821504603167289772879023681253949534920743704941151420534951760051732180954624091869187996469924162204339366)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [27585225986601521151303505958018048,329669314529093158654852810641228864513,1022704966094778651087426829466568783026924957921638347375931712083074086459701554572626598920,305741993521735540893473452034923830285,3971599401071679767019979742222,3424326295983125075284406973319393211535568446644047270617598358821903,69909260629505039838295317290003,231021370558787025885107393802889979425228179544170541829027218168574545922864751385711692809870356,32453885830527166072562766548573205,297767842154853557047076814216054709270,2510068968174556502761353917886132627807255,5476907892474562564267784281112,297767842154857184562441458645072878617,13462192202121359847001220799047259119167702938662655925274,4050791291088142380778796620828,32535500803103459217715616150264861,38803245692984348953718776664379711219473438,4736724327756878534389210805982197095462,418008580807410327195891759024265973472645703403397539561027509287,22068054025910384210657657361931304,51428221709608269729144237865647770325159404040743628705733675,9101709072308278997413176909689239131866787715579871112207876354473973016226658578304547380166991000605531197,2967432401262328474184094277154920304843838,364890610667323539171432352405479234623,5476859528357219325319462526016,8315993670584956700441746498,3327628563989701195957442894443340571949930987164830727906328522016418602053377108,422945094822670901754591996671215227946709361152843232033433033814,422945095018830330985425770541083647421948936656041839672934112343,570911811031785120832488057880517722,2439272291520546181833897151003737662168155,3021864282415640567673517167610875816352860,561662972802375882612812632251276381,26064148861543941014309112266089859604468570908024362678578775248287997024,231021370558787025877692176963215910254235903262012613854984753683973138147314190735016493657988193,4605902979419581974188383017994902862630357289638267151015327173347737144051919406376037257499417998306417768,5909982332235790445805199377605017818730014376343385250922,68632568481779111605929580114574016435158075874327956792711957282628867035635560451858027987760946290,74910032724984567515422305763830335454836805180531,32534807470836656922542327879441527,5546280896577899459006290205817,6155181609639367392635280280632626122198221902862776114298,4697647407376458160437650388952063289745452681968015358531142199246808129906183096888441319567796880130808962,38483127561227945250305231986295324708915096341182183407632077152320426899285259763636844973110392213825231363236,40242836246231324253244880063864026,11419293827320306645432646288603562035399105758,45060073338641575560894078337171471577848127995660759325610917267386408162,26567148045269174028647625238893002639440258727724586117168120518186996167875921088836041547206,562238001002734482275775112871612927039498756499681206878177372840331686961154408679536488187380461837821,1269244028017125414454648172805413959995572161380589055]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 86764881877432693822450233238880614181240396817132242153052899462409012980188268000342515646044735913897827025184075946340890855449505125108786781237752767420030484869023402143958672680800999372318940910691451984915782835913647670225663463885708726944355620168962524954018556229546991899346700689233144577973555857074451290527136226061670032824721070266647444381882958050625044395454221239994170168355286350563617463511907993179039450654268686850931146912509950827419181151945848364735155539650184060740538424284407333582968644702385000017612622526541895539598505807535268491159673852252138390750738634757780149889458080834351857578165042250000046837912330157757881972337103130126640601075231616093609101042574337337804784282790613114014112783461883072602687673951607958489362786978323818868036068493286625444301284172376162923820941129831923146467628626029201534596538499852523716813322933391659886206523370699169774455300796097347307573211824375870751424122918645778831885865379061468146624876228912475760693906666492086947837835630245050403696806172402385191320788930476475027506912226461351250680359240894835068969626035454415048055917308562170059670839931826341151020024012882725694177560734098643191105350417015909424473742405649138947854960757890647316532228312251565265237233087129494811840762786495643863575264411093793124147901287389657092622183939520360717914773897945530332560050153830278299441568156896698669999181547595623024306144484651940571561783401445826122595421769231553892176276033181740123362748722007155172687529363952310229834120390523977722392777376607999980318842779636090842940559635801736220923913211362682606789078212404453718901832139272250144654981199919032216871964931794664163323942819086885807794015535053340845980245419019073875764828500738402518250902967249243502541974051526459153513539148290611791167832637529882988702891579001143762136595876568957683353952121788614108223344250273975873342194641425820439595916041935835599220743252874867177368770699641318636665559071753061520626828606027925322933796867665427878546673600268022178360666548593768609880524524934332793223476843282466786713540602637054594221118322305503778329688922204887095874070260407882613503801981033534233432038076764240219038420100011543503312088664333518873790582670956855140849231743593338473298274176125482647792140331889662713346816511035226666948554866234268064634857725970184180890755327512542808275540229771606577487235310474308179589051976100714070179875793572786295010115301668350025683952507706037309300866776295385887635489390965565215244449105884808055640483969855124881299113138891806488422188088284256369040548448659128329309807060020197721855616721411887993298268435402437238709665407361737729882835089460697088803606231484950857512213518541080219133860749692790095517879778292161773695945027090100682990772286942092579790581232322006775218969518246357243360200545104215017874903885123549622960046076018544303275484482798900274058315883762245517799760131288154732747873167909724767643269323371067189837580745108978264597872793998)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [154937015138809254694170919531910883788521989447168,223578790730500104809330739943232379514935665022159305122615105023925827012976072173992029731266049,297762730888598233683335595109912682040,55317480792311037085626997503583480044689234699294834142843934299470892977142418653868445887218693640794862100121,317620749647430401280254053907594785046408110313495454198063177403,562238001002734482275775112874327025108201212130140228827507656437045518693609618753013616678307333513080,281815159004980933183323050761953779583,562238001002750783537668129800351425659448281727416380354788979968400318398365432464924411799517530267558,24665990914442893041162545829457291687306370983,111085747517962432178375463102555456231118549840726582411829160,562238001002734482275775112871612926864245937318668447576923031168055808113629388392393307945732948467658,4446932103659464068747053375435,9278160914847124103613942338420394472792661966,314449995142408253858611772642565406828599309063304580102243329880939831066970068159482482144839372167488033693275406685380391046404480980,2493647881891078634510637111125897507304797333079893053547088495298097883170441976538929152268284165516754766491174053987074143462369777524719,309093609840020455417481587813552211256543134200227537488610615035478922619720163065861496894489611098114733788733439]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 20292625119227601373297178568657165741828353672349436333290118118966341602468343492756371541578485380190067426614548852749674580160106384061077306325661875582077725605026541552115385393718075873147822108578857237864782406720350388418766749672412670525323139704039298666673490159439309761792689579863701321423017248339249622566448274262893780075233686075372520929298166250296497968070553366465478071840770795082136918282855677905679351343777316704592325480579142961896614774767168161880345308929065003901077756610354003240556961547134059216353136212866614985925397564756653825244119604182933185890609426906678658285388987254464431928293994119384563021960531925892871102098232614020685420441641503572677666929054273245479683994981899934650598826059255302308794623257452903587363323871994905229835038240909728100550999043652177405810727608837333528563540273628939050400042831444331559732915886801032212416810472954243888575561984589346245572549791100811194610284312530813550948169984310777637175640503606938112415094390557191582140638375719999020361119833338790829705118492901041731114830454425482122482240689526217753190052824815822092192012203700834432305268433165119856006117392745627355676166500020458066501931458825840828932664962422010621671795680707803880708542671988958407444155451143915638838744158772908945436574454214938574723273370050761615656580406723376185048650579511027939235306046106261693222561713113182470909032787357633694176441181857359243302232447547777365496043668512820095234962093411408919989313514347169600772091467701054906216814871941450776791603963093596977515676022286570866320853689717307150146985915685888208997221539527989911772160788997719163320320849645545286483711740090459754598424192211257935881792892006902129007930916918878019815368187699971101115080002460005808894511577482973431239384116395375998309850431263636499157740612761672093023321986118177480427964397516701121628030007011750019645310645172483963473675549259383162180097478590088043232657130744595824355522637779431965029586725490258157543487515887463980431792560989735999068532196477750189411008236276339662273647485457586239365126774301698745792710479146062676049460728184920639358308868482479084094730397748587389478219064872192391928718986294089947666533407890850399486699722131257555523784186819579631428997886995086944405228968051480736097688039755945887270678486395878352614677653454724105335877983415356930344262805023911065292981178143176274940953762357399310083941429952124418647376597436906827124308555670856135926007779308405671598183865529784782512810161197038057278310596508600288959548828752416402842964425129977888828780190434892826837265050930583569291752534974197006942019825600613917768730372961240115476404933697834523770209556671518519956171350103142292823424013668790547572216155934397513118033484560529064893305164529432530636)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [317618740827749517847076151343322163489963219025254687894250725478,8377999082248426709708200586909248335126726852491951767199440707713926121105093617143686346416231,88065599320100354073239816266269853642665763119213,90988825705659984759843894181751026824850224291952,38389375164484850852717485745484688947227351843826980278995784224769312626028498642768303369433483165405907130708691281031499335442560,68632568481779111605929579208291873182156079748113296890006180978269587226958817787944196201102024964,64551319513147369602556696305925,2480459081324273244642196897855300393186794447937808,7938769264199122668460286226,9634907500484796991928062791745024442418077974,64558970806875391535277148315927,38432006945492940115365307694155318700122456,120309333018770789116161411038318928219,4391781955832158745730782978130363654495,359574915797101804759550279690024591712,69451851455214804730136551858563,20990534124665860112891844428829616611942783593900777860,4757443903971652270412137104321785471284071987610963255686,40242836246230733993472114470330761,7882217890008741476854538634,281812644075321763204737861099021181323,1040547713364545645172173759872060337741610869706330567395857786966694963510806288591188549732165439261142428000698,2463369128074606050426265196955572361481846303859133,362234994718233369408034506071582581183,2463368503653740491568817233953394691991468666626497,34400759437766891080393138379137476,4199311454657918706149969076677,36711272116292271491201861655433124335690182,66777414969633833370749869334985,2463368236023018708490403688946360989726508033614285,359572968685790736892893469039371952591,1948524571096235687780803357135921470893562524290771201651474842450103806818161115715168113806543004112,40242836246226749388602029670441425,366887292782708737477606301156369899987,2967429076082324603288062675563905038328276,300738741180654621347898825092590840300603384283,302790415200719626086913882105113246124579332572,2480461167440319339333392542460772729582513389937126,413067246100586679343353976235333507886704585379304817595740168696,36429030089346940816746071636845049,70525617059532784101078759544995407638872422359550,35536663516926800410136914683994623]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2484129943665675916576393908337877039564970749236446013099509494152876807096489824077102232512196535100894536640877176793830491318513304888667773185068009565048948367742776786535443966920063645340826411112345266355096450503706335032601844255280392860993610584787501150686185279150833418552379240986748230114422941855748498925644164534902341174835259846251184748696175591938409608001873404624273625024692609740265389868178985799288685075903289862937833349753059935424796333472664081813524046633206769178548739663741374119176424966702740462823885707258737159683491526714001114562922705434170242585888386638661059710899476947542661890955321959311317907256086819357938306199515417410365242770980480020670177978718996683965201198608449360150974222663196626028536909931657160805219260125057635555358538505530678714464433982538932874828723182382897397423324044841874204912081718975885199087795651446763283535279103490844642763060465316227689833247084494241487612415722992204430300972060918227243729767189758312857256735118098430484606820963792387124716714404114442310008356425257323309912395092255089589352270438812555282931286417512490704967131655307602978994174840701145515738540237860052191222868884884159896298090154671355669427404997537919542969496728514212713772442354165403752527577841147796241102118798165528786282694285317820678398123978219278894975123902708117994960857058632500622921169630172572029305014121296896496946170025880942236442452536536321933868393472926837634072855496605927999513275853419237152415312361846419861327966189393948364427335496324073811045980775316832506590015551880515668394404497592031466604088130481807518786813940336476560120824982739601436769776124706087650243955391817003633241420971589939740538946138251512150330105063838689956593429913389106181494058193443904560797594799164298313313739817233943374067785604439690355543077131397977438705511685010240702394586498763269929973296868868183095156526317531183683304203930638028378544345248532989732189089825112210730009558629531077633968020232355789883406443469806423851058217387687365703057986502840720063805712331184436600400742954357937883019367982921103438220937832089067020283327200462023773817603549865643302516606834490543771006439757579010382321019756241791376443653752434461541376476459499342956631064947529113609869750239453118578499300981376021565448247778169069465907331827142628287816644105088748532018026875613348242424353194983247500612266951221864221360338240173915868487981942934176560259361866026089704903506390399070834052227559858841208496794111909564274244363742463543858133606587429859469328013883549458980266816401694059606652529213952918603577503555350782371092633519559705399713135148032447766149748423148081731481862978634077612032847428616715396200973585094040699165601511825987844006025799914561716744366878564444435135682428642931498014921444962485584743801675691816102581294255885068038633)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [123702703590041499837691420929784166086833919102413810649801784366117815323755946413104104951935605921529569831,3021869602897763608088399082635996689441349,303082807224774321541270775560430264903,4446893415671782936603391173192,32453885830527166342785341260571209,4333295112513194257991554461672841355852,366882586738742128789661478873257222733,9144400007775491243421273071796042681582363218,8609122225337674333951574607970674652257198676,568949567130793450269223302164750974,362231911494812392124038972763471192705,38389493777093077333377747238913655863356723504173553918506475878402591702584633948446570006071718088959493126548154794634402265670277,40323728131241499334022461970915976,34400957517845468795921689612591754,2314082280026759870725047651201911092257420,6106192650954706691718751085419825911500346727732819894926,359574915797112685091926811352596947599,34400957528725801172453352184947344,1116259765843900762466087798420162444993172,68560481435372562509921805771425,536331471165347834514038716812337826,281812644075321763204773898692937884323,4331966777151479587148907549510984639142,128285187791122649653810645145770762919,7880733741073656192197305001,68560481435372562509921805771435,646592081830620745672399137192118480239391419050762928,2967430405310508553880243159746167185711796,1892527067617583315990009849520397607383657868264163996543597852466584586711338984535447486871963280057,281815159094112616011870430549858427580,69235817621356081910089396626115,2221485593217756065636497792787388205638347,33184161522239918892531411247702733,265863530837507261644136817027384255182,1344001663643647761019131606672297833674544067019383507,297767761025215142440395098633961218772,271177359656683338692977124710313370325,763329525647677168135634400165357559946643288877802201,13364121469896076758275440515008726061928750348742854091483,901845976221494614542825945542438291024167850714048708904614273757,2480459036722784841422815459346353719246501298938591,36711271452651829259719205708138235427922673,11010172394684004367882069161307146217317090865445507015415,13560244974684843428190358614485260698858672764759021036284,8609084113712498059213714584034211316054893313,1860289494181834127943217576418189537546256443768015877602303899599208618608993033,34400957516636542976307060436869899,32453915545923812704590622852653836,567164715066326928920753265366278925,567164715075998335477670298763928334,32453915510864815857366645963203343,80553924677041616943078183348073366783196692958853518541103890,233962301564917945138891016528707691283,1200343727941772671467634082155428746525711697241711424,64551321932034152465048713405249,27941653058685646477376584954741949393859419466962894644941569222855467847,1050918240397655420450745242683854242718539,124842825506661605348747368238751090381610615136120952535457529360061555412521141109433166,64551321932034098146974741144399,22068044119972070678404813124150134,29856974723795912049418941108757446,9278160920829299200997259317290246734321034186,48615614181659172022633423147729233161625283216920149221188555,1116259766574156645925005290858644043211724,4736712157835671195200899325692905661389,11390232969025131385377895551352029386284300594961274131999006761944,127005348322863281671009411033808807145076817663469341997250635048631136478172907928234001883537336869670986714,69821924937819141807948122321896331694831016171582994583164331699783481452471959544360954784903571457847491480987562517471,38802234160946547786329760729185277915800545,20317609427897158414041446899078103425193818901432083427,613641793632883457832041351381405193792643740693865453,303082807175253092602046840734694679534,237857003309138595586468587097078930508962052680402927879890526527547158214811847153349499050533884,237829829235784926765309119879719018292148926575718356838756329416642649397791212074208958387168254,304718471399322379849330772950306610354063516671]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 21619532358950107778489570868124397920621638572158804067203377944090231699633628641192289531680191433806364161213592743352394674170364535274486231921698427435989767706223532439365760847656931985614354921004589193420087857714944752461515069664122911064343540872028976776926979715048754901242343574217066193230607704816961718693604215849038012352891016840607188883419409432524452137795800990334628603188059452021878407070123548946652272323793073893572349275981800985567844441008126478505511515857346493745089247535294151407990797483769153641928068028983212887456297332351243766210263766991150883463339098945341109767396571861697681802206092472333449491537043348692551157014160786847764104985831633859603075161462800332989308794550315544997197113601367094510341188490221398685840498491624817175563372499777112591706122360278928805784029734686387678201132097122380465378008457708628355601391603021088215792064132958994786174996952029856033027025657902795318418180874754571261421188845576442614508678798635108457730383704796678809289148030991657087359139142688781172591614173988183898850087207301383118718285377026461454436219002697912962502621923185512719611567915153742267639024089339445946592516201591605519573163756119632390684652018409785270032032626832411377611761949283656737757387975523134888094525714910483516189997204904865863144951952541544010675028509509844921878144322088060070282667904272137848678144407944584700449195839444474257672456186727954739829505894578963751005773976753466344464488132194685484589080585174181665781565771659267660172274725501446859916420797259115072508759319656703437490789183805718049904946053804019183852303598403429293949951327899988957929188889429316253125363787509047208154165262441092737519885163384126861871505653448077468672072433331865420042826892728076977737063247610634964257382699321336344736731703508906535997179200034914978082090488881507877716946714441866680896061789547130739317516028687909447003042998467599961752352960001245429108516582285930525188196179195996242532966868237997678065202993488860869172715802310201687766882902090263294563639793661864467127634767082461804593514906314098897948806702512302449028752921561463336508537862548193836515570204872288647691077958753654829547067240713978847700363534636354989923058440220098425222402320073645360059221397718592094642236120077249523504111828588585812670367473822410809394743327744881903941788160815753836793185878829137440455709605407351606007430506670681523568704635617388658554532469024711475027392470497867719890999857728061620208696420627341172932381814289298336795260805836257592020703654806001672957901931076227452648431329049579773432806713984188882886437857821837090094857671895216797620089014400149943444707604570079595202485037643141405440971726906526731962996659832366781181451238083478330275774374753120480259146947520599063694800896895803757366272098047158779190912461043657031323506792065046124057529315326153023963897058196158537004467414146454362982693296021368549151025993109475936011356423839586933817788546970504583944319430027229238819881884491797017978112397262276451289162860463172980082138310906)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [302790409756199321462746027752222383665691337971,227087114043296522059937497680371105820960295363877572680913855526055722198330,120309333018770788968587458448642516394,128285187791122649653792630745916777921,1132588002462993027005387556069972948035011,8073828106687545720126447846500142990609884614,659898153056634926764460675364199457749967191645405302810138289608,2967430406040942752696154964602677319804362,577745123977866449919271924361997419575657558409225677,4481356459508333922265852250655828321745,15503582558943271688355640995337989153451755031769276474707949821725984230437164034075856669985079002506731,572047155266734761752383727716870576724682433105191957143626603451424200236781980429733769440758755672870772195176545024845311]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 722916759523216682643580184415583574873112078713320657527827907858460976787191378389805318877605736137454385227436790158430664374405055477682502617130991567111006978661037701896515414673715472056661707743817357622439908330580429959056748686204304765258208636517144927714904506574335709065513016049262650806565843031199557277133259004399830890244747524307072472573399684513623107957908072868243202799947760162297329940184600069497932399295807426720398049078585521671636193580900937909218772986670093273541592527346882583601210475707718545967933614324983492674727050553864858975486878115336453251718570035820689780408399994757961423351143495393690344759858033324012391538134422456895087462144853111564104084802362195636869026612088179283199313343923143169365666087256675029012767584576476570663723652450995592737277189641504418969423580560243351732407855653673203169020702993325209452805674516959422698125820459832747217574371367337069845102788015525387999302505768147063375439457975700506972653027048714200846234046942568945562314380563640208831727490170839437944569686592405816893470137533403418075550902228340203789843090579229148510886200611456636507267216168300983315881816215196124389737481634430417816990279600510605463203711885438277433498346391202907994957427737598884910797593160442303986501902081516500515076843423353710433465263245065429018046269914191240787913178367759424507802311407793442245623290205094958374194876508236894655231338338328593858930736598772151237360972198340015604679542910758651793753666063721374998657510258125199487093586825781610160735836137827375442315507187711205983482880212234183624536242644607488727800186561402233647575317217539550753445356237216649551607730445321512708454366060730360675692146238347804547310723158993192510587838457083162167047654665932769933814089543346972569096834180713665490364330002605066150525973385424617705491734905765878171302157768953261831589416982355381882640032490251755829164157357973091677961184198647130193308619316431318545477871140038563046186377440127692102307349717580960129170868290624385605914463135574509098063760617051367286359236189866897860864767447890497658207553668277399950025882014952617752885342862417159963051561799426188254910063986899884691493347716947598161195866218257983069679539181142330531019026796346201220074305332237763627895742762624549661104976648385840963917052223931447612519236154607196414313381679914071110152410316835424965702211960977794165866261034642012432217393948593929667916351019706160728800513967278647344135316474641746181146173421090590408665690423897358516328330273022676813209083665587367103191008322000228574403894297676825226083694129648154719273009734403990070502528012045870925367152777381727052116064063269586661702062128326988231942989358418783694236716986)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [15659812962783526569062085198849543,80390663881311664796666471794736194827880965711371,89890959818077196777534282937009072379996227511837,14686197878267918539238226717287966,36711271452165051429231565509877110340167200,11374746785424779349839894521833353009705362989,297767761025215142292821146044284806764,5387806432348279205700546340461,298741730129318095559304960720914498039744407155,2967419105087613117273942953059006972077711,9144291104124092714281322361418524771614566171,300704239262931756275883428421448925836013053763,231021370558787025877686749209032911057575423372090331609260572187243767759677313513829987814319968,578198365717096877491844785788266337,4516285765982884989921915053923,1372886670402654075135569589420128216751127908954467670889178984,1794921004024141408864790591378808062634098347267695193262525549773041203328170917597835077172831823722,367550121552175152984178522314863159148,13364112482025311994312601148992771479673917780395671005046,234826097466521146961941120605525928713085866383751089043193036251249358366516640159473966656890747,8451637450077652281172535165,231046915001866200273065212487040462810399004555144027861278497487856053861978149746451112295245694,763335006278817159022551269166894276837823196693374868,3100767438041957528947649714458965377825431855696907591464066528323480,20317621486757531910645613948782853466052040712976967583,124546711080725846100995796350360997392233730960953512047458161099884250441702690537953724808869622038386550693,528804518406159715863413404949653417,297767842768886324823196555219233154986,40242836260739172552873922518230955,3644650234838350151290476472236,244591987919657471765626490882205591470,32453915531416259787036347383130033,2341300877963929563555027906858278920300466,281815159173344406041517426980057294771,3367343201196612512266693289911,34401264523347696187571032771798968,766338759793916995195297696270913834044454679795050425,2439314162932590058354257566241443509446586,4736724327756878534389499069343697643451,90989004122527888791344183013264885447252287530941,1785882288252054406883970969004665204746176,24309140885626566414948164072607541318466512833,8377999082248426709708200587084491283891596494575395894508201292742272921758685924392256514664387,8533844406189608695456704453,38633434288765215319055734770460441543775990117328927897278199870383483175779855082984344017655510263730102446026,1929710330000007091117627371719226713853696235033356354418737457285179393750744798303945992984378582987,220641808556108853446036679698556487984037055462905870614630968466890859778055043956788078558947276,14802541633621589806684891992340852895472369916838245764383357008197652180081948287137915734992342023776205,232583703831276368604212198357073019520172097546567058151369977898091182383345784811553299837855694,10000216203717714525100978969502285309229188051453551419908443840431194042771849168290319563740199551259224015,1782891125037834843280741829128998537032148592157745678190353343331919495210162617203530566342962948048,10165348104068999673936958073964035568966540730673667660817550236867052489850220074471360899564128600691156945,10000222929788000843755838596498367491252413847429653671658888650979773801719578381908881238187341391572608978,9926830974076318555384292327848700709146923767776268675699285808119392269684746868050640644487817369602861011,10275442763706809425149137103934617924148001646129847406507399311706204546850196558877283464560556473959163860,10055266896571762560034498297985617577831531407169692418628590783125059950745702017302561683461984408049919957,10128658852283444848406044566635284359937021486823077414588193625985441482780533531160802277161508430019667926,10183702819067206564684704268122534446516139046563116161557895758130727631806657166554482722436151446496978903,220641808556108853446036679588061146568720158264463109280481012150989023361062843953607354395764696,1794921004024141408864790591378366310424688322068856258778287946481652672192871055002664318850100733913,9926824248006032236729432700852618527123697971800166423948840997570812510737017654432078970040675529289476058,10128652126213158529751184939639202177913795690846975162837748815436861723832804317542240602714366589706282971,10293784026564443678587164044100952437651148370067091403746855211872720170911175223723281938538295639138215900,1923695390498705664420265046249579472345337506454188160333196335736654498912454183420779474223135565789,1886785534469103474764451405096526915283177696442603019526223617098241523693622987435765922006049073118,1782344312356639090299648703572440001057176359807023602710876552137596428971411177726125282427752523743,4686195607563086347422321210982630628259083903944516456682451381827380887127685588521439940605685821897039374067457141177684436960,1782891125037834843280741829129219406398514652164746905819982994789198917221211021706931160722008287201,1923917332946475094407793499916712120254814673923018719262232391634404100791080573087988181896609769442,15503581737923242524590525041445340473830310042718347566177932657057731204353310396216860206515797140547578,4605882821716902386177677941362332504556801467897034185610733213942257133996347997574908247764844035038095359]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 227428182059678737020732081483261558062522274831360073575066324458522596484143943640326362848533274330686004463337599716546323471917752800548208834437939127711685814737964298313988134826672095256359515516866366421338498471262538080131745674349350120108642032597160008681496031735625894124175031051729300425049290783331000239985129199506454582336907891089425432760086884861978401624390988038509652073819386820617076922870486473891040264361432763462832335015327162205076808311796316151911892508035053934441941197455216293842291664703933031329827397635522092797822398692730582836153294460683738638174426236626230279053826906466878309357755813350261560515860259709725029001872519178082947147004401154273770276107735584925876311331123939100820986483602417277900461693927878665047972047289797742073959079201006945086920071328355741216227580497325491559023169521845533754348032871114969386212212266371799282776618081036409519881157142657696887025054595780505420830302726120473826295941395089124208737824518645417962012351066837280618826483159059990570065411465567850458306560320542741538147328374954057222974086847475380061263462111229185507111953184356960480761478266230133696874432978255366499581554141279791852871211946599050043835728622855399394949268662601549187632584385741660081239581960431203329348544488991976127043959828547474412293738722600966792418318064313015446264172914882950475387415481640545959074817470804069310174252836552202862361765725369786904612787214341883319295658774581462597629435327098270647751578389129520239057989494214237753183184641171150242570610013875304943371266844834355386375855055421707840149426471293689933025648749785341413626867442702332960271386688994158376065108719784419267958447906332470590111221987377297550529052722883952597822513165331914893384317656362657498326298354507394320876357070648596179332643848384109558055924919493079980594332128179280178432585613183947076662693714871910154502011421719244872643688819330728693797178258271042492516554218055424456174015837063251806588320834754248128157238099959051278964777005083224736899844505860131364119414103540839670386630293529270338560983957713716860021518041617637352957808253173145862377084517809852408209691895817292434591389444795852411938747248978942612160963349010222513130493252088416455442717136304533478206938487987497021198598186122661567364228418117939516121013723596043001034935639488037356951282281133813596437317616353893274904864638119053700166083902338148324797222078920737242179828778971732639097295592570933614919679440939665979840346282040970133661600510395420569569287107313401723259413011163788474043561348334087280093294792875847847565671384043214999925568885423422327782411497831235704276075233522496054463288071380439441036048613265349908333508368525291018514471502662178949768108753298643391994520738756649728776612432521819811696079828761864421475221934758705494213862070843491929080042613580259564619696036247207023318409095205687536956789515662404622701922562566638208586697326696632350576822169777373056874364931999007342014582481417231650592908826951503912951608382378386319106341167022926223560)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [29856974723800044570451415052888161,8377999082248426709708200587084491283891596494575395894508201292742272921756767408965395192850540,4736712157835671195938823138435496552567,34401264547526950503678560564979836,265862232476089331815933487424825731200,8378052046676934649350165274908023888491347690586822765494496773564898050778822151497824820373879,8377999082248426709708200586909248337738197393706611926519501224778813589701044052672853089298822,8377999082248669617439331558351985002449874307619730370554131391191236119118484702322173983959432,8377999082248426709714533850455589269188864423953476423645733985454716438968505737596687614061024,8377999082248426709708200586949691550555843295602060819073103139374087199644064546559877141604844,37731318683549152665279166149371578199691703768934457342567387041208153944030670543440049678626906536965304330733,11449101950999053099983279068679775278484208321713034676726474939841885169170745402305022733387544489121844263699976512511725162190711295]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 618034066738473991614345728557163971751417466884994971849974147078294301600104147153470067879392857346562936497980715306362031127571188517603773670318004814713048310160568148312367226532934025177542074799749553505467836905404501865515536975506912299114369547846931516422379279722690204533656218384181896064660508326001852560108094625310252455492826812417762728377998146438518554878528628173839902405012109510276515081177337020749160801523048450570414654817442957271199525147519959082469194346163932392574552041857715885480468793332457913647223057300201421326372000442331916882459000136837437376659473588404089267168520266110641375623132442435449664080528556903860731930117655400190215296743101548510029773907792976924906173016462348881588043484447734252251861888208120797955109811623362270980647153493651561190449897955685764636764633577335206147987264680087487409698553851780786620729778711403519430472831064304771146960067580039148879073894168869648388208928651755294549352275368335497339506646376530766988671342851731719591820304181086043380920309751117884030819981662934005386688928521191261451237755022274691008518056896376212872133365154916168904166176515906704199233539064869849003383567964590412316691201533447622199518132060468399174478640638150365900304514264501729331787680343339361180694900332411022224472616508736154647608802501483891436239360516138804555911715417630147196746504899396898819541869006728777484614252301891570810724121498632210667833204984998945093796738808580828926294945002089348748234697717478224840655018773339352781735386884076249060276676040375635928050816964145949403715905455039703559580018172885141706875905115964992600966024068568470066261128495982995601126445087726825946536382394278734169037360117514577471890465751687299757248856603683795632429160884699991698025199717397992644136733997699269412757432844848464275873184827899851110227372509833699283455280880688906639392250776054556141838842069888488247047230250151113001566646625036841074241528354073551801480883809613064119720516788360791918312537499196813369245402279749757192955499914577421657191933708416603733345170773044790532838059395428753275662530449114257829872473512066287720025852033654082615028352073814711737842797271219677576246868609209811314617315681933396011739019228673164053138845566408598938227617404122688484363188660430110552082722409305722192922626004512664211311628946043020940849988705143460977157583255444905432589165430477402660528537703172320833577860275692224772860987653782384052688592183097135303405443341363586832314960750223136445848496674781447892413802064369968019742344102643819904126724571353658891684976562901966075102528320573568082027774930606647925110989418347033121500765621482523489752880113058885229791028551299152337860458430686346757367484894492068886445344627860979047473588770228541632478224222)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4605853704214400821762163497897229359815946504157691972190574523751629938689600504621337388298675548959386135,2967430403525418814597585341019595368933920,1782891125037834843280741829128888082094450568296985577024997165506237891122073779090952247725573384738,528804538226498973040638127528585763,27292332852844251075358860620142095317712784607588270125172868864926491732037021155074588650020,4199325962653197797241613724197,36347989610424589054654002088651302,34400789154372463027592879684168232,4912455596463226243725028272682,34400957528725801154438953674451499,136262178536884356192017247419265722924,300704195706788790395760103928907553852270684717,160190554209719813444949550970515466798,29856974733472189069246165207657007,1132588002300674329054288638551384045660720,562238001002734481281128654889712094676548794261282396754077186292544647015177277640522581306047199291955,1050918240397635589228058185174552110180916,35536663515717579442617106156464694,78929697489089446493202874525394299325316730726967,136262178447741791850429686239812069944,81921826240823303112341429191579357298815383808081061857775208199411690882383201207988519801832156201012395354682,659898153056634926764237640688295488628917325199650208854515821115,9813313462074177831624325170201833363219524156,32453885799094652310978001356728893,27720594975988344978019713341515456845696363917570279337163175709941541438,126764632968600562239,4536115777825355249546074106434,362234994638950804198923845641690589764,2967429076082324593615475382930757362559558,3010985219048204716938787332682023693625927,2945651004599344926335928168654102345722440,4333295842650173814526793290686203537993,4199373110760162767775937899083,4912455596463262281318677260877,8073811773133933515080201604500791545171814991,80553385211664795711911521978771629424676099982355438952163921,35487470508466857282481726778534444700641882,32453915541088109462127916481751643,29031961576633902193030898422817262975115835763637494557048321777820446888458895444600990837342,528804558033539157011321131873970790,294816733639495939345880299153454550860699904624,60277657795733895701484705902246363545378309420521036459198276252132940383289303168118615605259920024661791976056,15608849741239483920823462626078469270818854605361726658895793888800073022267524737454440651132760502676091,15758912638765152093878301954372201304317943793708663367967646910012081565399638050949028168307091330673276,217571327191972545202593835885267172458427973179303758309021675556409059149141357413898490283666046,8378003157813502621671429188784995399916118345641188933892379151033070727234196842346109357632135,125390718571410192417267583793359345813162556112471145859313392880477043364668372019369705317420123224287586958,8609073220688910203893560485921865504603777687,290802583170207788659885270475169223009342958235,1057562725078451573640943431423785517950746063583015712571934647486180850538112070881554041738300616462416964856476,1057562725062773086839097187790565222885463251219839910404194479537031014805512610154166752097662633211694004939421,1256565432930229941233481072042256092828232547373900602601903260014347805519380499193836924290714380118686,737268005475826293978226111808076953427537776096138680070784690851,11419370053895838861995490939502920824040467115,1057562725096369531578365865108245056195293617807988876549811843765380763345822405850995329301347636408589821782700,2967427747260402916223941404964564476471982,11419293827322253657708513373811359311058053811,11010178381725551038460144660317675635588444486701069478580,9635038172238062894062288987299927787488160441,2967430405716394486055687212578685037161155,24309140885626566414948165253199162035877817028,136260555765832144891215490702471572166,9144301998477233014609364077439847851946158791,1318096325729566054259238953730192214886096858634772890727328460,1631361387635002802742304345586505555779840617553242830,1855890617977467866256755615828755073040978063210621576180814961347210059519721672885247661046113610448,1856107287260203313560559116121158589107020585479590492568846777768440242586640975470540817824189885137,1905103759289161199631071111248636994218010490426333673681289304366137008663154085813228968379456531156,10165348104068999673934470972033243234291928819300004459122367339072409289355546736547678397839504021469113045,83124224976834626032920745515568911136726673546310518384731367994774145507757723267077899356602288442797673523926,81921771174454423420241331450012770578710324081269458610929235017349654486899043744024485469429286866845322816215,81320544273264322113901624417234700299702149348748928724028168528637408976469703982497778525842786078869147462360,84176372053917303319015232822930534124990979328221445686808234350020575151009067849749636507878664821755980393177,1868684779922844102466981902060224725539844285721422347823083688895900405664434554769282277202855045850,232556611240855179999396410042612936509223499786150370312808009659460145686095276182463286574426843,10073608159429396813470038136221159756660066219733273214172863785496932374312007344224877655715098994006928092,1238647474992807507549021533797708538603259383396023406322703347206637470549939211630789904344541523192542,1220729517055385073864561995553161205234169316716187407955691027263741614015985033520112649599143827843807,4605853704214400870655005940856521479811143605685723435407312497701390562826767745540613356094562007190186720,45698025955948937725655525354273686371991495480359941903217157701933404193973049604369052396130535340403649854831809326590689,20743072342043222871078391877016903490014911742324750920709389795585901166820897792375402768974659437898481298222803908143842,15205169654215291620354217849202172641589069737422724659012770042837342973884354187166359632923070109428451,15308197912355470614039860275633190121832319414606109481513974507228757303013815685101643111321053161433828,1855890617977467866256674090959711717750103118835386270741156924372188621453990424650382680143989680869,15203455942471416760374674153141958723133143875462251672804748910042321925924075979479979621127810957028070,33137962548934214345569134501651024390549150160219013031412944568599314094620121809610372027523871540626866820068626005076711,421299992245101963597774311313279294410725755337803535704358562544,40242836246231324685605836648917746,297767842768954025997260547760104418035,34401432944856372511155326750599924,766338759793895206486339500570418319042212948079291131,3961619713264771834852264880892,51428221709605346413512147280047970172886074761875486157056778,421300393734386803408621696269196410656523931987842246360696892183,329669314529127012267150834990901013272,329669314529127012267150881179784620825,1020401644073672104150118744582035448217430502207026798737786421923910926031087783589424784488634746616545624042270,15456547919391010376590186233217364699241387022647941271189167079672016074551268246670795098684516783467313,1236407730250629703338767692827051047108617638042573907637138620155716149762887571822638842036283735386931,362233777308130038105880238570134940469,15758912638998812342579725515383709635452629925050233101531491793577550691783281712319681468526564110084921,766318296094605451030053127822903878407445277968182083,27720473620024831960377197373877655054143556755790052324056094124268759885,11010178380629424810461967471664912011051232221959120071502,11419244798079120831318392230103680640201272146,297767842154857184562405394659655297877,2967432401262328468134889683972356111706966,2439314162932590055935668003170852045597528,2439314162932590055935668003166453462215515,37731153544924371698782227111091766568029572563222969074501971094347416532619530478860876118701591714640466914142,24309140885626566414948165253271219629915745119,4209276636240164724941923822433,34400957516636542958292661927390055,32453885830529675334199533073836905,364227619351339521777240319004015733611,19784816082737261471950353002553982085513922167181519726,36348613544293942338454814940212080,69691372300930018442830211558259,562243742636088842331202325371370375587014721121589653929628070186685632727131097233187535500357893466996,8589247504806682855256206197,1942287055078973493521010046500199217995097556851723785888905526142334156559944862047247972675914673014,564484308298171417999236587799606767946955814159322055615270166570940851749397456331421468954497237756791,69691377136633296910143003405176,562243742636088842331202325371370375587019657434149111843739612281123010491469283830431077803500085816185,568964071289077573609764074199418978328438356177234573318382855515827739731714232851647331021193511807866,8378084639252556001114879926612531775042560455262038212096922690932478572383322907065129078205307,4715995396577785073126920748347221868136717543619253893704728158351383390184458090784233348298842192711101308,1022712923448827228546632964130328086091424547081664732019651075485888871437039634312272653181,4715995396304378732529044257800659089747014872950710414722313049454167816043344251391477359484684260975160190,1022704966094778638421783510793113951037957166575147140149491294077263507469691324572224301952,24309206231140994810961018652428933074285669251,15758912638531512204592919838716599971750386487167450311542217410062768207824205626481122498878858950978438,568964071288992016605634679035788688682567530073731030794960279453753598183713895576472673700216618199943,68632835492390267326272609870025794610875979275056689645302100864259704273184082579249964340761176969,45699609612462745253161005132354254391512269828274520057697163550544692613341959777404148978686593693903323755649099280526224,1855890617977467866256674090958938695168050719153464977694307503425392125583069449099810524758108384145,4331966614783260394419316114584426883986,271180037053622282836773182719180680083,3644650234838800511252675734421,36348613544293647046386061483715478,1339479681550923615211037262191969446144919,159821472710945750514543122699498660234564511553174829640600,1022708944862935950253495721072342911524703743432458353237911551774073726161063534045268388775,37731557207405215532543085539630441695851502008346012135938151765582084114423400952302362750742404044726047189941,13364112483486902872745893224969262963668161240908816034742,37731153544924371932413959795462826812407516558386457674652483923834036908548695333196030907841469431189382212538,281815159173340778526170805745641302971,10293795231850006943766378367889425863763453167810508758233173812512586565930225535124739611582013411122326467,19982861622743777738224992282155772763061627845,32453885830527166613062892896103366,159822092302874043507275937830464698207465981859053208447943,271180036964455537027206124799605353417,1234568643573505059811688558782888589407498063672128480867549205930559671888402752022350244810,1340494514342898336297647734580176253782174420142757165900628509296987499476096260743886908363,1389383377774926002368090431102001329647409661590739635915895880081492650670416341692288445388,1438272241206953668438533127623826405512644903038722105931163250865997801864736422640689982413,1503457392449657223199123389652926506666291891636032065951519745245338003457163197238558698446,1536049968071009000579418520667476557243115385934687045961697992435008104253376584537493056463,1843313926309965547691532203154447962548613685933358144872172445220865059735716598411006698059290749905,14600964606825587427734722187089691474851185540275019358668067075744198359539991330900209704173424487803861,1843313926309965547691532204059625799422889707783001245721528887360732903663716700837063190404082543575,1807224289351045850939385916405571619788942699316091000983834107432770671350891797731816739317578050522,149014833624924935774482665472245805054880279099100835196414025358825460986003807640420582686720109533,5568285396541668152618143099144121067390798981758342635162017223298565444831394401040598608662906787709912161403344628706,45039441292071396088958423693085420093942040253567718697253247641251886213908809297129440029926497416197526076833600211364837,15608849741239512440820254655631684043985449968675878033679939948187185353336171843893727333395119638424552,562238001002734475312764002517245022116004090076935875100251647649038820795840780504084838338319848942570,4676909069105394925903251599885962685419,368880972378460000182699468181652745197,109478809488669219427327286965893471781345343704714882217061360,4519252540432814732655928715744105796281408413353532259971431592909622344952725675635776602493755593223626082475567066099,8507030514278351935930444788,122494518809091501978211139165360690967482142108958372850624715344094898771165898538272849741742877695]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 7096701872768620664420709447536226984961372448501165084606814215493424719256702233023951400550449651930470139306528393237787832255529465517791042786447827889521107775128598370612923031773926720751795896447238896565453402248751251183399066667608484245134594546193404804494322875514792363144677500810995525203388217302157364533675256998587431692176048546402501330249901226196169702319470227036702230720897502067545248556187673003692412762634626553481703328468248730723186532546019153645160855790195999649241666759695711282260827972356179307466325601651059009955139201871997159325881836164131031361011549021419824718169427827366627555704200701005135202106109467643106243568752155959696802234053111317456466414003547749492625873135019294347777130703438684723253527243937217536093898947177161172189982602213839338051299252563216665970671024609273157187685952688620171400015924414808431681320312721179601873557550473221280488989796093154750235546367429007619612451682145001924754701026776548976255144147560187873302091698604123913154063995132037406757520487755751258246356101630994558803539638632624275176152066522372163289354457915591079215488661449147194801415947968602595743343418950533849581328736383519359593109915220455178096298277960549066050613797471270825936918390352787165669120576431369444629412653427671554351958577748359617631479732079738596356338888336711197261620031199444841366868269327290504576310257186123381583876562937500257286501085748042733998549350504636220499168414800318924586024361169469100964975595834239188874784273271835130531409993351693317487976663328953303585138422566553785378092404608052053768993860954434049642728383769218518856062935452317435310598938508559787507510860880151253223611756027959087574803145976318257462482714460718318195612683438229204480280046924237367720101963069264710030766140387517279534652982179918831305342432364916815509353807100705806308977243392512129471900335040961938331171725174618272152782137911083449386590087927319721772956975398270839116463108026998932826318295538268870495147127833207412704555937505736610861071513522251685304670874641094223883602449052752775456695807457900213644727639182350536308065667581331327918535295759133513403588788912301141276112666250628860733087216770788557761729204378783775611448367752638320469662840940667633750469365472020234976495698745520697320999158585476569500342816006739195740044907531957253752019447305611850335376855100715503973675058498078943226306453812425004915763684612576159028626372868846019000833463373733310472966990440430704588242312296497823552626979245200838538459074713334809826388054684616731354318828129067932117413688633828237799289504563014183217860605766053684109558730158462752105813013710088286128204486791744026612270888102219679676244109972438842435635087530524052509926191558209187440258012914959147965639038789551378720939990536157804710966648464560384807912930588635072616665847923973533352213900734273114516094341629690014846914218264589575484261242221951870240512690444743179096816380448502665822801019102274111341217646804885227393132184905095793781037494857738488535195464251848265733165464293314426097725281954234425628458551457576141306148729267139874699642402990580499970661042891111352825258959207554959178824559754954063709703059885139681332993764234736197185600821981938035170617882047492284138082810735196184085508282076522736728392561635854702609410341010840115908414722837032213439295423596882948991268737427973023854400839204901386013727355519910816394773875659882025087695000482741242648792659366151980966369591183838157464057201377883039693539008177891754819706152808559819137457)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [612000140148179729368214355342492614217599777718919355796768394503679510501172483151279684064257953419524210107198481,4605853704214400821762162708621271221726580043009738692247818259699708557093000169216134686546668231864724500,1057685968542481691033976748578565672291326532441465001340217485369924053322662931615772614695501885255435608501271,1905377165711240515174997117477764524425054763047304945719611516431561238906128734440989981463285967907,1050918240397635589228058185174551841746113,1905377165678647939553645340097469393410504712470457506178130506907971142544159410063782551365567491290,15608849740805599322485571205918514205116241178982501772438243564573768356311775504426627004541558008687837,15758912638965396802930811258876555037453004852872537769948967402802537520223783852879864620739394900438238,38483127561229312382197800321360281148781936141678689241480364993951124749859263528398250958449041656195322064201,2532094851809447566299152818216604155393930987277693245517354373164947745520452424798302208864486837636068344599045844341,37731153544924371932405808170173320856582845568283090108386952360196366236996733208169215154599259868054580997507,15154181558143505067743078274696657219823252374694357609878996342664844807024626646188696988786899321728417,362234832399535420818180432880251022754,7346998535852675909876815303982484091002699893505221526908772134268324,10055262416808538103628140747426300877399697578935798248758734382404067415845912660762430981670851517591170472,282479773240586896572037831284509420972,1923695390445741235912221659999584957489060850410739133565049021888760649902712086280033786871484100013,37731153544924371531875636909025453848384143604482829666291893630024785885347779218261695238561497266264630996398,4605853704214400821762162708621271221726580029844095320165812938514678723212219813130200700839680775620242863,37731153544924371531875636909025453843858916852942903547349860882117505948331921529911042082080919949320831217072,37731153544924371531875636909025453848384143604479537853683697180227938162189390008182370991597992024421506854321,37731153544924371531875636909025453848384143604482829666267361721807385871535550879773637724430756075544621723058,4605853704214400821762162708621271221726580043009738716779720266386786068939854985859181321264476259340103091,309093609840020451589158665690463912267414491561360554486489069114201821146832663469777637326919805720171158035344820,1923968796871896116532163386408264306030556703209897251429230566586045839399323429788389843467981925813,37731153544924371531875636909025453843859358564709093322127683447519285634948477444957910179025679243716793052598,4605853704214400821762162708621271221726607006247013345630576885738218859684599065070518540136162103237127607,4605853704214400821762162708621271221726580043008734478581773011810996284117975337221904963608106528365718968,14806495090107642470874993123260988897515767547020833448064009204271344585507824211740822955213371742465465,1807435017919837643212104280413671229661093826870263711417767736361634004044619278831318021553875168698,1806888138489047017702571080012463506521251953178024084663262232864981271350453004205494955042054188475,121294906326930462944793208193214367869248799430662099424416539761659857458665938329720980630391572815765679548,1220729517055385073864561995549542371161678542072717747647501046523875446113927598213808809428236894318013,24309178991265429505331058529250398059671432638,1868467309644970184821956789184370901783815655782581995899351625508598464711604715346066693674443582911,1880497188631276750466751007784127793942026814955932410263049232901707938704511475774291087600289689024,24665990914441919475595630021612771843767119297,1240887219734985311759578976071944161168104662289411424623931638187919904974801044386106334947913582620098,1240887219734985311759578976074658369664773351547829593461600948432549572954549046722236706867681358360003,1238647475226455545475814489834647340268516246678808538574103954953901067207623107060137926831234900667845,1220729517289033111791354951590099786043543082700931342294904042146190732238181819497090906885062043741639,1211770538320321894949125182467826008931056500711992744155304085742335564753461175715567396911975615278537,1254325688421700174949716585798626450215367765159451085318403878660647610305884233677804069284136150478283,1220730338108886817768528018826377937662948305135167776437647167464386610712212562512414312613321470225869,1254326509241553880926889653034904601834772987593687519461147003978843488779914976693127475012395576962511,1227449572335420230400200345668083270497313241626871725042347134767277986325753045348556945093136291573201,1236408551304131447242430114790357047609799823615810323181947091171133153810473689130080455066222720036307,1211770538086673857022332226427268594049191960083779149507901090120020278629206954432285299455150465854932,1880497188631276750831001425076451994739425922485342205258768124166366466416924731219607421414338047445,1229688496024096290706791764669101939777496434803238176949431692683100945618900239659201947481555547041238,1923968830258915768654390340348089139060264762867993131733839697313650800191650088690251049818346597847,24755193895236041968161772894703365289791040989,151202084349707947698855167699363426420233448529994047632839795965235413985203183563644095863743163870,28669369172846363669675115090280393662448674389564957904435088777835367017101021510900346105311,126198030084238697593435131056766930074475344612986881674052273344484443899733630933171866889119069710829333984,690804152449224262842832007263297284221539321101062024655269207850713121607256402524921012055555986391198348599209442,562238001002734475312764002517245022142980495405368472110871110535980047748777676311065899964144898125283,149014833624924935774482665472466660937977577140298747384006890173303896473113260010185783461881687524,121294807778161807121407943665754020143602318122983200259791616803582106860779730857180911831626390187001621989,680953650863429665183921156016915904408139396381438180472243080351389688642161363369002442647101872967721777801309671,309094662042184062762961230115093540639858158922975400589162764645861154374903819999709977431499357328658088484515305,680953650900125643039762247238261380770269386283445662988282134499651691164382099872067445491834757480996691601632747,10000222929788000868205740868112714514015482368225575251436022837381956097492532407665425010420552529688505836,4605853704214400821762162708621271221726580029842689126705599285301725907240175297298092161160069032112664045,37731153544924371531875636909025453843860794127949230580700061095740112616202717155829662608709092099838238109166,4605853704214400821762162708621271221726580029842890092100716689745365605354966572498262525510689775685840367,1794921004024141408864790591378366310424688322068856258778287946481652672192875890705942777366799560176,575683031308177461224747178879534031972691784566920952318895485467671908957530457245401995835734948425201,493794121430555888925595715539741465560531164682456630590946472729806471489286239716728715507964655026460249592802803,4605853704214400821762162708621271221174413345696927781814935857028092712385519301837141011976548082367180276,37731153544924371531875636909025453843858806398041406021246453501744185534056784571080443933529172559297299721717,15306484200611595754060984349775310326469592050778073592006699673992953063073965967657771632343546585001462,14800301888879412002474334542633305820714322213748320356525075831610950697189240762469641259845055026408951,121280769051555984268455521707576874674675864312196443996647989314267196126875693962415397334569801545876090360,562238001002734475312764002517245022142980495405613683370762485609095496575503963880141716205766812216825,153389335074490959623227669926481047785586617960887260069265566571645366984402559486867609040766217722,4605853704214400821762163497867584775609344287365680445971608493236454789590082130532533572530603940357713403,4605853704214400821763655892646806476047242231073273216031603578942628480246006278227297298816024944402607612,993532060070346623127187633828469757337658999356651759710938887146392070041333423116792413478068574883007839710717,150928678009110071208308604921084165174381110637652443857734600707470338620954535357454369964710538750,37731153544924371531875636909025453843859910798784885259823829383181920552566237559449672236115414461069865889279]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 8815438948206522880443026335388485871496838751766990187539236655814709039484713416561902917944348761342341442693922742791189297073973225427966318451913939026355429055408885562965586124276345240168960541645715673612257691546640924655429529677580310293547015198705536869761788342733993372097728613701132247120336457175440729706245732678652753461027834902833026559621574889459445411061395365597386380549494166026367622841713719510791949258087554116588515542184941563535246306198505240048409107420314487265082769839500488442808013986364299848911402804425955390416177926133182873003519308926917759281772452063525784159206179146685077807623134497811340519867253807557154772776226533510810048889211278426591186397467407426594668627062215105778037244530382142393425133850019750675599595183292718307328861479386357833740258126075859918152044915225221394636545789730291232938817080225757461009042912223676666689440210624557453001825683785926677738557344832252048558216062051784870870940401448400810586600207719082769276441932015418003557330770921943506767733599208737146497031657078595621337029734748737890565392030417670151504238476739982159783073552784721594576209534975774188934209382858706190334607512947148895724426573837576026000080021585046684393568194041074426292075072110381116227609842075915758123085061130039917839578406342769233467504798792952250936808709493808861397497558041132190336247409861861427310302628374943775520114483074854738709677440464377164441347160079404910875644559118302799987540238389708214418743988480070081423002091177794166673148341739978657402633648861474597966490992357938994914095631156732846384810076914994208010291884129297017659117637334520385767336781024234247170407496921169248392655105409128488794417958120096756897915148348273784361676910762993300174221426944140159556391108119194068991558756387376518411228564055235750219218027536771098230230971229456652864968985766741827103641420513796211240221974387736758311366714329394896698201377353982788945032733662436867589277650409626897870347239720453757146041184487243701209756731990797309611104723665174378454809575400047167115869945936305607289086429881471934144256480710458164716602975420679802568649484505902104052974336424476381510235491609816452227860207003804714483442792287206531666354295841331818400630045133120024831973215795910225122431096631011626357813522686157795427381966023128143452895267955696314619670530768884415980187792064338441282152881623259548389930216644034785443683025388053446095203649191350598671416168538085250893604515353433405600342874782468976180896942595849005910391655285585161978827262164844973984756826940241733845870702530889940180621854327753715144800235838803232993680840453404933211507127573343523340815266351508644230617398838227806948270230341364700510742392131764515796015539827973642942587085268170407689804063739874102977865182354532730682988353808811735765837600972645458542177498743217663172231077200612821245307906166386304110069084389419470603863084102720451173586761531664171220967948506250852747841591827718678920954223735558978904136782989205071115400124678070755201741256694850643927216158612949836)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1256566800762940300752731734356978499969177207659973885362318056304132305708576298203683828081921724886529,5497978673348559092890432579722341320061284206116909995275850217339554410533249982709838281101055298719074209161006919171,315253781128367719224102411336849844208059772692803649624131311720213655711209285737938087431963782705813575975415361,896850407331178245548442100148695351711725145291878642846058524226,74707048357932095870143353923340516642904339386020067494259266966057732424280810179507724002601732129707834584643,4697647407376625046655004922041049944367422362020363957080472159340501281677318710468839085969186557106695748,309093609840020454870502032631115475199952547958649387016066353014811918261606797954867156947097584638394723861638725,359574915797112687895976038938664185414,309095714317708272675109380658332112617801215351278096044662648352026886662177988616346313079143049467346726491893335,368959797784803694205022309531574669312783099435679718391912311351430657676305481053853816877672118738718611576321359131948723805,2967419107278430314271948121839390065536606,173312598944803595734857710287852997991593520986324572150530410203208741850544150747271214473281155223588675715522074815026540129,4605853704214400821762162708621271221726580043008734355970150178994095536955427111544603081267611988605906531,11010193347502317306906027066050362650326565763450309553785,265863530837507263562868427665936133754,15154181558143505067743078274696657219823252374694357663757255763947968702653356561633262555383655112486544,368879349547960068857082329375143505554,37731538859416287611922099809831044028897559653611066931549627332459468465827095136662001528722351883791003397781,68632568481779110755967474698482982592884184446528155648812432069637481454504914489664338343562948247,613662988083073571104407859966930474658749109865557675,4605853704214400821762162708621271221174305507556567254623984257202659819051044995495128690806698155868008109,4605853704214400903247581562208298859664535880930474320625539416915800463958666283985499947136427745402269358,8581055893112080100320676577446310419441365828790221452888923884892657420426565839361180922317462332839394185958239919,329669314529127012266628415243154861744,37881900675716057139197920274467869843631816973387163423565453011410624945843215973713630070563863412897891856055,26921592305151374607656788689625147200266514507799584601389280272289307861904078616994991156924,27280110636986244158840035130785197756611572945084789381501240991375678970662425877283269095101,5578734316360414574454153913341798859042719939482557138175218201917493659731466591420619598269710248456373162301037063870,10348721926234308461267340090510607944369057471,1263271719267635069261887133097939809644226,86604320733780238369917070433434144646741247831748,5588652540107608194339598943647337030973786363324029763363213170857197438073995711093401277425750786068722511107892293321,265862232723678545942227750459126427339,309093609840020451589125217558736517888900388490582746551116454767404359230653585884407841101884896948700514089021133,1344011896296258296781063657258440197182714910965083854,151475490690305824189401730477863570515719402995375746966841043359072826870754379338260248258966302416,2967419107278430314271948193896984103464665,37731153544924371531875636909025453848384143712327552045072862395318155314837036857591790578082202533209084899036,89162127075864260549386330313778622877701067878113,217638076786845073642668680313598454227557201191131064232220867105947204005146656229824080977702626,217638076786845073642668680313584970958795235387815622195434224304960680068612374233659735443353315,225013907020259466270938989642701705605135497427469361106550210258610216777059696965487710447972074,28392332280064873561942606476656718232545674688026390574348573676723171160333207718859404062445,766338759660074409054001255915629131189409929249599216,2582561437929809261481293758677591766535154715774539413121011743977589463344836387303382794793510594930237649834016354041,38483127529870698006611906596071336260354881045239394264844052103671338237912481268225668396010485380277587783419,173312598944808521737220965888901822435435504111262410813046215354657485854149576280210182341415827733012568935702806765087338236,21156323113379946501125606187509892091499568816112427680520383470651703659642371424623482428717700124266498232256274211385086,1628370059471126026589334428021918182617605791276871426,1628370059471126018613804184132073417548329652391522051,297767842154853556899502839632119213828,3421101782754475838185337677336795674262257126118960211088143114726487124801701280416378629,3399219560352445225930500858418335557297837055483876911520762699743188106933149811892924166,37731410439173373129285813068644034476721606378279415028014455161265579048415627498440577333894392809145157922600,37731153544924371932405808667496623959899011326294303901855212503746317677544602791997128055652358313365165158186,37731153544924371932405808667496527619975919218313838898166826380453307236741951407682484732130299824264989224753,2532094851809447566297238606677045692521207645192184026768458039045905231925777729109456782605829433785325702060533985083,70273807532736506497161520859318119137291477608266714523807891048309399616591719080918750056958504764,39017181248267001069321309791119665069330433488477094739964522491200223544765603245784364222618180681931971438332981882503891274280772,20742921026022994463106978392492066604618119230437599382472001484674646592371643078976872411351263696354001904906122981125977,37484379015278242631172371360722779,309093609840020453503336830452982672797862338967872095760226673183582513772147199765060852053406527887444131136515943,10128663331498721794930399263390614897691357223405421904303776916366174376849557925305144493732259571882372974,309093609840020454870268380530060330102117646194078094512056990492787214507359164420399535219720194082725631665221490,4605853704214400870655005819313721257190279036177558006267758655290354754887324441449494439176146327007506313,1116254448688469282808046657394657829334953,309093609840020451589125217558736517888900388490582746551116454767404359230659030402278576117300310942419422380404650,309093609840020451589125217558736517888900388490582746551116454767404359230642694854743247755265652923856318080593835,4605853704214400870655005940856509719235341684998476798971281559814181362030062944215209789608100923841818553,20742921026022994463106978392492017715257242490262286868772774093424685327775695137367132657540844080898321621689216234794962,37731153544924371932405807671818004538903759769773551002309339110919090399064772015568089904345532507810085056493,6269163200646593331340992097298486470707592222530401416938341750769079891925300617261507181174717817280283529658284207814670379384421834086586363903]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 6025152610422227209794097380799846579344539316812686485620742091701159552728217311403982576780901280516075636346504980238628317961881403230170117500131850617656123111754977931220771495853186191911089964064051009772023007427225676351534324282317182825863777290039041180485676527361784736098188700949206977625160106677697388637790904959119020737813847213348817655183311493958248488372346143100445409781947086548936507201966610390543428383699331684589146335353360880628906387756797380151139329831978940266926685324460750388221103637754949914215519871675965063363459281960208701963220603169093640895330876195246171598190920286752804119369149314560894316565322622841181703356652865251571740668272535680670858222272660163479686693936703148776750527348042302234996329427094635883248431863971614209414507746485494943872170262063189024652907250584492630778186346881818631961477495730646868262801786645318711286275687967480156116702294897909433587124574176426598693965304932475374937487491251340705506909965060116582042448315648632227600859932909013271598110584677174818080795369114077480328269186934622175083478022063390976203368096963361692446800283315372904370296361321462086554546886482480192165127406773983883976271969573369086971411777002531451268814420331317366832769954369241521929383528995102171825920100503801195571201273627094637623843454663014916998539549361085564251443881288402421015662886349021195351236465755206528745164639410372403183930292587023878521780691049788058096858027073806595080316479441465846984275954797908244121806328392743892809377534612417934692206409738259954362859655642104865142589948663802320320471203631017455002932525740194180628639974385052466431891604998142921526602331728038206325205601153478186399356602888407978266346593986770079322592452001889041433811016190612009084084576201300003590444228350981735860984186456449033776392804680334470777202799477363905482497152723663946450360772661169262324730506239580276188982673314496474147254005668614330307897192329150515580480108719330583899070161544221184517076286887034063099924714585638015968756266028053517420385190234704244597502165693902421127825541516614874876240245284895392269648200640419973797748660014961432854584980830778470801306055977017091532052547416137939683075140079597489149905903729605715377673537737631761401658284877870703481823592998160840651874787438623733417509729535803339242088783328191665710893557501503837389427988602117315378411372247748642485972444036503413278067108354827546509913640145328371772483444328183935161508519620856065887826767869575908898731153134856448195530901655847276012544677669449316488265823170832336924595837929086669557371443791360121555436139604455844413275737516114367100375230285138726057295231310998932261425465318662836273573472176327560419577758415412416630762447863475225434423479986441022139940404340255525555568237773012251732471593025062199652437713134239684444610983675229125657706324160071575647838765686732117511965458248172065275794003503633459031395067251836084647590964927423047377766622662654481543920826043630433975370137454736942112223175439593046)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [36997412984051461460904276283076628,8378084639252556001114879926612531775042560455262038212096922690932478572383322907065129078206589,51428172663760266541721488190135592396462133937124992371142885,68633269397351007505831621746119918273331529265617138527657715914688189478689243152672254371060363534,14603204351567765231945279621955043079455242952901078144480642691079294996006008342529687968863667414479129,562238001002734475312824844326185913670251433549727574663495089780354680951595955784761288923134692536610,1831284047323658982107483441810478881913447275913088577321187149025478162168120133259333867930455748899,1843313926309965547691539621085716867825126253552580044410251457365453872260996628836939313460484878628,528966777667262268247206356217606438,8377999082248426746761669142850430870669442055272082637084982896115145537832932380562202499854631,8377999082248487492218019752825079639396745493018045992954040750847642848025782875633654719164712,1831284047323658982107483440905301045039171254063445476471830706885610318240120030833277375585663955241,225848276956166071771874544996674186899299380895624006369148370198056098367672355596145730911318314,529029348137634969220248439609635115,8377999082248851742635312077025877038504274902813041711845305409375355261281228191967468767523116,35498359544208228207994370729065984387395886,217571327191972545202603787651602179520383025036235022949940087219477827290089226025654024780493104,68632568481779111423804370562129786266722676478670500174158006399415428746066924854843325383555789105,6277853108369173156385387467712441974140177143079762932080,35498359542990679500108481432285982924845425,14603204351567765231945279629370259919129312123893354426638570665089092373383015935152708038360761884586364,68632568481779111484512773443962950366589801059955123481171598097234514357530206883561206873212432787,1393962082374574712287889921390534571700632,68632568481779111909471593618230729692524069316788898039773886879489282930167386551453150102400643488,11419337378810406434728347902515226227193426340,15758912638965396802930811258876555037453004852872537769948967804243175012681269049172380670390770008699326,315253780981583807800737834595745871294239790970557194300985122404460760671544331495672950985553324954887293688197582,81921771140855517389606845378781420030258542628929116422630727913246551637166598125091626994750407763826080592339,562238001002734475312764009929750414396401734243082563527688344055070658061999293350186432241001195221463,234826097466521146961941120605418085630988873341154313880876741367771254144737206766862683791798745,573443286565999657013461176463452612935252226781590110359468168166147688821095612214558608509330891321823,2592645888589828639859905165850590860888548399731526060200021506500272576975250389739493257631014236630821669705087037951]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1553410397190887294764059553349215769975965639800220080143613904810357836477752584712627115851207659064680667159564870229660621624821215184382036941486977116839334646938028158938753315362845374928521301567110116212920439220592126092356561885003501795221427939727450560370541925076489656720860116564133625914656479110627075664416088824688702397705610280036670829964912094873940928906724087897156565152176343723990808149304496483121485993133250059612234075478071112422000736252407163713546819049638177244683835130846753309125200563272595594602579449068035958809278492948804053084348785057113047343283789767751010300959155977233118337487902335417837426769974944417550994248946085882093698182685477310466635946955052924025457908713348976237376215049072365058965180800075329811038411471044044732399199534585452286497832462486343538090307953360200852686308393005032208752898789288088734321707233026049969405590053437075251472929890923953690676086490396181231862928149560134211377176779382654219771130387461777797788591405008830304034485964144710103235059312989052158371011922577212036832735556381877241066895688311755217448785119381987159049638877390739101730577901325619645901228069609591883424844005333217150656369695122557050530162821274298426892367834339642374476414526355959213456494881343921337620760049137025688809437308095292653388424654953775107140108860166925149501561054477232539812914235862222153078087409636225172837196794556319266210687550582770239763999327020593209874356014337375361925679685010832665719990959829596726103042779271798049850929010982738283738109361965925705797364898102788677665818779660471265644431299287854784309359949814630656133351483980922263958148969736891937915789358315878529458449758501128194326906681020367189415215742502223089395082563522613093310070911400713388979868186718534231805635107374897050821882345141166651596458328794851711855880597104617332482059810918793024999218283963611510678016907512006416021651076523184709453300003813930411019344481044778749522292288781370216430327119681250712315836135562554428532122403513380016716542968475200779153424090456517415497267045447788409351789340267071416173771533643379597537666058746326258191507005790526633089718782163673204625625111165308016752267986888227101635813622347415641143343854382408912133655511818349983460184281690841210539733088564385394667422565077998275050057811804084135538727950705116812273776672388472004329848538242598457622392328681155279526801982289843120711760375824942239614068515283594365389969961362659476172295007543257358890477632381615622525330833954917518468238515534194962786878454213808958485279382534198909506993637723617551148380105545763353910717351101955275454432937150132474252995045556312264082452523139818829386821840592714565123670080666410135292934074999070736958242673168969327264438630109704240622822432415727683531614489014569796300449326150051504927961394621143767015025038591026943495123348728426644076394812750754426854887230694361398894974155434745160577105736)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [309093609840020451589125217558736517888900388490582746551116454767404359230642694854337510427881980491485565058920967,70273807622374545286712491650182340686364305254781539612459409106397050627784557402204744537088307721,8377999082248426605951249747421598646359800966776052865107216725704321163866513742104878085419658,979854148068271818408008191676000893723292005667018581653812030375237866774143787263511478478271324963689682023097,319628721047598090802880710980095345382058605563419104609363191253012612572057701028611075455157613832532618814847575919283809220831589129,37731153544924371531875637406470270105529803406487032396418651586930879739850926924645634544923900574285355397989,4605853704214400821762162708621271221726580043008734355970149082867867538778238458780978544055347246656500582,4605853704214400821762162708621271221174305505910258688794321272395371390889097832055731382061831646523536232,4605853704214634543125923100874236777739928792983161715697957411150602570187711125090039214637222925246247785,38483127561228492163176005199676009679472630733710594806479113750223562306791967257707686334962636128372853420906,8663553843842664090902359455803727095820435319799436523909572203620943852732532457343228845480885725166174681453146996,581403011798393524778560104193653261630801293342453595555896280568563758616465588431321392176157081211660274624909541795541881,1246930854576904924834013130487821347894141,6277787250911402861299656711883070544149413456532956263298,281814915784429162221472339613041865656,68256085521243760785735549627594394565106451172917653355875280981431653106991802357704145305046323687846834470264064029663,20742921026022994444758989190564346438477770337585627957125392504306637410468373365671933226713144067689125845483998545032166,169926009045180370641772364746901925772464686745674854295720229509195067778375614698981959506263405501175008755880863133769774079]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 82211848005843291724166133706058752212604601908322621314827368198236023216837796785658791133117802184022851949272386415803918608596261114135228673370382513738379473090427072452229362810951934299247434391324471837343833552971201079472219359875749014397062225217890138408290457464882035010046356717075726543213125863676025947358469196812441157108214870653784077985064532018838220386256489662443796480078283675919411229726039520900013400478875625358490931023221548356830992010097942663392056755650025953467222602232818214151752689417409710082695335192065070885493699712713323601435026319586612631395014629960124577222034590468674327011204998874715400298253658876871392403120053752823065076417925992941705711014528765389579769902226773089068533124591293074529166530466716857449425826663073440088881003564639933478020002477883327622861932615689036194618722644391899609774332152074552649727357341803578445736158022811974410518682437196917993558876507509500704010099619352511245483797825762153748156923615045276737550996303372476291075760571217342804261906616198609121965658024585752123868517255327445764522370730961165959555452670294287915588619629097637920575496434102210023426977898910478290944937059171182976969218614429003122749611541537248766014987677877705897089334444538825291715179432275201547030491575020104306766526156214918310229398528270800669354680116411635986031822361863964378463730384415327279048451652454814450972775431845508331312000478681174034863564788441235508225255190329791015207978857835561085101643955780647348616108492857317759147393425424407080310869469264848757312505696997229168624985776397560040463247135259476059559790816900410143135641335555702147994330513982327152601767630377657808690085518925689894422748836138826614242645747114616552624052285087667362399908140625993238294489419986086164636720114967514435588631147998937544183808176708848044894366688231104009097250393583319332719363409614033441792291955558326639196787053110907858188640276987576036166534486103707860377842012406004855207927463257911923010492057374290149712011100595211453982068976247263836720098657202466627982948869204121918704785410128628849051696194273900437631355288571283466017719630039811413360600615776556251651618393324713701976634907300966828494712865650366786366542827930647843233022330172159390373771648603315363896182062832306758518042915108001426161393064423866519482139297371661773662267680330088874931406478209197935942798030794849419295184075776887784040544546023300674910174584051758121033328672891039489221013464608080089394457957027137168955840878675763941966762067816229224812976566235510293880539861504158133625926255960875797521041544015003171845843855425080074375829448847283025135476050253558962707169961906104524873676871731165846607668692138908441495091622366683343877389112405351281635563260509296511458485188711524070361319681297488)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1022704966094778638421783416433300616010717885240594335580783936347258028577687640709588432090,1022704966094778638421783402950033461179178122589794655272192301484165931720895120543624312027,1022704966094778645659672646457498692929134351703588275334932445813958682117713533685492462812,1022704966094778638421783402950035068117222381580070197234284642646768453923888903336459613405,1022704966094778638421783402950031854044914569798557548937982949823320285369871861734879376606,1022704966094778638421783456873220616736677577241116966110229946802974662388546362365003805919,4605882821716902373943524989904021569254559147783666269483758304615866899550150288627723609539745136766989552,562238001002734485259714531330332779850472485378575487976835835063232054887177559490094849970377492378910,562238001002734485259714531330332779850472485378158637204310537934012798046453436986695967775468516652487,37731190247626657121133820383847836723774013913762738423550309249762641458024382689224793131673144074709841851860,1439479789006870973619016602745556404748257566356797741336535060460066503706782840438073286365248922796715081469287792605359006233489279861393039869195744,21449920371050049608296684820423397853632725989989561962526506286943474020592535496355825665640271365986072057425651267684725139539664264736388607]
def s19 := Replay.carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 43334579746517518672834848152501715769978591082713798521960659295388523500903564460485402511365293497756163270501725288988731737266297385156365800106465855260318767033063990994292375338487512854060877087533688056927550518207319182315289871800929517665068609533114457657318023632217163409253584434195265710540624841117701573942629179777251582875321819834818913919035756911546094138911612902570016236281911889596970255762856475605325997193059214388640507785144776604323340732085239145650725409900721290041649960156862282956733476980776103604246663732101401203888528616201299270866621454051899297007072281961939948583071353345864191405584651210367770500309706105045245592639835216785742770095303396123038034064132327457222899817015759150259859466772473978699227558537415441423934405042063088913879378982096602015853020943221436542330713650918402961470175813488844460620504747026875196815295043872107469460448517047186455365503299955703852335280449210972354341893441446126843601707420953560979081536468318183974554586395175442575545749086628559286597983511339801002043225716030016553233506573957650744668074022547588888654652262007100721997138806033119358969897177047307174987017362961484967295425709252655521881963245145973336537467673664645065828859130189440041169769458760831323921142010941577829519005447826198586622215804578358843293020654039581539953359897527289706642903404225110121721510357623929156301593189782690213402575159313996940462365724440941950128773427467325273232162514647195456668486958153093831377789343428497287850539889894791209238936902237449165196562773174104384128314968028343414439882267191388693585589839040526705700994150878321912960197856055257754810534387328648986801569681107424920342687230632398776447306373464906056199975448348773333088557608108665005724866050859536118036349086160593813338997669343989105557701070551816212844747754623392570018977931436624370892675791435581644497823561192120887134565557357615453449427382137820671141803325185679200187336868814727841057274509834741254906570517541457777406229651971668336677014340829993794243598820414083321802860666703344723922115274890641412141686756244086255019174627052349960509932920742729755461696056926687921424364447029212911389191466731781060770512397784095804926075748643366970379890093625891844391646293133089186382755130823141966061226859628824105802717672272710753088468708075098073558650425522902546746706176756104780352170589098183113851218911009111975159363562203204592573352227312779730046236793223874895741234045943387793908358899237486958782248741280657872478631568825652310312147771943943993952878171034440634155498641967304615329449601480739678563461611248277319448325933636366416662941179246843321365413979870267696684520143542172052861968871423851815905109862202251911105364)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [124841914806491533010471606805423810308217110571112982048093621804604231820708075211437948]
def s20 := Replay.carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 381 s19 13824 (Replay.Compact.unpack 381 13824 708988712766910224579971636779218206871073875121732782396767026452105650923868620647210703586721143420740880943316820314569555142778117148194151860742603813541632940733151952670895827202925568596445069260040501225973208835883270339111954509813019525813537997166665700867484183376755397051887930780395363793975130405019047373979813990292391589965954826494324194193744748556093740777719993794641933415535018698638668366630841084429346779317442639259679964399929001844560808971944220452242127525108817627106599953436145910357740543708614815860820788197156076763756149452353394090017539441169709616155330890729805503327117671728101368457858148972486507865237760843426710303850250863691254586226365083551041796691592121883073327043271486672223256028201575090545082935432441440253959809465477093899808078473592648287747259681502468618409056824584105867357371467848693957903447109982059856170871800429041728549303922360747205188206270139824723333338488043369702513035137862679894600288736524623347432864858833402471329793725966394816129130729364888242740197870622772982819583811605566430479789539695825567409453774489849790099095289641216868162861291099119461084529957487701849173651263865789481218252007709005528333222031242089192013305377511466085685824257709870652968057592435125935437450402829093494902837465486102577685137377899228866519863906136026534772536613230565338957786498558372220001328372584857105234429842022925226979912658751584266682024179774242659593944351232720314764112404066993909849709005581576453235085085570906029966032786646424578467007709231633280338817324485092965534341757635638608806895120379574002987987551773102294257106011986849881822540054341613433099753695329607174698594857369097193653975499626564218453985958421619540392850286392545277650402346498267552944272085766838096765762504982249771305737920996530692796931954815540618087901545710478638884557468640071697590425808024169394413200486657653904859524984620080229599916186041699356912902694889174156402961671968116882811486811689597459168715226233136921563788327825617138020371089182372247858655919081000)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503031305702533362844684973684949292871784730446945179070775705808667208 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 14204
  rw [show get s20 14204 = 3618503031305702533362844684973684949292871784730446945179070775705808667208 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503031305702533362844684973684949292871784730446945179070775705808667208)
    (b1 : f 1 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b28 : f 28 = true)
    (b29 : f 29 = true)
    (b32 : f 32 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503031305702533362844684973684949292871784730446945179070775705808667208 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503031305702533362844684973684949292871784730446945179070775705808667208 : Nat).testBit z.val → z.val=3 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=45 ∨ z.val=53 ∨ z.val=57 ∨ z.val=59 ∨ z.val=64 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b22,b26,b28,b29,b32,b49,b51,b61,b65,b76,b77,b86,b90,b102,b112,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have b28 : plus l z d 28 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 28 = true ↔ (∃ i,(z i).2.val=27 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 27 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
  have b29 : plus l z d 29 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j7.mpr trivial)
  have b32 : plus l z d 32 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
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
  have b112 : plus l z d 112 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b22 b26 b28 b29 b32 b49 b51 b61 b65 b76 b77 b86 b90 b102 b112 b113 b125
