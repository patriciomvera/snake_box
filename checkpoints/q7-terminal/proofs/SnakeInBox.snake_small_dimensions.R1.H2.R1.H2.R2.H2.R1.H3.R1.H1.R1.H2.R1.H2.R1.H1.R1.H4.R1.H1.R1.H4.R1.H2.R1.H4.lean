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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 46734412128261) (leaf 4440547)) (.fork (leaf 4489617) (leaf 101716973625397)))) (.fork (.fork (.fork (leaf 39729766433) (leaf 83022725570691)) (.fork (leaf 1223161534459014884902751813742) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 85214231748627) (leaf 128108474212521)) (.fork (leaf 119307817394327) (leaf 56007327))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(monoC true 18 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (.fork (leaf 442166977231) (leaf 56628540203047)) (.fork (leaf 4522485) (leaf 57842559)))) (.fork (.fork (.fork (leaf 72022508068867) (leaf 130303738880045)) (.fork (leaf 141304224768221) (leaf 52615184480))) (.fork (.fork (leaf 55597677) (leaf 42548682827)) (.fork (leaf 53418339) (leaf 130306960629837))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 5 (by decide)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 470490374939) (leaf 97318524526761))) (.fork (.fork (leaf 107211444477955) (leaf 1129071441495734758279360872520)) (.fork (leaf 16404059292234702979) (leaf 139104396091565)))) (.fork (.fork (.fork (leaf 86322065858587) (leaf 462973264647)) (.fork (leaf 140200551768223) (leaf 9328181252))) (.fork (.fork (leaf 54516201) (leaf 132505178595529)) (.fork (leaf 72018749857795) (leaf 138005018271867))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(incC true 21 42 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 130303738617901) (.fork (leaf 125908377247941) (leaf 51004375112))) (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687)) (.fork (leaf 434381398715) (leaf 105014166282395)))) (.fork (.fork (.fork (leaf 57236277) (leaf 1064700371882249584611865772078)) (.fork (leaf 4522455) (leaf 87421576536091))) (.fork (.fork (leaf 59930162339885) (leaf 1010224360840220446634527490072)) (.fork (leaf 56318661) (leaf 103915996946589))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (missingC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 689) (.fork (leaf 113811198713999) (leaf 443912020691))) (.fork (.fork (leaf 62127843434513) (leaf 124806583574659)) (.fork (leaf 475457037097) (leaf 4588029)))) (.fork (.fork (.fork (leaf 54225993848) (leaf 55794309)) (.fork (leaf 4407735) (leaf 43219853397))) (.fork (.fork (leaf 440421933773) (leaf 138005018599635)) (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(incC true 8 16 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68725987057693) (.fork (leaf 38118957065) (leaf 99509627953189))) (.fork (.fork (leaf 4538825) (leaf 56728311)) (.fork (leaf 4399639) (leaf 125909316427875)))) (.fork (.fork (.fork (leaf 54860307) (leaf 95119231787051)) (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 58384713) (leaf 4440491)) (.fork (leaf 53332555800661) (leaf 139105066770555))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407763) (.fork (leaf 124807926014083) (leaf 85222285795459))) (.fork (.fork (leaf 601) (leaf 911196409186092210184163819568)) (.fork (leaf 4489629) (leaf 467537224469)))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 460020114175)) (.fork (leaf 673) (leaf 69823350956079))) (.fork (.fork (leaf 54139323) (leaf 44535523155985)) (.fork (leaf 140204444672183) (leaf 89618989211651))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506029) (.fork (leaf 113812943986823) (leaf 1005271996146404660473263865878))) (.fork (.fork (leaf 455724622579) (leaf 25840603766799)) (.fork (leaf 42817151055) (leaf 35737953542185)))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 53598585)) (.fork (leaf 4506097) (leaf 470893077275))) (.fork (.fork (leaf 132503030833321) (leaf 136903762026649)) (.fork (leaf 107213323526147) (leaf 102815008776219))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(monoC true 5 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4227393) (.fork (leaf 4563499) (leaf 54696447))) (.fork (.fork (leaf 132505178579145) (leaf 97318390046765)) (.fork (leaf 4489723) (leaf 51809779796)))) (.fork (.fork (.fork (leaf 4588005) (leaf 55450203)) (.fork (leaf 42334217805837) (leaf 42145980485))) (.fork (.fork (leaf 110511187370119) (leaf 435992208065)) (.fork (leaf 114912723574861) (leaf 57285435))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(incC true 3 7 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 62125695672337) (leaf 4309357))) (.fork (.fork (leaf 16079800114231795843) (leaf 4456857)) (.fork (leaf 56367819) (leaf 124801751244899)))) (.fork (.fork (.fork (leaf 54352341) (leaf 4587983)) (.fork (leaf 62127843418129) (leaf 100616656707719))) (.fork (.fork (leaf 476933612333) (leaf 96214717030447)) (.fork (leaf 118211661586583) (leaf 1124119076801887445821395845190))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15976165094388424707) (.fork (leaf 128108608430249) (leaf 70925010280529))) (.fork (.fork (leaf 43756789853) (leaf 67624059232283)) (.fork (leaf 94018647187587) (leaf 4571523)))) (.fork (.fork (.fork (leaf 4440523) (leaf 112707257344075)) (.fork (leaf 4538779) (leaf 48453926946))) (.fork (.fork (leaf 55530505183301) (leaf 129207851573347)) (.fork (leaf 990414902064831194602836918288) (leaf 137996964618299))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424185) (.fork (leaf 1049843277505555235159850156072) (leaf 58384741))) (.fork (.fork (leaf 4571561) (leaf 139105067229307)) (.fork (leaf 95111044505613) (leaf 1153833264669805403740172337234)))) (.fork (.fork (.fork (leaf 49796268086) (leaf 4506083)) (.fork (leaf 4538769) (leaf 55220799))) (.fork (.fork (leaf 134702591025205) (leaf 40132468775)) (.fork (leaf 138003407790235) (leaf 112706183635021))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 49 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 18 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 57056031) (leaf 747749031476021552104815771662))) (.fork (.fork (leaf 70926889525313) (leaf 85216110829595)) (.fork (leaf 136905372803241) (leaf 18143082831881)))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800)) (.fork (leaf 44964896879) (leaf 442301211343))) (.fork (.fork (leaf 4440533) (leaf 135805190037703)) (.fork (leaf 55614063) (leaf 42682916941))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(incC true 7 14 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel))⟩,⟨(monoC true 16 6 (by decide)),(carry (bothC h 37 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 31339772813353) (.fork (leaf 53565813) (leaf 1138976170883397857448144502860))) (.fork (.fork (leaf 4424177) (leaf 88521357598865)) (.fork (leaf 57465681) (leaf 132503030849709)))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 1267728283084220674326203465856)) (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819)) (.fork (leaf 130307497500845) (leaf 120407060602907))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56548065) (.fork (leaf 7194383321030331514884) (leaf 72022507954179))) (.fork (.fork (leaf 130303739125805) (leaf 1252872095844639916863203786938)) (.fork (leaf 51407077454) (leaf 4473317)))) (.fork (.fork (.fork (leaf 42334217707533) (leaf 623)) (.fork (leaf 92918464454791) (leaf 53205321))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 851768033450251791294590943256)) (.fork (leaf 16516610251866202171) (leaf 1010214688548219814063071363096))))) :=
  ⟨⟨⟨(monoC true 21 8 (by decide)),⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(monoC true 3 2 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 461496689413) (leaf 42686259806)) (.fork (leaf 113811198697607) (leaf 4489679))) (.fork (.fork (leaf 100617059377319) (leaf 58203051)) (.fork (leaf 131403384971431) (leaf 132506789404841)))) (.fork (.fork (.fork (leaf 457201197817) (leaf 4522423)) (.fork (leaf 647) (leaf 55528894341157))) (.fork (.fork (leaf 4587981) (leaf 136905641205941)) (.fork (leaf 57662313) (leaf 575))))) :=
  ⟨⟨⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 140203907735727) (leaf 4440475))) (.fork (.fork (leaf 464852542219) (leaf 48051224604)) (.fork (leaf 127008828317795) (leaf 990414902064898750246514917392)))) (.fork (.fork (.fork (leaf 54909465) (leaf 137997233119323)) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))) (.fork (.fork (leaf 4555179) (leaf 140204578660475)) (.fork (leaf 95115071037453) (leaf 117111747322053))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 50601672770) (.fork (leaf 99516339658901) (leaf 55269957))) (.fork (.fork (leaf 14844279480323) (leaf 1079557465668652625655670014100)) (.fork (leaf 4972718) (leaf 4456839)))) (.fork (.fork (.fork (leaf 53008689) (leaf 53330676293663)) (.fork (leaf 911196409186092210184164016208) (leaf 112707257344069))) (.fork (.fork (leaf 57105189) (leaf 131403384741935)) (.fork (leaf 35737416622125) (leaf 4407767))))) :=
  ⟨⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(monoC true 14 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85218258542619) (.fork (leaf 15940171481205268579) (leaf 56187573))) (.fork (.fork (leaf 138001260109979) (leaf 45636067449)) (.fork (leaf 113809185431687) (leaf 443643552467)))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 124805644050563)) (.fork (leaf 58022805) (leaf 127007083520135))) (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 128106594902153) (leaf 4588017))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 88521223381137) (.fork (leaf 57613155) (leaf 22541129293829))) (.fork (.fork (leaf 132503030833297) (leaf 4432411)) (.fork (leaf 4456905) (leaf 120406926319643)))) (.fork (.fork (.fork (leaf 464449839883) (leaf 4325697)) (.fork (leaf 129207986053219) (leaf 448207512287))) (.fork (.fork (leaf 137997098901619) (leaf 72020360519683)) (.fork (leaf 52212482138) (leaf 631))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 11 22 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 437334549187) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 4407711) (leaf 4227417)) (.fork (leaf 76425118900227) (leaf 105015642808479)))) (.fork (.fork (.fork (leaf 124801482776611) (leaf 132505178595533)) (.fork (leaf 100617059360903) (leaf 58399683))) (.fork (.fork (leaf 11545476112387) (leaf 96218744217647)) (.fork (leaf 53332287348809) (leaf 70927023611969))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16079734143533146123) (.fork (leaf 132506789388457) (leaf 136901614297269))) (.fork (.fork (leaf 67623924883483) (leaf 112711552868493)) (.fork (leaf 53959077) (leaf 473577759523)))) (.fork (.fork (.fork (leaf 99517816021045) (leaf 583)) (.fork (leaf 101716972740661) (leaf 88521223397517))) (.fork (.fork (leaf 56908557) (leaf 48856629288)) (.fork (leaf 133605897822307) (leaf 55073325))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(incC true 28 56 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 23 8 (by decide)),(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 4424105) (leaf 4555177))) (.fork (.fork (leaf 140204713140347) (leaf 4506001)) (.fork (leaf 101716973494325) (leaf 593)))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 4432411)) (.fork (leaf 747768374289135386171611070478) (leaf 136905372803273))) (.fork (.fork (leaf 101716973658265) (leaf 665)) (.fork (leaf 473846227747) (leaf 72022508199939))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [17, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424149)) (.fork (leaf 52883652708) (leaf 455456154355))) (.fork (.fork (leaf 635) (leaf 35737953558581)) (.fork (leaf 437603017411) (leaf 1228113899115955198964373258352)))) (.fork (.fork (.fork (leaf 57449295) (leaf 80823433846787)) (.fork (leaf 1129071441495703231432567619656) (leaf 16516663028425121947))) (.fork (.fork (leaf 132507057627309) (leaf 86322065793051)) (.fork (leaf 56531679) (leaf 4309265))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 80814775779332) (.fork (leaf 792339658304644129070137081888) (leaf 54532587))) (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 72019286728707)) (.fork (leaf 103915460059181) (leaf 138004481663099)))) (.fork (.fork (.fork (leaf 134705007239381) (leaf 940910596906454227163330347068)) (.fork (leaf 55401045) (leaf 24740152582149))) (.fork (.fork (leaf 4522421) (leaf 615)) (.fork (leaf 139103053652125) (leaf 434515632827))))) :=
  ⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 10 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(incC true 2 4 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 35736342732817) (.fork (leaf 114912724033613) (leaf 122606352326811))) (.fork (.fork (leaf 35737416605737) (leaf 102814739554331)) (.fork (leaf 68726792233005) (leaf 139100905971885)))) (.fork (.fork (.fork (leaf 124801482793059) (leaf 5014110)) (.fork (leaf 96217938911367) (leaf 4407759))) (.fork (.fork (leaf 99517413531813) (leaf 58186665)) (.fork (leaf 54494462076) (leaf 4407703))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 457066963705) (.fork (leaf 645) (leaf 53778831))) (.fork (.fork (leaf 4506061) (leaf 138005018599603)) (.fork (leaf 57645927) (leaf 40134925950981)))) (.fork (.fork (.fork (leaf 569) (leaf 99509627953173)) (.fork (leaf 4497955) (leaf 4587977))) (.fork (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410)) (.fork (leaf 464718308107) (leaf 46732801122309))))) :=
  ⟨⟨⟨(incC true 17 35 6 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 129208120270947) (.fork (leaf 54876693) (leaf 137997233119347))) (.fork (.fork (leaf 48934106603603) (leaf 1247920940039705215139034103928)) (.fork (leaf 4489643) (leaf 140204578857083)))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 57731273482279)) (.fork (leaf 98416693764227) (leaf 55253571))) (.fork (.fork (leaf 40669405231) (leaf 965653078595662189055595044870)) (.fork (leaf 52822711) (leaf 35736342749201))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 121509793849421) (.fork (leaf 911196408632676376074215096368) (leaf 4522397))) (.fork (.fork (leaf 57088803) (leaf 70926620958785)) (.fork (leaf 85216110796811) (leaf 67627146567723)))) (.fork (.fork (.fork (leaf 16408510665058967587) (leaf 56171187)) (.fork (leaf 138001394393243) (leaf 69823350956063))) (.fork (.fork (leaf 87420906365063) (leaf 443509318355)) (.fork (leaf 1143928535060736335292688089166) (leaf 53331750412361))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel)),(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58006419) (.fork (leaf 4555181) (leaf 4440573))) (.fork (.fork (leaf 4587989) (leaf 1084509830362490931464203714614)) (.fork (leaf 639) (leaf 4530727)))) (.fork (.fork (.fork (leaf 53332555767885) (leaf 955748349207967563039883952259)) (.fork (leaf 16480616639220310139) (leaf 120407194820635))) (.fork (.fork (leaf 45631544647683) (leaf 4407743)) (.fork (leaf 46843117578) (leaf 4260161))))) :=
  ⟨⟨⟨(monoC true 29 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 448073278175) (.fork (leaf 114912724066449) (leaf 4407719))) (.fork (.fork (leaf 58384685) (leaf 51944013910)) (.fork (leaf 87421443301511) (leaf 629)))) (.fork (.fork (.fork (leaf 110512261111943) (leaf 436126442177)) (.fork (leaf 53330676293649) (leaf 138004616012003))) (.fork (.fork (leaf 4473241) (leaf 124802288115811)) (.fork (leaf 985462536780692576485103419406) (leaf 445254361817))))) :=
  ⟨⟨⟨(incC true 11 22 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 21 true (by decide)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel)),(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel)),(incC true 9 19 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 114912858317001) (leaf 62128917192777)) (.fork (leaf 58383297) (leaf 105015105904687))) (.fork (.fork (leaf 140204578889919) (leaf 85214231765019)) (.fork (leaf 15971660945005240323) (leaf 136905372803301)))) (.fork (.fork (.fork (leaf 55958169) (leaf 101717107974313)) (.fork (leaf 653) (leaf 67624193450011))) (.fork (.fork (leaf 53942691) (leaf 134705544077493)) (.fork (leaf 4596271) (leaf 52231030431771))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4571547) (.fork (leaf 56892171) (leaf 129207851311203))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 55056939)) (.fork (leaf 137996964552795) (leaf 4456953)))) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1054795642494563965795006758954)) (.fork (leaf 139105067163771) (leaf 95115071070253))) (.fork (.fork (leaf 4596271) (leaf 61029942616163)) (.fork (leaf 4571537) (leaf 103915996749877))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 599) (.fork (leaf 91819355463811) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 112707257376845) (leaf 53332287332425)) (.fork (leaf 4210991) (leaf 70926889394241)))) (.fork (.fork (.fork (leaf 85218258313243) (leaf 67627280851043)) (.fork (leaf 132506789159081) (leaf 56138415))) (.fork (.fork (leaf 136901614280857) (leaf 871577492225609516479488393296)) (.fork (leaf 671) (leaf 53331750412365))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204444672231) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174)) (.fork (leaf 5218380) (leaf 53582199)))) (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 4456945)) (.fork (leaf 470758843163) (leaf 106114751766697))) (.fork (.fork (leaf 67626341195803) (leaf 89620063739907)) (.fork (leaf 1129071441495734758279361364040) (leaf 16476099295160590435))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel)),⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139104127393965) (.fork (leaf 87421577486363) (leaf 125909315919971))) (.fork (.fork (leaf 46440415236) (leaf 54680061)) (.fork (leaf 58384669) (leaf 4407803)))) (.fork (.fork (.fork (leaf 4309293) (leaf 56630151028807)) (.fork (leaf 55433817) (leaf 41877512257))) (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 435857973953)) (.fork (leaf 121510062301261) (leaf 57269049))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 1 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(endC h 13 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 35737416605713) (leaf 16512106102483017787))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 56351433)) (.fork (leaf 5218911) (leaf 113811198828687)))) (.fork (.fork (.fork (leaf 54335955) (leaf 62128917192781)) (.fork (leaf 96218610196615) (leaf 476799378221))) (.fork (.fork (leaf 141304358985919) (leaf 15976151900248694787)) (.fork (leaf 4522391) (leaf 55827081))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43488321625) (.fork (leaf 85221614641283) (leaf 440690401997))) (.fork (.fork (leaf 136905641074869) (leaf 472369652513)) (.fork (leaf 40134926016521) (leaf 38655893521)))) (.fork (.fork (.fork (leaf 4538755) (leaf 62129856946257)) (.fork (leaf 132507191861423) (leaf 48185458718))) (.fork (.fork (leaf 54431396159491) (leaf 137997233119291)) (.fork (leaf 1247920940039705221737177612408) (leaf 4571563))))) :=
  ⟨⟨⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))) (.fork (.fork (leaf 61029808365607) (leaf 117110136316053)) (.fork (leaf 14844413698051) (leaf 69825498701855)))) (.fork (.fork (.fork (leaf 4473223) (leaf 53002939)) (.fork (leaf 121510062301381) (leaf 88521357615255))) (.fork (.fork (leaf 467805692693) (leaf 26941189365777)) (.fork (leaf 62129722466349) (leaf 15935667331822084195))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 138001260044443)) (.fork (leaf 4342113) (leaf 681))) (.fork (.fork (leaf 96217938927759) (leaf 54172095)) (.fork (leaf 124805778268291) (leaf 475322802985)))) (.fork (.fork (.fork (leaf 4522493) (leaf 4235779)) (.fork (leaf 55777923) (leaf 43085619283))) (.fork (.fork (leaf 53746059) (leaf 138005152948451)) (.fork (leaf 106113677893785) (leaf 40133315338245))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel)),(monoC true 8 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68725987057741) (.fork (leaf 136903761928345) (leaf 4440451))) (.fork (.fork (leaf 4473289) (leaf 56711925)) (.fork (leaf 47245819920) (leaf 4358465)))) (.fork (.fork (.fork (leaf 133606032564323) (leaf 54729219)) (.fork (leaf 132505178579089) (leaf 137997098901611))) (.fork (.fork (leaf 72022508003331) (leaf 1158778375661147563935220793428)) (.fork (leaf 100615582834823) (leaf 42414448713))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(monoC true 11 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 110512261177481) (.fork (leaf 53401953) (leaf 130305886822477))) (.fork (.fork (leaf 66528306044981) (leaf 80823165411331)) (.fork (leaf 138004481728683) (leaf 4571545)))) (.fork (.fork (.fork (leaf 56498907) (leaf 140200551833775)) (.fork (leaf 124802288148579) (leaf 133))) (.fork (.fork (leaf 131405532487823) (leaf 114912858316945)) (.fork (leaf 62128917192721) (leaf 127005875364007))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel)),⟨(monoC true 4 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 478410187567) (.fork (leaf 37933755179011) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 85216110813211) (leaf 4407751)) (.fork (leaf 16084264681195659291) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 55990941) (leaf 106115288703145)) (.fork (leaf 871577492225609515379708264480) (leaf 35738221977645))) (.fork (.fork (leaf 112711552966797) (leaf 442032743119)) (.fork (leaf 57826173) (leaf 134702322573365))))) :=
  ⟨⟨⟨(incC true 31 62 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134702322065461) (.fork (leaf 91818415939715) (leaf 121506840682651))) (.fork (.fork (leaf 466194883345) (leaf 1193447346517305449837751713954)) (.fork (leaf 4424081) (leaf 451160662759)))) (.fork (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 4456873) (leaf 58384765))) (.fork (.fork (leaf 70925010083873) (leaf 1228113899115955198964373520496)) (.fork (leaf 470624609051) (leaf 97318524526737))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 23 47 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 89619526868995) (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463))) (.fork (.fork (leaf 16512158879041937563) (leaf 102814874558491)) (.fork (leaf 463107498759) (leaf 4342033)))) (.fork (.fork (.fork (leaf 1104319288916514748262167855166) (leaf 734096635537178628)) (.fork (leaf 54548973) (leaf 58384657))) (.fork (.fork (leaf 72020360470531) (leaf 95119232573485)) (.fork (leaf 138004481400955) (leaf 4243757))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 21 42 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 7 (by decide)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 4555189))) (.fork (.fork (leaf 41743278143) (leaf 84122371432583)) (.fork (leaf 53188935) (leaf 130306960662733)))) (.fork (.fork (.fork (leaf 4334095) (leaf 87421577519247)) (.fork (leaf 57252663) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 141304224751857) (leaf 901291679798411096616602468428)) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 15 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 5014111) (.fork (leaf 54319569) (leaf 62127843418185))) (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 141304358985967) (leaf 54628696190)))) (.fork (.fork (.fork (leaf 132506789404873) (leaf 55810695)) (.fork (leaf 43354087511) (leaf 440556167885))) (.fork (.fork (leaf 29140078338053) (leaf 4538829)) (.fork (leaf 139104933028021) (leaf 472235418401))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4440499) (leaf 38521659407)) (.fork (leaf 99513654517813) (leaf 4505987))) (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 140203907735759)) (.fork (leaf 4407707) (leaf 54893079)))) (.fork (.fork (.fork (leaf 137997233119339) (leaf 4211027)) (.fork (leaf 58384719) (leaf 4506027))) (.fork (.fork (leaf 140204578791547) (leaf 124808731320451)) (.fork (leaf 128108474425541) (leaf 116008879808643))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 38 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134702322327605) (.fork (leaf 4972590) (leaf 4407687))) (.fork (.fork (leaf 432904823479) (leaf 4538781)) (.fork (leaf 467671458581) (leaf 131404458745903)))) (.fork (.fork (.fork (leaf 141304358969585) (leaf 70926084087873)) (.fork (leaf 119311039013063) (leaf 16404006515675783203))) (.fork (.fork (leaf 460154348287) (leaf 138001528610971)) (.fork (leaf 96216999387271) (leaf 54155709))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 1 2 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 136905775440055) (leaf 475188568873))) (.fork (.fork (leaf 4571565) (leaf 4465183)) (.fork (leaf 118210990497927) (leaf 66527500738633)))) (.fork (.fork (.fork (leaf 53689057392) (leaf 455858856691)) (.fork (leaf 43433863553039) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 42951385169) (leaf 66524816023605)) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4489729) (.fork (leaf 16476112489837125755) (leaf 56695539))) (.fork (.fork (leaf 54712833) (leaf 137997233135739)) (.fork (leaf 58384687) (leaf 72019286777859)))) (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 100615985504407)) (.fork (leaf 42280214599) (leaf 4440541))) (.fork (.fork (leaf 92919001391241) (leaf 53385567)) (.fork (leaf 53332555735117) (leaf 1025081454921766890906921844766))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,⟨(endC h 22 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4391277) (.fork (leaf 138004750229731) (leaf 4522393))) (.fork (.fork (leaf 124801482776643) (leaf 54368727)) (.fork (leaf 53331750363153) (leaf 127004935774343)))) (.fork (.fork (.fork (leaf 478275953455) (leaf 140204578824415)) (.fork (leaf 70927023743041) (leaf 85214097530899))) (.fork (.fork (leaf 16084238292916330507) (leaf 55974555)) (.fork (leaf 101717107974297) (leaf 95118293082253))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),(monoC true 9 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 441898509007) (.fork (leaf 1238016210762704572061983604852) (leaf 57809787))) (.fork (.fork (leaf 39058595863) (leaf 78624276406403)) (.fork (leaf 140203773255855) (leaf 466060649233)))) (.fork (.fork (.fork (leaf 881482221023039860632889884708) (leaf 133605898084451)) (.fork (leaf 990405230067978467210733617168) (leaf 451026428647))) (.fork (.fork (leaf 137996964552763) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))))) :=
  ⟨⟨⟨(incC true 7 14 3 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩,⟨⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407723) (.fork (leaf 139105067032699) (leaf 124807791796355))) (.fork (.fork (leaf 4588003) (leaf 85222151577731)) (.fork (leaf 55237185) (leaf 134702859460661)))) (.fork (.fork (.fork (leaf 53332690001999) (leaf 40266702889)) (.fork (leaf 109411541508227) (leaf 52642485))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 4489711)) (.fork (leaf 4440477) (leaf 57072417))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66526963769429) (.fork (leaf 1163730740281207899548793618518) (leaf 85216110796819))) (.fork (.fork (leaf 136904835670185) (leaf 56154801)) (.fork (leaf 45099130993) (leaf 35738356146207)))) (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 62127843434573)) (.fork (leaf 57990033) (leaf 76424849481731))) (.fork (.fork (leaf 4489645) (leaf 1257824460501553204927940493436)) (.fork (leaf 4522453) (leaf 53286355050))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 55630449) (leaf 1138976170440675999679115264076)) (.fork (leaf 4489713) (leaf 97318390276241))) (.fork (.fork (leaf 119311307448473) (leaf 107212249784323)) (.fork (leaf 61029808201775) (leaf 87421577420827)))) (.fork (.fork (.fork (leaf 127008827564131) (leaf 46574649350)) (.fork (leaf 4440571) (leaf 114912724066501))) (.fork (.fork (leaf 4555237) (leaf 42334217674757)) (.fork (leaf 625) (leaf 92919001325703))))) :=
  ⟨⟨⟨⟨(monoC true 16 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53221707) (.fork (leaf 130306155323469) (leaf 62126769446957))) (.fork (.fork (leaf 16084304263614980227) (leaf 53332287299657)) (.fork (leaf 4424089) (leaf 461630923525)))) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 445120127705)) (.fork (leaf 4538831) (leaf 53331750395921))) (.fork (.fork (leaf 127005338443943) (leaf 58219437)) (.fork (leaf 53332287348821) (leaf 140204578889967))))) :=
  ⟨⟨⟨(monoC true 3 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 96211495673871) (.fork (leaf 15971647750865510403) (leaf 136904835915945))) (.fork (.fork (leaf 649) (leaf 85221748859011)) (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493)))) (.fork (.fork (.fork (leaf 577) (leaf 4563499)) (.fork (leaf 4407755) (leaf 4522395))) (.fork (.fork (leaf 56875785) (leaf 133606435217507)) (.fork (leaf 990414902064898750246649167888) (leaf 55040553))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137996964618331) (.fork (leaf 1247920940039705221737177874552) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 58384737) (leaf 138005018534011)) (.fork (leaf 97318389293101) (leaf 117110136348821)))) (.fork (.fork (.fork (leaf 4440501) (leaf 121510330736797)) (.fork (leaf 4505991) (leaf 53025075))) (.fork (.fork (leaf 112707257475149) (leaf 88521357615247)) (.fork (leaf 1064700371882249584611597336622) (leaf 62125695688749))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 86322064891931) (.fork (leaf 128107668906183) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 4366867) (leaf 46173003905)) (.fork (leaf 443777786579) (leaf 53331750412305)))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 4268551) (leaf 4555261))) (.fork (.fork (leaf 119311441272983) (leaf 643)) (.fork (leaf 140202699514015) (leaf 53762445))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440525) (.fork (leaf 138005287166179) (leaf 57629541))) (.fork (.fork (leaf 53332555702301) (leaf 99509896421429)) (.fork (leaf 4465183) (leaf 4506057)))) (.fork (.fork (.fork (leaf 140203907735783) (leaf 120406926254107)) (.fork (leaf 464584073995) (leaf 47380054034))) (.fork (.fork (leaf 4374849) (leaf 125909316690019)) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4571559) (.fork (leaf 58384705) (leaf 72020360585219))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913)) (.fork (leaf 633) (leaf 110512261243017)))) (.fork (.fork (.fork (leaf 437468783299) (leaf 112713163448397)) (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 57432909) (leaf 99517815234611)) (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel)),⟨(endC h 31 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 132507057823917))) (.fork (.fork (leaf 87421711769627) (leaf 56515293)) (.fork (leaf 4260113) (leaf 1105924)))) (.fork (.fork (.fork (leaf 4407695) (leaf 54499815)) (.fork (leaf 127005338427527) (leaf 7129))) (.fork (.fork (leaf 85218258296859) (leaf 16079760531812474907)) (.fork (leaf 136904835899561) (leaf 106115288703129))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 33538661785629) (leaf 53975463)) (.fork (leaf 4473333) (leaf 473711993635))) (.fork (.fork (leaf 103916265447477) (leaf 138003542139035)) (.fork (leaf 109410601984131) (leaf 56924943)))) (.fork (.fork (.fork (leaf 49259331630) (leaf 4407779)) (.fork (leaf 4456849) (leaf 55089711))) (.fork (.fork (leaf 95115071037483) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4473257))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 46734412128261) (leaf 4440547)) (.fork (leaf 4489617) (leaf 101716973625397)))) (.fork (.fork (.fork (leaf 39729766433) (leaf 83022725570691)) (.fork (leaf 1223161534459014884902751813742) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 85214231748627) (leaf 128108474212521)) (.fork (leaf 119307817394327) (leaf 56007327))))) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (.fork (leaf 442166977231) (leaf 56628540203047)) (.fork (leaf 4522485) (leaf 57842559)))) (.fork (.fork (.fork (leaf 72022508068867) (leaf 130303738880045)) (.fork (leaf 141304224768221) (leaf 52615184480))) (.fork (.fork (leaf 55597677) (leaf 42548682827)) (.fork (leaf 53418339) (leaf 130306960629837)))))) (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 470490374939) (leaf 97318524526761))) (.fork (.fork (leaf 107211444477955) (leaf 1129071441495734758279360872520)) (.fork (leaf 16404059292234702979) (leaf 139104396091565)))) (.fork (.fork (.fork (leaf 86322065858587) (leaf 462973264647)) (.fork (leaf 140200551768223) (leaf 9328181252))) (.fork (.fork (leaf 54516201) (leaf 132505178595529)) (.fork (leaf 72018749857795) (leaf 138005018271867))))) (.fork (.fork (.fork (leaf 130303738617901) (.fork (leaf 125908377247941) (leaf 51004375112))) (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687)) (.fork (leaf 434381398715) (leaf 105014166282395)))) (.fork (.fork (.fork (leaf 57236277) (leaf 1064700371882249584611865772078)) (.fork (leaf 4522455) (leaf 87421576536091))) (.fork (.fork (leaf 59930162339885) (leaf 1010224360840220446634527490072)) (.fork (leaf 56318661) (leaf 103915996946589))))))) (.fork (.fork (.fork (.fork (.fork (leaf 689) (.fork (leaf 113811198713999) (leaf 443912020691))) (.fork (.fork (leaf 62127843434513) (leaf 124806583574659)) (.fork (leaf 475457037097) (leaf 4588029)))) (.fork (.fork (.fork (leaf 54225993848) (leaf 55794309)) (.fork (leaf 4407735) (leaf 43219853397))) (.fork (.fork (leaf 440421933773) (leaf 138005018599635)) (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506))))) (.fork (.fork (.fork (leaf 68725987057693) (.fork (leaf 38118957065) (leaf 99509627953189))) (.fork (.fork (leaf 4538825) (leaf 56728311)) (.fork (leaf 4399639) (leaf 125909316427875)))) (.fork (.fork (.fork (leaf 54860307) (leaf 95119231787051)) (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 58384713) (leaf 4440491)) (.fork (leaf 53332555800661) (leaf 139105066770555)))))) (.fork (.fork (.fork (.fork (leaf 4407763) (.fork (leaf 124807926014083) (leaf 85222285795459))) (.fork (.fork (leaf 601) (leaf 911196409186092210184163819568)) (.fork (leaf 4489629) (leaf 467537224469)))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 460020114175)) (.fork (leaf 673) (leaf 69823350956079))) (.fork (.fork (leaf 54139323) (leaf 44535523155985)) (.fork (leaf 140204444672183) (leaf 89618989211651))))) (.fork (.fork (.fork (leaf 4506029) (.fork (leaf 113812943986823) (leaf 1005271996146404660473263865878))) (.fork (.fork (leaf 455724622579) (leaf 25840603766799)) (.fork (leaf 42817151055) (leaf 35737953542185)))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 53598585)) (.fork (leaf 4506097) (leaf 470893077275))) (.fork (.fork (leaf 132503030833321) (leaf 136903762026649)) (.fork (leaf 107213323526147) (leaf 102815008776219)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227393) (.fork (leaf 4563499) (leaf 54696447))) (.fork (.fork (leaf 132505178579145) (leaf 97318390046765)) (.fork (leaf 4489723) (leaf 51809779796)))) (.fork (.fork (.fork (leaf 4588005) (leaf 55450203)) (.fork (leaf 42334217805837) (leaf 42145980485))) (.fork (.fork (leaf 110511187370119) (leaf 435992208065)) (.fork (leaf 114912723574861) (leaf 57285435))))) (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 62125695672337) (leaf 4309357))) (.fork (.fork (leaf 16079800114231795843) (leaf 4456857)) (.fork (leaf 56367819) (leaf 124801751244899)))) (.fork (.fork (.fork (leaf 54352341) (leaf 4587983)) (.fork (leaf 62127843418129) (leaf 100616656707719))) (.fork (.fork (leaf 476933612333) (leaf 96214717030447)) (.fork (leaf 118211661586583) (leaf 1124119076801887445821395845190)))))) (.fork (.fork (.fork (.fork (leaf 15976165094388424707) (.fork (leaf 128108608430249) (leaf 70925010280529))) (.fork (.fork (leaf 43756789853) (leaf 67624059232283)) (.fork (leaf 94018647187587) (leaf 4571523)))) (.fork (.fork (.fork (leaf 4440523) (leaf 112707257344075)) (.fork (leaf 4538779) (leaf 48453926946))) (.fork (.fork (leaf 55530505183301) (leaf 129207851573347)) (.fork (leaf 990414902064831194602836918288) (leaf 137996964618299))))) (.fork (.fork (.fork (leaf 4424185) (.fork (leaf 1049843277505555235159850156072) (leaf 58384741))) (.fork (.fork (leaf 4571561) (leaf 139105067229307)) (.fork (leaf 95111044505613) (leaf 1153833264669805403740172337234)))) (.fork (.fork (.fork (leaf 49796268086) (leaf 4506083)) (.fork (leaf 4538769) (leaf 55220799))) (.fork (.fork (leaf 134702591025205) (leaf 40132468775)) (.fork (leaf 138003407790235) (leaf 112706183635021))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 57056031) (leaf 747749031476021552104815771662))) (.fork (.fork (leaf 70926889525313) (leaf 85216110829595)) (.fork (leaf 136905372803241) (leaf 18143082831881)))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800)) (.fork (leaf 44964896879) (leaf 442301211343))) (.fork (.fork (leaf 4440533) (leaf 135805190037703)) (.fork (leaf 55614063) (leaf 42682916941))))) (.fork (.fork (.fork (leaf 31339772813353) (.fork (leaf 53565813) (leaf 1138976170883397857448144502860))) (.fork (.fork (leaf 4424177) (leaf 88521357598865)) (.fork (leaf 57465681) (leaf 132503030849709)))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 1267728283084220674326203465856)) (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819)) (.fork (leaf 130307497500845) (leaf 120407060602907)))))) (.fork (.fork (.fork (.fork (leaf 56548065) (.fork (leaf 7194383321030331514884) (leaf 72022507954179))) (.fork (.fork (leaf 130303739125805) (leaf 1252872095844639916863203786938)) (.fork (leaf 51407077454) (leaf 4473317)))) (.fork (.fork (.fork (leaf 42334217707533) (leaf 623)) (.fork (leaf 92918464454791) (leaf 53205321))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 851768033450251791294590943256)) (.fork (leaf 16516610251866202171) (leaf 1010214688548219814063071363096))))) (.fork (.fork (.fork (.fork (leaf 461496689413) (leaf 42686259806)) (.fork (leaf 113811198697607) (leaf 4489679))) (.fork (.fork (leaf 100617059377319) (leaf 58203051)) (.fork (leaf 131403384971431) (leaf 132506789404841)))) (.fork (.fork (.fork (leaf 457201197817) (leaf 4522423)) (.fork (leaf 647) (leaf 55528894341157))) (.fork (.fork (leaf 4587981) (leaf 136905641205941)) (.fork (leaf 57662313) (leaf 575))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 140203907735727) (leaf 4440475))) (.fork (.fork (leaf 464852542219) (leaf 48051224604)) (.fork (leaf 127008828317795) (leaf 990414902064898750246514917392)))) (.fork (.fork (.fork (leaf 54909465) (leaf 137997233119323)) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))) (.fork (.fork (leaf 4555179) (leaf 140204578660475)) (.fork (leaf 95115071037453) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 50601672770) (.fork (leaf 99516339658901) (leaf 55269957))) (.fork (.fork (leaf 14844279480323) (leaf 1079557465668652625655670014100)) (.fork (leaf 4972718) (leaf 4456839)))) (.fork (.fork (.fork (leaf 53008689) (leaf 53330676293663)) (.fork (leaf 911196409186092210184164016208) (leaf 112707257344069))) (.fork (.fork (leaf 57105189) (leaf 131403384741935)) (.fork (leaf 35737416622125) (leaf 4407767)))))) (.fork (.fork (.fork (.fork (leaf 85218258542619) (.fork (leaf 15940171481205268579) (leaf 56187573))) (.fork (.fork (leaf 138001260109979) (leaf 45636067449)) (.fork (leaf 113809185431687) (leaf 443643552467)))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 124805644050563)) (.fork (leaf 58022805) (leaf 127007083520135))) (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 128106594902153) (leaf 4588017))))) (.fork (.fork (.fork (leaf 88521223381137) (.fork (leaf 57613155) (leaf 22541129293829))) (.fork (.fork (leaf 132503030833297) (leaf 4432411)) (.fork (leaf 4456905) (leaf 120406926319643)))) (.fork (.fork (.fork (leaf 464449839883) (leaf 4325697)) (.fork (leaf 129207986053219) (leaf 448207512287))) (.fork (.fork (leaf 137997098901619) (leaf 72020360519683)) (.fork (leaf 52212482138) (leaf 631))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 437334549187) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 4407711) (leaf 4227417)) (.fork (leaf 76425118900227) (leaf 105015642808479)))) (.fork (.fork (.fork (leaf 124801482776611) (leaf 132505178595533)) (.fork (leaf 100617059360903) (leaf 58399683))) (.fork (.fork (leaf 11545476112387) (leaf 96218744217647)) (.fork (leaf 53332287348809) (leaf 70927023611969))))) (.fork (.fork (.fork (leaf 16079734143533146123) (.fork (leaf 132506789388457) (leaf 136901614297269))) (.fork (.fork (leaf 67623924883483) (leaf 112711552868493)) (.fork (leaf 53959077) (leaf 473577759523)))) (.fork (.fork (.fork (leaf 99517816021045) (leaf 583)) (.fork (leaf 101716972740661) (leaf 88521223397517))) (.fork (.fork (leaf 56908557) (leaf 48856629288)) (.fork (leaf 133605897822307) (leaf 55073325)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 4424105) (leaf 4555177))) (.fork (.fork (leaf 140204713140347) (leaf 4506001)) (.fork (leaf 101716973494325) (leaf 593)))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 4432411)) (.fork (leaf 747768374289135386171611070478) (leaf 136905372803273))) (.fork (.fork (leaf 101716973658265) (leaf 665)) (.fork (leaf 473846227747) (leaf 72022508199939))))) (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424149)) (.fork (leaf 52883652708) (leaf 455456154355))) (.fork (.fork (leaf 635) (leaf 35737953558581)) (.fork (leaf 437603017411) (leaf 1228113899115955198964373258352)))) (.fork (.fork (.fork (leaf 57449295) (leaf 80823433846787)) (.fork (leaf 1129071441495703231432567619656) (leaf 16516663028425121947))) (.fork (.fork (leaf 132507057627309) (leaf 86322065793051)) (.fork (leaf 56531679) (leaf 4309265)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 80814775779332) (.fork (leaf 792339658304644129070137081888) (leaf 54532587))) (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 72019286728707)) (.fork (leaf 103915460059181) (leaf 138004481663099)))) (.fork (.fork (.fork (leaf 134705007239381) (leaf 940910596906454227163330347068)) (.fork (leaf 55401045) (leaf 24740152582149))) (.fork (.fork (leaf 4522421) (leaf 615)) (.fork (leaf 139103053652125) (leaf 434515632827))))) (.fork (.fork (.fork (leaf 35736342732817) (.fork (leaf 114912724033613) (leaf 122606352326811))) (.fork (.fork (leaf 35737416605737) (leaf 102814739554331)) (.fork (leaf 68726792233005) (leaf 139100905971885)))) (.fork (.fork (.fork (leaf 124801482793059) (leaf 5014110)) (.fork (leaf 96217938911367) (leaf 4407759))) (.fork (.fork (leaf 99517413531813) (leaf 58186665)) (.fork (leaf 54494462076) (leaf 4407703)))))) (.fork (.fork (.fork (.fork (leaf 457066963705) (.fork (leaf 645) (leaf 53778831))) (.fork (.fork (leaf 4506061) (leaf 138005018599603)) (.fork (leaf 57645927) (leaf 40134925950981)))) (.fork (.fork (.fork (leaf 569) (leaf 99509627953173)) (.fork (leaf 4497955) (leaf 4587977))) (.fork (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410)) (.fork (leaf 464718308107) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 129208120270947) (.fork (leaf 54876693) (leaf 137997233119347))) (.fork (.fork (leaf 48934106603603) (leaf 1247920940039705215139034103928)) (.fork (leaf 4489643) (leaf 140204578857083)))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 57731273482279)) (.fork (leaf 98416693764227) (leaf 55253571))) (.fork (.fork (leaf 40669405231) (leaf 965653078595662189055595044870)) (.fork (leaf 52822711) (leaf 35736342749201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121509793849421) (.fork (leaf 911196408632676376074215096368) (leaf 4522397))) (.fork (.fork (leaf 57088803) (leaf 70926620958785)) (.fork (leaf 85216110796811) (leaf 67627146567723)))) (.fork (.fork (.fork (leaf 16408510665058967587) (leaf 56171187)) (.fork (leaf 138001394393243) (leaf 69823350956063))) (.fork (.fork (leaf 87420906365063) (leaf 443509318355)) (.fork (leaf 1143928535060736335292688089166) (leaf 53331750412361))))) (.fork (.fork (.fork (leaf 58006419) (.fork (leaf 4555181) (leaf 4440573))) (.fork (.fork (leaf 4587989) (leaf 1084509830362490931464203714614)) (.fork (leaf 639) (leaf 4530727)))) (.fork (.fork (.fork (leaf 53332555767885) (leaf 955748349207967563039883952259)) (.fork (leaf 16480616639220310139) (leaf 120407194820635))) (.fork (.fork (leaf 45631544647683) (leaf 4407743)) (.fork (leaf 46843117578) (leaf 4260161)))))) (.fork (.fork (.fork (.fork (leaf 448073278175) (.fork (leaf 114912724066449) (leaf 4407719))) (.fork (.fork (leaf 58384685) (leaf 51944013910)) (.fork (leaf 87421443301511) (leaf 629)))) (.fork (.fork (.fork (leaf 110512261111943) (leaf 436126442177)) (.fork (leaf 53330676293649) (leaf 138004616012003))) (.fork (.fork (leaf 4473241) (leaf 124802288115811)) (.fork (leaf 985462536780692576485103419406) (leaf 445254361817))))) (.fork (.fork (.fork (.fork (leaf 114912858317001) (leaf 62128917192777)) (.fork (leaf 58383297) (leaf 105015105904687))) (.fork (.fork (leaf 140204578889919) (leaf 85214231765019)) (.fork (leaf 15971660945005240323) (leaf 136905372803301)))) (.fork (.fork (.fork (leaf 55958169) (leaf 101717107974313)) (.fork (leaf 653) (leaf 67624193450011))) (.fork (.fork (leaf 53942691) (leaf 134705544077493)) (.fork (leaf 4596271) (leaf 52231030431771)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571547) (.fork (leaf 56892171) (leaf 129207851311203))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 55056939)) (.fork (leaf 137996964552795) (leaf 4456953)))) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1054795642494563965795006758954)) (.fork (leaf 139105067163771) (leaf 95115071070253))) (.fork (.fork (leaf 4596271) (leaf 61029942616163)) (.fork (leaf 4571537) (leaf 103915996749877))))) (.fork (.fork (.fork (leaf 599) (.fork (leaf 91819355463811) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 112707257376845) (leaf 53332287332425)) (.fork (leaf 4210991) (leaf 70926889394241)))) (.fork (.fork (.fork (leaf 85218258313243) (leaf 67627280851043)) (.fork (leaf 132506789159081) (leaf 56138415))) (.fork (.fork (leaf 136901614280857) (leaf 871577492225609516479488393296)) (.fork (leaf 671) (leaf 53331750412365)))))) (.fork (.fork (.fork (.fork (leaf 140204444672231) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174)) (.fork (leaf 5218380) (leaf 53582199)))) (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 4456945)) (.fork (leaf 470758843163) (leaf 106114751766697))) (.fork (.fork (leaf 67626341195803) (leaf 89620063739907)) (.fork (leaf 1129071441495734758279361364040) (leaf 16476099295160590435))))) (.fork (.fork (.fork (leaf 139104127393965) (.fork (leaf 87421577486363) (leaf 125909315919971))) (.fork (.fork (leaf 46440415236) (leaf 54680061)) (.fork (leaf 58384669) (leaf 4407803)))) (.fork (.fork (.fork (leaf 4309293) (leaf 56630151028807)) (.fork (leaf 55433817) (leaf 41877512257))) (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 435857973953)) (.fork (leaf 121510062301261) (leaf 57269049))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 35737416605713) (leaf 16512106102483017787))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 56351433)) (.fork (leaf 5218911) (leaf 113811198828687)))) (.fork (.fork (.fork (leaf 54335955) (leaf 62128917192781)) (.fork (leaf 96218610196615) (leaf 476799378221))) (.fork (.fork (leaf 141304358985919) (leaf 15976151900248694787)) (.fork (leaf 4522391) (leaf 55827081))))) (.fork (.fork (.fork (leaf 43488321625) (.fork (leaf 85221614641283) (leaf 440690401997))) (.fork (.fork (leaf 136905641074869) (leaf 472369652513)) (.fork (leaf 40134926016521) (leaf 38655893521)))) (.fork (.fork (.fork (leaf 4538755) (leaf 62129856946257)) (.fork (leaf 132507191861423) (leaf 48185458718))) (.fork (.fork (leaf 54431396159491) (leaf 137997233119291)) (.fork (leaf 1247920940039705221737177612408) (leaf 4571563)))))) (.fork (.fork (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))) (.fork (.fork (leaf 61029808365607) (leaf 117110136316053)) (.fork (leaf 14844413698051) (leaf 69825498701855)))) (.fork (.fork (.fork (leaf 4473223) (leaf 53002939)) (.fork (leaf 121510062301381) (leaf 88521357615255))) (.fork (.fork (leaf 467805692693) (leaf 26941189365777)) (.fork (leaf 62129722466349) (leaf 15935667331822084195))))) (.fork (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 138001260044443)) (.fork (leaf 4342113) (leaf 681))) (.fork (.fork (leaf 96217938927759) (leaf 54172095)) (.fork (leaf 124805778268291) (leaf 475322802985)))) (.fork (.fork (.fork (leaf 4522493) (leaf 4235779)) (.fork (leaf 55777923) (leaf 43085619283))) (.fork (.fork (leaf 53746059) (leaf 138005152948451)) (.fork (leaf 106113677893785) (leaf 40133315338245)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725987057741) (.fork (leaf 136903761928345) (leaf 4440451))) (.fork (.fork (leaf 4473289) (leaf 56711925)) (.fork (leaf 47245819920) (leaf 4358465)))) (.fork (.fork (.fork (leaf 133606032564323) (leaf 54729219)) (.fork (leaf 132505178579089) (leaf 137997098901611))) (.fork (.fork (leaf 72022508003331) (leaf 1158778375661147563935220793428)) (.fork (leaf 100615582834823) (leaf 42414448713))))) (.fork (.fork (.fork (leaf 110512261177481) (.fork (leaf 53401953) (leaf 130305886822477))) (.fork (.fork (leaf 66528306044981) (leaf 80823165411331)) (.fork (leaf 138004481728683) (leaf 4571545)))) (.fork (.fork (.fork (leaf 56498907) (leaf 140200551833775)) (.fork (leaf 124802288148579) (leaf 133))) (.fork (.fork (leaf 131405532487823) (leaf 114912858316945)) (.fork (leaf 62128917192721) (leaf 127005875364007)))))) (.fork (.fork (.fork (.fork (leaf 478410187567) (.fork (leaf 37933755179011) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 85216110813211) (leaf 4407751)) (.fork (leaf 16084264681195659291) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 55990941) (leaf 106115288703145)) (.fork (leaf 871577492225609515379708264480) (leaf 35738221977645))) (.fork (.fork (leaf 112711552966797) (leaf 442032743119)) (.fork (leaf 57826173) (leaf 134702322573365))))) (.fork (.fork (.fork (leaf 134702322065461) (.fork (leaf 91818415939715) (leaf 121506840682651))) (.fork (.fork (leaf 466194883345) (leaf 1193447346517305449837751713954)) (.fork (leaf 4424081) (leaf 451160662759)))) (.fork (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 4456873) (leaf 58384765))) (.fork (.fork (leaf 70925010083873) (leaf 1228113899115955198964373520496)) (.fork (leaf 470624609051) (leaf 97318524526737))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89619526868995) (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463))) (.fork (.fork (leaf 16512158879041937563) (leaf 102814874558491)) (.fork (leaf 463107498759) (leaf 4342033)))) (.fork (.fork (.fork (leaf 1104319288916514748262167855166) (leaf 734096635537178628)) (.fork (leaf 54548973) (leaf 58384657))) (.fork (.fork (leaf 72020360470531) (leaf 95119232573485)) (.fork (leaf 138004481400955) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 4555189))) (.fork (.fork (leaf 41743278143) (leaf 84122371432583)) (.fork (leaf 53188935) (leaf 130306960662733)))) (.fork (.fork (.fork (leaf 4334095) (leaf 87421577519247)) (.fork (leaf 57252663) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 141304224751857) (leaf 901291679798411096616602468428)) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047)))))) (.fork (.fork (.fork (.fork (leaf 5014111) (.fork (leaf 54319569) (leaf 62127843418185))) (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 141304358985967) (leaf 54628696190)))) (.fork (.fork (.fork (leaf 132506789404873) (leaf 55810695)) (.fork (leaf 43354087511) (leaf 440556167885))) (.fork (.fork (leaf 29140078338053) (leaf 4538829)) (.fork (leaf 139104933028021) (leaf 472235418401))))) (.fork (.fork (.fork (.fork (leaf 4440499) (leaf 38521659407)) (.fork (leaf 99513654517813) (leaf 4505987))) (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 140203907735759)) (.fork (leaf 4407707) (leaf 54893079)))) (.fork (.fork (.fork (leaf 137997233119339) (leaf 4211027)) (.fork (leaf 58384719) (leaf 4506027))) (.fork (.fork (leaf 140204578791547) (leaf 124808731320451)) (.fork (leaf 128108474425541) (leaf 116008879808643))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134702322327605) (.fork (leaf 4972590) (leaf 4407687))) (.fork (.fork (leaf 432904823479) (leaf 4538781)) (.fork (leaf 467671458581) (leaf 131404458745903)))) (.fork (.fork (.fork (leaf 141304358969585) (leaf 70926084087873)) (.fork (leaf 119311039013063) (leaf 16404006515675783203))) (.fork (.fork (leaf 460154348287) (leaf 138001528610971)) (.fork (leaf 96216999387271) (leaf 54155709))))) (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 136905775440055) (leaf 475188568873))) (.fork (.fork (leaf 4571565) (leaf 4465183)) (.fork (leaf 118210990497927) (leaf 66527500738633)))) (.fork (.fork (.fork (leaf 53689057392) (leaf 455858856691)) (.fork (leaf 43433863553039) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 42951385169) (leaf 66524816023605)) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249)))))) (.fork (.fork (.fork (.fork (leaf 4489729) (.fork (leaf 16476112489837125755) (leaf 56695539))) (.fork (.fork (leaf 54712833) (leaf 137997233135739)) (.fork (leaf 58384687) (leaf 72019286777859)))) (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 100615985504407)) (.fork (leaf 42280214599) (leaf 4440541))) (.fork (.fork (leaf 92919001391241) (leaf 53385567)) (.fork (leaf 53332555735117) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (leaf 4391277) (.fork (leaf 138004750229731) (leaf 4522393))) (.fork (.fork (leaf 124801482776643) (leaf 54368727)) (.fork (leaf 53331750363153) (leaf 127004935774343)))) (.fork (.fork (.fork (leaf 478275953455) (leaf 140204578824415)) (.fork (leaf 70927023743041) (leaf 85214097530899))) (.fork (.fork (leaf 16084238292916330507) (leaf 55974555)) (.fork (leaf 101717107974297) (leaf 95118293082253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 441898509007) (.fork (leaf 1238016210762704572061983604852) (leaf 57809787))) (.fork (.fork (leaf 39058595863) (leaf 78624276406403)) (.fork (leaf 140203773255855) (leaf 466060649233)))) (.fork (.fork (.fork (leaf 881482221023039860632889884708) (leaf 133605898084451)) (.fork (leaf 990405230067978467210733617168) (leaf 451026428647))) (.fork (.fork (leaf 137996964552763) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))))) (.fork (.fork (.fork (leaf 4407723) (.fork (leaf 139105067032699) (leaf 124807791796355))) (.fork (.fork (leaf 4588003) (leaf 85222151577731)) (.fork (leaf 55237185) (leaf 134702859460661)))) (.fork (.fork (.fork (leaf 53332690001999) (leaf 40266702889)) (.fork (leaf 109411541508227) (leaf 52642485))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 4489711)) (.fork (leaf 4440477) (leaf 57072417)))))) (.fork (.fork (.fork (.fork (leaf 66526963769429) (.fork (leaf 1163730740281207899548793618518) (leaf 85216110796819))) (.fork (.fork (leaf 136904835670185) (leaf 56154801)) (.fork (leaf 45099130993) (leaf 35738356146207)))) (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 62127843434573)) (.fork (leaf 57990033) (leaf 76424849481731))) (.fork (.fork (leaf 4489645) (leaf 1257824460501553204927940493436)) (.fork (leaf 4522453) (leaf 53286355050))))) (.fork (.fork (.fork (.fork (leaf 55630449) (leaf 1138976170440675999679115264076)) (.fork (leaf 4489713) (leaf 97318390276241))) (.fork (.fork (leaf 119311307448473) (leaf 107212249784323)) (.fork (leaf 61029808201775) (leaf 87421577420827)))) (.fork (.fork (.fork (leaf 127008827564131) (leaf 46574649350)) (.fork (leaf 4440571) (leaf 114912724066501))) (.fork (.fork (leaf 4555237) (leaf 42334217674757)) (.fork (leaf 625) (leaf 92919001325703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53221707) (.fork (leaf 130306155323469) (leaf 62126769446957))) (.fork (.fork (leaf 16084304263614980227) (leaf 53332287299657)) (.fork (leaf 4424089) (leaf 461630923525)))) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 445120127705)) (.fork (leaf 4538831) (leaf 53331750395921))) (.fork (.fork (leaf 127005338443943) (leaf 58219437)) (.fork (leaf 53332287348821) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 96211495673871) (.fork (leaf 15971647750865510403) (leaf 136904835915945))) (.fork (.fork (leaf 649) (leaf 85221748859011)) (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493)))) (.fork (.fork (.fork (leaf 577) (leaf 4563499)) (.fork (leaf 4407755) (leaf 4522395))) (.fork (.fork (leaf 56875785) (leaf 133606435217507)) (.fork (leaf 990414902064898750246649167888) (leaf 55040553)))))) (.fork (.fork (.fork (.fork (leaf 137996964618331) (.fork (leaf 1247920940039705221737177874552) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 58384737) (leaf 138005018534011)) (.fork (leaf 97318389293101) (leaf 117110136348821)))) (.fork (.fork (.fork (leaf 4440501) (leaf 121510330736797)) (.fork (leaf 4505991) (leaf 53025075))) (.fork (.fork (leaf 112707257475149) (leaf 88521357615247)) (.fork (leaf 1064700371882249584611597336622) (leaf 62125695688749))))) (.fork (.fork (.fork (leaf 86322064891931) (.fork (leaf 128107668906183) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 4366867) (leaf 46173003905)) (.fork (leaf 443777786579) (leaf 53331750412305)))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 4268551) (leaf 4555261))) (.fork (.fork (leaf 119311441272983) (leaf 643)) (.fork (leaf 140202699514015) (leaf 53762445))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440525) (.fork (leaf 138005287166179) (leaf 57629541))) (.fork (.fork (leaf 53332555702301) (leaf 99509896421429)) (.fork (leaf 4465183) (leaf 4506057)))) (.fork (.fork (.fork (leaf 140203907735783) (leaf 120406926254107)) (.fork (leaf 464584073995) (leaf 47380054034))) (.fork (.fork (leaf 4374849) (leaf 125909316690019)) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))))) (.fork (.fork (.fork (leaf 4571559) (.fork (leaf 58384705) (leaf 72020360585219))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913)) (.fork (leaf 633) (leaf 110512261243017)))) (.fork (.fork (.fork (leaf 437468783299) (leaf 112713163448397)) (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 57432909) (leaf 99517815234611)) (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792)))))) (.fork (.fork (.fork (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 132507057823917))) (.fork (.fork (leaf 87421711769627) (leaf 56515293)) (.fork (leaf 4260113) (leaf 1105924)))) (.fork (.fork (.fork (leaf 4407695) (leaf 54499815)) (.fork (leaf 127005338427527) (leaf 7129))) (.fork (.fork (leaf 85218258296859) (leaf 16079760531812474907)) (.fork (leaf 136904835899561) (leaf 106115288703129))))) (.fork (.fork (.fork (.fork (leaf 33538661785629) (leaf 53975463)) (.fork (leaf 4473333) (leaf 473711993635))) (.fork (.fork (leaf 103916265447477) (leaf 138003542139035)) (.fork (leaf 109410601984131) (leaf 56924943)))) (.fork (.fork (.fork (leaf 49259331630) (leaf 4407779)) (.fork (leaf 4456849) (leaf 55089711))) (.fork (.fork (leaf 95115071037483) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,118368613908542942973959,984185451737702101558333459,120139825651574157971477,984185451792022408108281879,120139825651606370488345,7826605089579885216636440620,868114404279976009485094958,7150500046082505088912561639475,15575365796859957,14183886583664694,116193165056885788728,868114404225655702935146581,127596536662731886682,7824188272165554867971133539,3961659608259595000986059673701,7850784640197076709814669414,534547092327375986401070398986621041,14383355602767986,24056914305658166284416,116292382422731106390145,8451416384296620163979120772,2520761214370643857659362973193361171407852240965788,38133178422389894449331625460338848,8451416384296690532723298466,559878120757257931113495510918467778,126803903128046244044,147384471757,109803245774,78929162243978103665840319288393709218534827495634,8212023098997335974059544795,8313575523995877288760840421,3822993396831870252159535780070,36775956711,38386766056,38923702505,40534511850,43219194091,44830003436,45366939885,49125495022,51273240815,51810177264,52884050161,53420986610,53957923059,54494859508,55568732405,56105668854,56642605303,57179541752,58253414649,59327287546,62548906235,64159715580,64696652029,66844397822,68992143615,170744811776,968393193505261577408769,971639856491031477457154,1895449268483,1901354979588,1907260625157,8451390126077147916300030233,127989809984170758427,70363060031578063471875343061285,15624128417435957,1038482444534174224814393,8507328170868614942659023188,8451416384314775299976958303,567325449876820817689173205617578369,303476245283290184458277254,955101557795416447226248,14334971185566089,294730552368115620651632339501112126046361194903,1761687081368,65232436786385990002377797505437,122688147871,170726461856,305741993610885359085577106872766697889,150605435298,123761889700,145238757797,146312434086,86238722273439383881367815941645631050595296612783,147384996272,955102134256168750649779,265865153430275551564107400766810493364,281811264703101614960239757234191733173,972039519920986377785788,1742373333691410145766646057126061950341567,7826606123750494640187478465,281811021314179117142555161706762604994,2275064072654846713770461000619386356819918759701680592,133426352593,34482156471225555627140485267067347,114098213332,2308627788483371690791213807135527722553814,88065688506734300762017215771376346345883749061086,118260847290719539680,103009051139467647226337,117432083801528930786,281815159004974887521045105129060307428,35857697722703153801887086249080729714659824,121503834853592470002,314757144642180178942967580862422552249389191673,574629098049158888635149314221052415]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 15481704398558846157105344506210037967855205357448773098065519699365381664749867803078965521672645365403057032831205422201247080983782241790184645998499954418696440493850438440620414437673403077778154548384576744568371964264614152443922228299139802659150802133748176764917181800417764138553354404569438710438335769628605075180613019654040177950749607158431769197886950170844380519528053790631603714512045703028840352361766259096339765567827031087945964390677605089334189775124853521576466591752518807888230607545027346595039655087858184630762874838181975114413518233297418118581299007579435319243479570934415611634738539823088765459055876890957749888493796739657104014811947092793839337177486584548575843387437354044590898318660709953868911389855388933758087836513173152016039735731125875973332862544236314929830474560503311239459844879877778633215225690582714698198808689907668695136402033598577081669735479810314494015691005843284568200718659939027466103977304766501218652602142282049874655848404308840692721220259239892418824187891753263538409347225068887975108665350242850835527371519796823765778028656380622754403272253108297543106531148104512945918122062543195763813779631152908726944516926303694081893149437845644912167401899460653730804595783192877469782806750989203147870547734409016812822344464076793191172459460961180787996548766506467213666510925137729849633577504684877650446092664958937064064273972690716989690363198489364973608261342653721444748586952670170426336444562657226575500962563904958030110187536257645449193720455827926758051689486910461552950093534343092217944220671945047530953753109087139162584558383232945865668135390169052690462456750028983318192420547363735778606145794376065401485191968575737656718265686781633795695927692561725831763123395557035892859851877142102915018111946069329611630335099675256397764570784903512750478864290340089490989587058971866134002143523520115852880516913995110094002977555495170161801135842344922218988603831843945370517847460384046857704071810026076019183671944478560276626422205718067755884590339674637358831523647908113904801797004846930871476770239349263120501773227867705472805750219793498670779679412933074464925854134084329782962213077774830988889260209213721136545862632816020714279980410574735319149040475083406285686645408336335710727542056631922597981985964476392274616739938305939654901577245283410768673945755484900216053537495064765283585269459437922373097622107488005835085425275062245050544824470081653636043535322070192762494993652365688353345311869017541283347570630434359767862015491206605233840896028073640052984453639569644073167079583161344329988975009542431794455786884418897452346686479127679015294251155871602096606850095789973035629451700596781534434375527573057437513866109521200359702207520072405208205502663649899979876312077399706552525608308262354442457363600211337927714822420967585428171715987892298683563597638082365149426697172887962949102237974548010641520747231781550900222294957461878148899635737591543434372494767123348743017218315917729619775836486724531360700128712323162210187839717650967527383070344375162785897524498928880994401041033835461397679324219476102994216446069364170704919454155462)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [244597424051107799771622916636940866127,4586566354429101257452281882572462297698,252573684006177816238196290913606439523,534321333806263712599065707111617126,4480886232054732832296550254974993535597,972335068211100192182900,567244319581955947308330195986780811,20257081341601603432632978507029706153822295395328430803,63878578895476778484060454490837,162145490456992729774618452445018295363841306784265581466344,281815158975264327168581929053797487338,148461097711,146850484976,145775432457,150606222090,53445789688705395680605871746052100040097511869091962954960793637720937343420690524873059998216337480775148827633532370033592264963664582441439342338666923637797095905268735]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 250529759464598276930269059263788518825880154764847413357811622605017366258939558322012142233093655962398269359615987317691382099227852541925538472595272097864790344883442459944183317659437009122259089429155488658013076195527016543650494466696410340542215943322291777800303981312683247367624737097706697406155333881381827284970367318676339458105131135712938995528436060370774898313078722215458780456442990832096012682628674075418531514697081749947480028243887231406654508367789689691425219506001885190405211793016569856302814498504199265814695238880985751803962869889372428757474445997294384562243541912799167960644048723222490197428055994172543195481319177345059460167224798226294527522876371225696828296760440638414575378221442650956186719414629909149249742707842220064632393402696587226003363922446502313370215320721589889460959298323228872522152673619565364005179787674532728463888786295096869179123607392123856476581646976162429352191279762632531476164608055702040628498948342050103510810266381764063087258402441502890942675375764493657038503556383378932146874813014306502177923712560198104184849042753553245803775476808362102483936766161353234666796342691234422635741329557716294139779694392465551645476310145446003671918865543929493493786984712499888147377675339572454640844668230159288661572072384746298597748751072120520815960640409123319642757280988837695503452668017686440630762477559423789547622468477784279872080584650542812563037538891995168849618563002817469717033979954520546224758932280160573937443806245729900306689579532669127979173179005603433174320813465165735076094526471682655462380312870653654608490176393338936961189768003509297670456326004631030393991514094467820307415059335654689590336571893640999739169895588259887895574521409762107734074546739188608526523852608680412855570847270818848563665405191187436847685415608435196878878332008167070215904735794447135262808282887620175822152143628018670526564448386736949208458806205289760556906934837050962503014431689717317572404601274369022859049192551926887061047723231069521537686522890192459182654609456568455827629817431523135918685126238599424493681356324857423710328635562263260161910602597397633149122859357311391984432870083030397793262654405590585127228109463660614895754680928238906110511932531093148090913388807617386495357721800333952055595335897075211271128194428641708744072962439276889899004659457125946972334885897446476179814650445024754439126547641010703534226464338969655332261330841642708670088846480630243046313347518318644122060240502125681580810515214234157313655253881032028255225686901659039099376409420398066249745608468960910657055390815840086122024464500119248024136185531363619765691149770542737965302950415958677310087766589186642912573522931874316446247840441797442855755275890418388909)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1795209629370149441827180070257838513822689368581136843809372004708132575690987778376422034246067131477,1526123750102105,3644632100508856551023087981658,15324652449207393,1797660382308,15320253865825381,145237709936,1798735697011,311057201673539447808240220712296158325,150605698166,148997969015,126769088193474860153,567164715057864448183450861143331964,1846523040893,15223485031093384,14634074856264841,1786386158731,1792291738764,145239020685,281811021314183953288591506789509633166,337644682622688423273093138116352283791,15421421283808401,148459787415,123125328636371276952,119089606531404502171,126764729727234610332,38682501290526603175637321275183071092642978,70581075010332554258768285504683,3693336544184603836,148995609789,122688935102,15025548778312897,148458738889,114098476234,14928779943711947,122296565148254541004,84776730019711454914702035512877163176652828841165,127161046494980150489,1051739115552189626389722,8398524109233535368553403611,126372767029025150173,8451413137669663191098037486,45110495644783211040979675639321840,1041729071504341245629685,126764681347112178934,123918058929422537976,8451413137669733559842215161,127161042247548441850,3367337155829698736964179203323,90989004122520579011160741663113041916900956968190,303082807363423605350829432214898611456,285804384960600707011213509683399038211,20402607364,1870148244741,15122317612913926,69907439983678096490954147075336,70581075010332608579074835453196,15623750214063375,271179793743935201531046476141237638423,145237972249,35536663516926800410117125085893914,120674974606304744732,69235813991036703948119510979873,303082726124846467286565897874597745954,4692738435204877347167925724912848835876,303082563865569638664074849975632401702,46935259005056291691348917409258768979621345560441043971487004086464419129,65443336313468968690506539308347,14730843690865980,135576196413,69235818830280045900932190639426,549169008486529847832570688017601869,147387618638,14590089022248271,43893531317140859200334999466349905,303082401606292808860307489078749959507,281815078043705989663732045959830705493,15623756119840086,4736713942984869075854294350433337349463,4179563652427549416711757436248,82949852973047826185738552011429001487106198213978,76006292801014731719675900597689718104484476097885,244597423456874819511909412645270721886,9278111914186368618124499584624895065051239777,334986226591506927531424716490396046691,46710265188,32534807464790994680689261532157286,1619379994803405900124469809627750985970999431715198322,148457952627,4377676819685820423936070478344294077823,37561895626732384739211792467493757958067602,127596536630517536151,4480843395674999949610808080987297256880,534159074525792816249172330465564083,7962950731998134565216294327,8615840331279570308735833530,300707217418859346314562861889275510649371334090,36997412994932236559293698757727693,1798197319118,1785849222607,1791754802640,142011307473,1051739561584473791108562,301819652241779611036573086726936753138317759972,4646336825053666954309271387596708222438,14179337922352615,1864239781355,8451390411280832438460290554,117468165375106029051,305741993452410899726924217510437197308,34400759437766595860423767918941693,1845984663039]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1158184384685887567413076047514208416320566848426354346146903966694483875320763784533269797110927033635288028364784538597741678573640112448907480984609465444118403791711872705863579490188591709520669511794177366151324213555513622747638527298680648314069289713195241611439931942806434907862778170955563741427366950079682473674645488562128043621839020457423821735077874131856645296924083364566483295989425247984425707037916132979861964624749182193786552443871453026212389243645161875054366387002271830107430379138920220976062478571321046777944634023542887098488043411941523845930537115639842855268580108429340784285414823189978247363540759779857455908344421890399801026393738768564813284500516270737694055455721103552109017326521733949148157862173061643278461352971322712273304125504670727044410034532893293847953151922450742387864406889485845561208037921693357699596160953077312198851515753049069469189909580186432085250121912860845874440036967325698096811550951477110275155478745477674140381198435070402063289116253563857351274037241191450656954166812435465706112226283517530072913565778453426802470730818646164585877307375304410107602733422610769783688470615057110306299694146965982814515415791371618163100887816850781479728808914493043590588711756907086838793056871011261286636881516512036337016126694758491812107737473426150199417774150493610111079059714136765035972920984381613832374632001384695639637350769421107256314509183379825020118884899366347336208745562537475701630401924027098775667149645302257195911995036929313466775377152682699145950742098894908884257605678242284724886577934026563312149990921653130677592501695451581055609681607629139839526019843365761575489738936060525426940719714350447221436345225749806325070500163671004265513809821614327097470969120814429397001620816176739699605776012689566632165763584003090481742453930231959162680599623177296961619951700769650364383920188046460960028843709106423086347235096916284380131720562058083421291934104804345089112452442744053193316724432377254405973437675967562392411035069431365944657997813738625000657007911928607190676026426534029438091352208198999139867746321133699527910789223798260282963618541063913240219963128263416853163949689245421542461300368932110767788630577306077802185634636968631289919627206311444296970774612014880901626558170096651925139040135867916042218423004309748696400958294226936079123544822154600787541514386291893036103881853803123745807435484287773495911317077422848180781727902015385128736643244516492028822394401061593701884866215960922518965642776595951866090252069531048094212391487628770978660967675085061982625744586736667185380510099626124614011329725615301417730056054830805866613886203691460690990025331319536710811162212293950924120804235978947234148051652365379535926119307584043438566915021566125259566248166667918901685753327139754876866536614834565450241651509685996987844421951545849107074429322345233820726716641816238038302370316208524983523827996994632042012100990273406341388435712576957454942001417198598694087440655224189980695243314799502275273213824703495505672435048531629983116636717527597472651279362962170335374762050773599233114082625117605130793249408229167323143114028269956615702126578953315725235224673991510378547905717)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1038482372476579113145856,1614323379843377491646106244609,1845986104834,413067244874464520239087282157932871428833126658988895896340633105,42269611266746657269405941041075741,271180036934751020713509114522490377761,244597423456874819511891398246761240098,133425567268,1393956765705762571727413052665206011336234,2308641085631612934034811810755975228692014,65442727014413161053036388390490,7932994252207748412946355803,1486435134994985301290420992038096234255969,90882677954498416578978137637264352760433819955266139040275811398686312,8207659807779973084289296443001086775107262060,8207659807780135383183833690955486638293358195,2504638410930206115896554092240310257161850,51026462678608655095074229082868519519081174370840294304355984,961890536075293865645720,7824188272111236793998874276,64551332811331583524060245628586,962184530918231123269294,14183886561089204,961889382942683026265786,962184530847862379091649,550709520772058891399688232024250057,128386078372599273165,550709520781730297956605265421899483,67205476255560015329380643477244,124841914806504200420610404838027666073983796649781896038141945031667963434925063619581710,3432042893955491144312756086796025732744467161436501861536447320110594570187880544818272022,3365401580276579734263934865544351740171006037229657267399425147206911197588201072496842520,14735224557115163,283144549279841255679351079270186555170,9833197860365142662722582444608522269206364668666198791979,305741993333568655955527711118776997676,281811264752620426343080500554430125871,4338039321449963725856814864176,3961699507091521129016755230515,4337971620718603565688125331252,536268841294414286493359823623657274,35988392738108058998714386275204366786991939,274454940333379726998607690,37971137029051781328765050830296907,123918058931033347917,4912455596463784758257938601806,303472702211391326654404435,1535223380142029082566175332180,150883199098559647361244460374883931989,4199311454362698736779508881238,29857420400348812579478538015905623,40891873363221060489675868710016857,37970849813664483375029323816408922,34400759437766595860423767918647131,36997363477330665144080504037939036,36997413008230420575052420924675933,3961659608259324778411347679071,4912437462133768681051288770400,4516285764802221305012859180897,321692972949234104031969997296585807714,241938643055705769422529402674851747683,3307908780684086572792722691940,2693854246634682870958395889509,236621000826574076888484617188686305126,3248480404358026903089244673895,3644650234838872628229737813864,3644650234838908665822849800041,332327446071478709594743429250420479850,4991683760158784831759117457259,4991683760158820886948710455148,288462110706147077643479683010251003757,4516285765982939033117443495790,4516266421989107470946063882095,4516285765982812925730270484336,273838817444890227954842297307277170545,4338039321449963725853593114482,3406956073380423191234962265972,3961620920271913868842934474613,3961659608259595000986596677494,3961659605898141536976525072247,4575714142308998702819847903096,4575694797429831507103957063545,4575714140242945341170752362362,4912455596463820795857493038971,4912455596463820795857494087548,4912455596463820795851050588029,3367337155829644687171580991358,11107018054345552226680508951688139331301644161,10527187777519456040206032219439163946605877122,36997383284371293782235699459921795,10125714474249002219938788087332641783094024068,8451637450077511537240414088,117023070021413377930,958948245615970334414731,14735242274248588,1762224019341,1774036621198,1810011363215,1810548299664,1834173503377,1869611308946,1881960847251,1894310385556,5486784809631421341623958738837,44136484395272087592125245222492054,44785719597174923942692205560666007,44947978874004137306083783570954136,44461379309302662587322272380753817,44785977091124784314196519618746266,45434994447018386152554990564087707,44461557650050641426996599906441116,38803181887362579871762539768573828396357533,578212002633638396551788109022762910,38803245693227757678421519636638503999543199,146312370080,146312959905,5397653126802873961831221794723,44217812128272677170821682524657573,44217990394058842542234905365321639,44218069622222537542325996582737833,44218049870799285927118155486926763,44218168734806821381909232891008941,528804429274476887153904025627367344,7883151592712914041070688179,138791065524,138792245173,145236924342,145237448631,145238235064,145238497209,145238628282,43893095480028267547037878207059900,43893293574614250444038526504081342,359574185521410097615783656898723420096,43893650181148394655126076870432706,150606157763,5556109451831402637018309695429,45515886342906384077954306606962631,45516064608692549449367529447626697,142549751754,144160364491,44542132587345121000604190248212429,148459919310,5476881289317138299424765745104,44866651141003547727387346268788690,44867027501375695995801217406474196,44867086978116139380684467528079318,45029286778204909359192795416762328,45029366006368604359283886634178521,42918648374063510722972253082228699,125503519517135869917,125539552712201344991,126296249811261003745,126332283006326478818,69235813992955435547764557420517,4540659061064159571798372628359486216167,124314472455802132456,127989809983096887273,8615846824533484254498002922,292899354162366956131766726384468797649504540651,118693294010553800684,119053577582696929262,4569902563749258209527790273957743138800,4569903050527088698053324164229832480754,4599146553212187335782741809828089403380,124710789224084609013,308732703575593738945191283640811517761583945721,125503519518209742842,125539552713275217915,4601143073207005451210001295472451393534,125539548465843443711]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 464793374408698719320196063279986839972178037322660665612590715723467843062117514550753343228487359964663303183036672925428450558221194249534776385941612000549719675127711224410129435870067159277253684655199512754610947716476001200612682941452191882743717746510885542596255673737288797408347960602381839831022972117812638594853682852664714970848419358390993588084028333456164848848519457320557900581562949999638518104584864366875646351262706050090589962131301850420536431123010448322826058724540876158138734278277119747548635835040369702724779820389944033728824326090755054179164941544672368330392402350310089325511023381292391300497278670222696298112974200382425940903994504804993170703597413347174564719757888477205553778267778699234971003275188879988893268590895937658583710478878271121152527918049442742441750681919857622097410591454525196360040235917442613747366439760824464351460381923638711218988389349673356690301871101350476411365029854154189857411629677996444120991793896007364091770172575050291302068283356832020486359615056274689758750322898938929099025126292907282323320164175421505771438529271695315074671036470865715742037384721500392290482383452264576223472832448472685097459368416763856646708234787209573823588975336687643090619675147008342523717190004601722994283494493644842061209819784261483891914706656312780746815723896573624103808102320890722063641094096342441226303141720838658249191702624451218252358157619089057213562582406269230347625881619081319519532843123267063767015364022700544503656114737037635941019591827358736910651402488465531869146786472321718333515419376734460575227729212500937033927682057418903018753291200015135600888331577977493634613866362880609703941118307696912331687849388180971038915219420130417913559393796981233595317292507101563675046022842446534087774179930045787336351282098589378876449219182635671165855031334636507544414014529194746077477940059517894284449893613800864361237098207727949882286369017118306817939110794956797688460033221713672291801545027113368182434750925074407913387095350460132763137834935849270239302780026346979917783255300051644326857196780188356391428154389466210248086252084938538453768507797859637668689015788298482099613611483914400946356998901881282680154139788214908834899528555860428323204347535884345409341302420792308114328302594211609455098723857314431435189112817911681965853694199871049539927733485341852430418720930512693398955945678098944095623552242705651917132828877537659037041427923921091884862557063363768125899353857030659481363924179356410447477401004783192287902149356519684517870404061259303878846525361829546715391888429171065668149235488335759167491432112094156588237438643606455090858160865284045859977550260642955691166736985772155594836614316619043588070991571767823002738907855557315313761874431889178705637938378674816085738056784811053137950764084783535279020535087680354363796722951793961524582850139258283363469852041940105765350735473853484922377984560265147121591073199742339875680440281721998985492250386840568698221331657672072005617518181807829664741059558624979931267766968991907815741716814476376776158789168861127424207092202967403997292446992322120459288957763655487905122719231745162295811440431729278953196525674507294425581725285147558505246747939760923226086172326108771227862082249060422718345491559983304725729977922781282573062606953382288691125783814895667285577798506506793417476316549015621893296660812507737721891653066686729972232904997848859388632041757203324220481148311228859926667404952264870025224142418109320643758200028143074838675934919385561778432496656037838057339497491569652663114)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [8424816474508384708024342529,127125013299914676227,127989761602974455812,8533633080181671171888519174,118296880485785016328,121467801658526996490,119053577583770802188,119089610778836277262,120710959421247789071,536106255205041478798066194101409808,7991968198422224904444123154,120711007801370220565,120674974607915554839,120711007802981029913,8100778310805555430850566172,3049092192575986951805936803254530428999710,2967424424514961720574726897470906058250273,3021869603222311874728866834659988972083236,14232080120682540,281816538773390250736617320422144317486,27422946905149826026989548906584117,304413576891686011279253352534727825464,34401264526975211570229864595396666,34401264526975211570229864594413628,281815159004980933183323050757121480766,34401264526975211516177872167639104,34401264523347696187571036261455937,34400789154372610601545474997753923,36186334530543126292342419812620357,34238985495089327422093531833014342,40080557174451331428278888807471176,25962752021863695186934120842270794,38620203875945421084130078857467980,25962603507745050052967617268783182,36835133924361464179374987161999440,34401254644007079032566122948040789,20203310429922295510724108389652575,271180036934749811787599425701745006690,3005520094411442905564027346306787143686244,2983742022928502843902371371431153978153062,3016409130152912936394855333744603726452840,2983762629694529639861422054052716298442858,3005541367739193020033206469144709516925036,3005544026357473576047363135114132470995054,3049100169323353699370675084865398802061424,38803229741518084215638617454737763683702898,2967408469316297797656129390274429104003189,2967429076082324593615180072895991424292984,362234994638955640049776236956856424571,2967432401262328468139465179081774431311998,2945651004599384531953524098020358258759809,2989207814126987973786964487987984642775172,3010985219048204716938492022647257755359367,3021877579969678622293605116270857345144970,4516284557057119418480484128908,29856826167367814509814035403675790,64571126554218657544724111562901,64571128972070332802779479939226,1132582020774673485057561870645615002917020,78929162227644550053635273042151728061809953347741,84776730019711454914702050021020106358311085152415,699389860109333570172621569175403847986777805692569076581723281569,32453905642403498421548423659657379,294817087559743800760070751326729077881179314348,269850890078505622205132797574035642541,199138920914074981077034114235669564068797784889519,613662988083073577086339528817298108046152863773989045,8207632574555659469516999989277182159923976377,9833179898875216803956658095132899612981051190829436901567,659893331653958006471979160826178525357322985371863069931754395841,64551319513147405644547854801095,4393631044447306821267556670860109387976,69909253375505328485190044752076,271177440578341782070598846770808887502,576495772311708179106422151288789199,69691375927705657841269740214480,4660958333155991651464060905344822941905,290715481831140327959910203487317319443428776147,271180036964486970131713954655714941140,233962301515400343419901837545875282136,29856826158901496777631729706244313,69451851455214804730135746549980,373567703802673619964751454085687644477380599733140204196129249505,4269898485917489378,10005346179083137239206825704513470441249777844325100296422,1200322533848503397653905543565075848527577961305217258,568949567110239497726448377653205227,8478009210553279853588748526,565379863012743101186143503030163695,567164715056655078543100153860987121,64551342486281788835875235404021,8151546701669182551951775994,4601143073207005451210001302069521160443,8615847119681389467405228284,291121621600943313329662244648699140351,529029348137634969220248439609628928,28192702754384093925488298799192599172762630785447128963347684398083097925872386501667731904769,7879797824778237771868379395,7965365632212632336587397383,281816538684202956582497904731472632072,281816538684202956434923952141796219145,1051739150345117590460683,7965365337064727123680172300,1051739150345100408494350,4736713131391332170481079675160967387407,536331471165347983835383557955623188,300738741176666288055925650976474120316059228444,237856277165989143844010588827378648319358671487061660170109525212964453007241847402858157162207525,306680931532275529182439285133680273381558163764,8533626586927744031986620725,572681986059797748611834502734256441,572681550304903623136531133438466366,1948301961160666671242950952481438813581509232675704907590353596492442718748603955404799503983622330697,72352404875991699720210804913829025882222205540682,985574056089770304439594369315493324265813,5358034213089756912205003692374,4209225856632924017098616412503,68470278517258025593050375636765995351294805344469178795381491945426724816009074120044849768007425877369639120115240901116,36964062706725499012571441860356962160300929207514551278115327]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 38314857030246175705509600251820931597439464585674596133447940819477400687500883892366644371846135962832025101011911473582846347237493465957759603124477074052626976407376553886337171201832726914587566028288112081812011746288701040402069055072982374451883281051908358832614318184614431313016099216826007743098821711875358963623990980653395000483860582696817309996866158896137323573999949229229131578493159906185984883844629173429058137738573893620637967096537427073480377671161101265008417868744403029925746079762960495566260527956789608879682395380872554542825062867211147166240669142187163755717271146933432358213259986088531043878901071809195888140447199178732035639963525789370647903944829519345372790924674005698888411642741028482606530835943004781511422714926486548565023320691351953541245672247051374026639448824083587394103371770236468114240969130731417447524958625856475030215366739850382584868037658526982334715449510982176539802298850039357212579214310967499072292031374575268170806510351785810032069701583344145218880913439543416687136343822294158914044444194948460530476977906275162104328446475202825870390607673082580508830632659315425380244443151839922820323901755263998306270028535780500131505042177456992131961663606258851791749841223882919133393607924970790839972527781182186265878427448971803268258003313202690479573546879567066718298017896779482364128520314641112004672251080644337144424056914808285660478025513015923502097770634193093200684576965999979667775009628241607592405661782880829183182724520588286497905507215358240284012413194784488515109464335948867400875717261784959597225370249333033520162558791901302472332545458638256155049251313224952071446890787772941774060987124370955432760354522455297423029989965820316795683245919566188175520651632201688041747224147012745873514883588140729408135365094346161107136900221442658842833506734281124208248593454576368255294291573567580229751852645548048825066892234529439923067690931333611322687272111220739140786338307038382874119427526220712664076431515757016522324380776719144221531863067978694409184155512835431007503967452728147846920230321048054402765846606682514647940855388111236360909208449604104572122646338155504243116402887727389008006334729531192100415203100284828256148456692727336976293426470848605793898192277597118714901386229671687272494633605788509274870318545128637916083869731021102843397271432085449352152003967117389745655304827694217260587447318397825605662903192131713775133632297837185567734441325758679080737729096942843012197720361794759376296704040877004681999251222994825497167301308553691759203147976958321912834399381475837024969416870351190325996907960939322924525264434812910160166733513228697705318784013814064876516141985817957323275391781159855203036318047816929586314587622050201586529887892595129151310710934935336438207478315282798540973963347079021620323965387150610842521411989814104093680610614554519875062587130215902714540892321630997025733046653171353208486176941375132137984804384998374128040565623538229724535094298804691081342302299007630584730953921786429889093828077717493404921771049583849712120088088722550122271646219011383655770807233925254060687344858065429260967573571746373727979362717057)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [8163058316718297840106513367656345928785992195,306681029533598662746215479060755425707943893508,536169201976532284805793742913116683,294816869757096709428919596798776459848073714190,68297809619693227407303596332217601510976638589758493641775639,1892527067617583315990054313682664736802700519522407332700837972566385862302271791823439519300968356378,40242836246231324307301269732039195,40242687687381390667784776989448733,1393962083591657975272665940582864705296927,359576782283967649014792691971842218529,3644632099475280368362979760674,44866611522087620568610942036580900,32453598597003619623325372789299749,44217574414771062262949809348254247,281815159004983351772886099363722730024,8424816769656296485252340265,8478009210553350222332926508,658560318515705160008296009703722559315198462221195822,1038482426519775445097009,112692685562221422453917425194896618833640752834509375247129142,3441492035447277090513708349510815328706375828301651468167816135671564600631118678953400887,29031961576633902193032444521868350214312535484060368980438515075903689998526010406848092543548,233290856784452992840232364397535226712117543575414655551783636127019883283851202308697910902102591,8369199393371902091518122560,37687097604280335809252821072743749520562753,4333808419854371565697646094834919905861,64571188210913269085731515636296,3354460469075564428136516456085121681688796001912115617615734939715261688653925338235116105,3332578246673533815881679637166661564724375931277032318048354524731962670785373869711661642,320710548989566712260461754187453987932958150670061181545722949782576186603373840499062562813946661671589754748452340810911011201521654379,37078542594657232066190901764168300,71212047145676973338855057411984708452200546837311423578302712309748606521771603413173558159303122861787676482534631381637,583369090217385765591900630318978731640426879691255181953374906490564468169977687164545913888525279678466487130074077561199245,4333295112513194254597335537711774374542,2504638410930206119524807686988434405169809,1041729107541934894619316,69909257002875335211928843459292,2415424210763712664900197061250953437433021432175326,65252272841234244872074148289328,8507248038050141200851737394,29856826167367962137818616701557574,29856974723800044138110248872811349,37484279947431151083997409745247065,7965365632176601314775374683,10125600088190162515357003677597290469053799260,124710595710038121310,26844184938050664136380133852516678069343258429263153447255300233297084482580186784407123762017,1508699382626204477849620033423120786559797512203148132,583369776237096462160716902981659875218980424422146932453957682020190996899509416976130369973761491391593433386143662309743490,6155208559730273670599878962157263625114503860514682444745,577667474655417532476073068478880488580253241008194452408413574459762896207027325532612353398756359691702703909633508646165503]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1366169072179376312995656441005243462799336516018395490567116389370738448927975283290562263139721500974324459883287413926930693380877217614593466589757220903940402821819629319293757311129026799295192156872372872582046404811823400441720971321813369671941770632313926975567087156202699117417166997495309615963920965502242140486891649547650635775054527190019288432107492792476552615466222244309939565366848557224845026020901093225799335093835825708458247378306477123811978878291803237086989494739891704848864765196735118301741157570867392523276214168926468439001770839213614080595855695562071114247846045966964657536718340632428355068953764623414366727734337511846655262759887955977388988859704354267224187049453642549760165640035925697954493198672653230965467444033296564507465582051866755289484822654264600000317711399612275785458550675917540093567495517925329232129057438181125894975218227678681544560223347426121636509107036039671098037041725014818857058266030966216936099118374266339493908246415283651529506327796593612902942126169830699410469150314768143563842101917607163294851507059671089289845731286819886664824080371352494678503141603721224990965188302320257610611241729504798796081725325337976265971883500352831848717622422926690465714147520804975109469231766835318328861328832920728013701176533875408648892151552512761597215850448805024205171828607263324452315202010642272354709489297124423112848172724595575427520506250332732273202722633086432088624080026338749429879207677371303335057462475668186025598088522368655073767132262059910701078805491800440195129017865750901157193745510959414679774475687839897127350140850282028707078660938103284152166054889450987857504377771590510656396127533775936677936984860942854927193727637818046230568236897597978739156621080961669254972725800164993881496877010272318822733193886308661868079568281417895465587619890338976961871552606195293099501357127519592335237453297325628259838670309983040643990152080624703675755910676332603796210684148014216894224209481097338920876497753827355055776512409174583047435098513736270884350789681064082266617955077794227771653205853363646431106374204522858192256033553364923800426665551866395479107041307354443550759059435306915431851082649722286466408763272151337046702515118287029546888980709127320770399901983103446133319864179497205452309304771617277396927753071989389159875724549851173108982173470936341422166907608774704726808171461137155474513578378845289862073436453929618841596294891338508887304288139851994523572830789154896270798963225167806135528983927064817359078461236982349346791562575301876122090028969265850384228348060609420087219037981199303553737692613468079119688721328044356042239313805933634987946233191814557224807824142829127074636227657904818033538333988713378334273664668562929616729077681335592096224777961822242599041514878149797656075833856495745075052266561230168352071205066254210065174743709512032041851630108270903261307007928003355657478079336)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [84777220636105822507281525392658216848435351493638,88065599303766800461034770020027872485936325565448,217638076786845073642681345957011477622294599497519809471846687802858607622655107451682121305922577,10750195229504437753077404300889534859663481906,27585225986601521151303505958018104,37687097603793557978764295538853477431221425,562241555385364059320127929811325187641517018549999145840575591863470303221163836286006115201343700442296,68632568481779111605929579208623157006799415339368950511280759629867236816437471828701764920113470653,231021370558787025885107393802889979425228179544170541829027218833188543815322687837615222950042814,8507037007261781616232537279,68633002366377448647476553932046531694521120428466688588184218146771131003179800445873127009686756544,5476907892474562564267784281282,10750195229504924530900638385899874640948468935,20056556372908928047737745222620384856537513584024100043,4050791291088142380778796621004,10397712945570617615947055018332961264727055850198551076045,22068054025910384210657657361931470,2967432401262328474184832146917868686908624,88065599303766800461005053414013131335645433797841,11419293821338537216039977538843305991567023321,364890610667323539171432352405479234778,306770172654603999318042235178696473822032403675,8315993670584956700441746667,422945095018872246852473623817571851595517382526136165264290585837,561662972802375882612812632251276526,570911751599765191739505286534175989,231021370558787025877692176963215910254235903262012613854984754348587136039772127186920023798160631,38803160621418805498891643398526852135755088,74910032724984567515422305763830335454836805180753,694494991317174426788466517167441802786512022897007954,562238001002734482275775112873422399411034679353123849311275258299284502948170714309844947884957189119409,68632568481779111605929579207960562361359151202302289233215076977559368385157289182206557485942283727,309093609840020455417081057643783397512223181996118012236835553960348949729364350608678571144916373558618647997554153,4413548110831832344524077309628773664196460486489051135448846239435214436173707752957698079943872473540164713267050852975342886393,1742330799206524492699839703553575102553595,1022704966094778651087426829456695353409024273985834130185522686822608746867235877520469499389,8615847119572891806920777215]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3025251972303187922161823372637807180339547194285039878318308222979696140070944249464522818775952009627550820541743107519147349202665588356361548004247897070211095377354154480033233743860364447739350692415661073266333194915011194709654781775787053075690155536311287135616082596510243275130316251231879627470119748332058346883551185547467692601047165581150831938975164202592721569532825512289118966885661152721406338359153091406769543024493053346796232039104611485944755442687593388112775064018203943547394376832889453184194004850699882742699765746616036363060055326387242778603152033041874980102875972709040130891126702192067275026128199449521613983025166883064913209184280154608411959679833589866332435800286939127474429601362075592045900928935939194734419351539318138191862773233515326659189548178435043097560745115538905356447167431738694324078318834411604894286631089291965566630652988785870453331994807094524781317354051070125858998745252408911981987716427052581749876440885682273123626132255750870743612065697868148278265655162020741768253582478685834796275063543592109091720936937824267055064683937288758771754785950227613236845969481872719952187069656068419955358703748044950192114898605224616372599442297979322843249529641014249667914276553611631816306802651294108542273590357186440246845656528535933525300806098116515051251152456166497540855956055292540482414155820656128451223019685049818758902826768405168991029378198124920763326759468301351284920319661711163615222885210572749429470148055293082134584535297527052302259465123807383820185236258178066026327369894463616296136340482491260647438595472977801072975167484874570198054329480510819706486823088735227069753743855391185085372626153319443511206888261973689523431268505261175550899718499362223463398622023946524463844542129869268804505363730800429423120570901978363836102036799464536318864995136995065495338289886909653448583993494109529080706305341669645387039960802711532967251713707659128819080986780198546636048097226893844657505133725681509408750268160291292363166837315964043770470968633496206646250927896096337191201717790842598950470792611242948735244714420232882210589855798500072605816943915231823129671583713702986544725926401503237427764054847366392005041158540172130354673532274613032944127527786564118137981433090325966470929449307277082774455178420093216795729107631498221383828953259193106160087395848221761676867332977457958749681495003778033588492327627660293167485950394767328051858525455606461886821465557771017493417229410696530830531994193089187355889258680465052665691737846990668926741803603250782490906521518358297595609075804788898861333902482002783178994866642352369944616008980460706527415899823679393866120203653885683119868951496265049168948910909710852654555654059952708347438431553871246809475973927678945766713183216942492022005649541662534447358122312831884237934711405706544416673007792388446039703881068763553076405700553902744532210889319570945147948367401284853316021027161857482734525486143706562057188)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [366884452631264963562583222862675189282,5546280896577899459006290206487,8377999082248426709708200586909248335126726852491951811800931104775172404176530162440409358376729,4736718648513749867438674265843366764315,40242836246231324253244880063864605,223578790730500104809330739943232379514935665022159305122620549541796562028391486167710938022649631,281815159004980933183323050761953779488,291116347530664349402401326680346631969,24665990914442893041162545829457291687306370850,111085747517962432178375463102555456231118549840726582411829027,317876058045839864891368178683899636210820620069,7965372125466544057556508454,24309189865680230929183419113632514297436151591,8377999082248426709708200586909248337738197393706611926524945742649548605116458046391761380679468,64551319513147369602556696305453,2480459081324273244642196897855300393186794447937336,7938769264199122668460285754,9634907500484796991928062791745024442418077502,64558970806875391535277148315455,15962313286420362754300341101657468689560064198989997683928881954143302895837633937881735933072687671385932,38432006945492940115365307694155318700121937,120309333018770789116161411038318927700,985574720703768204152118810611526589095765,4391781955832158745730782978130363653977,359574915797101804759550279690024591194,15239513788321809389043712095539740451213921116703297063521490246637657072399912017833,69451851455214804730136551858090,291119349386708020956235820473979609059,291119349327285688964126331932235636708,40242836246230733993472114470330342,7882217890008741476854538215,1040547713364545645172173759872060337741610869706330567395857786966694963516250806461923565147579432980050719383530,2463369128074606050426265196955572361481846303858669,362234994718233369408034506071582580719,2463368503653740491568817233953394691991468666626033,34400759437766595860423767918616562,34400759437766891080393138379137012,4199311454657918706149969076213,36711272116292271491201861655433124335689718,40323767750157721820837033118408695,66777414969633833370749869334522,302790415174794730448989017684690961547550367743]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 70227868336562051754525066915853533319929014428521793072737884043167058305352848614368173419356113185090297213272312605751878078329973559622015074269178381315435522881424543226073129435623955259550591062726805199029290006364222685316684578364207097454358548402789034720989653492581945251009387171653500768920864695183975712411918169566518080694704988718444150992260935369116997792792898952933256559785412495371930773535535728239481334803377777339176560508049165106974293922368342299655671441730841784369465321371137172924819921937669643942387938675342344515696095088062397792612871350650945114323742622897655086802125958392638438485961219051070376513842496261247313246466421597977700497512533948147545053799382530054760391456906086872458728094027757485346151149546946845692022834224513111095333387128276708957581951111635869610613477531683226779225630663604580277522383509991868972827562679370622354206185012718386090193201731719099110844820098916811307001845061484572588700611433019941675710649537723840893198564867202923243440509981287076551097828866475896294964192325078333335649906695759510957646754540138983570054650109318916677427062866687730561666390197394583247041880433368279784694596836381559539585414765923825780650300196959608657024245007877100724975123451221727798341269747780367758568688994030481513470133558167987020923212492135445521055690183671218364411813895295785440042308647935388547154712430718138609844868358240633488123334408587626194744537412787486757153888187837787810555650771088269806265871053573152064464667054362982556927958730491072419445992831111557007405336307310882987333623910496903075579092183659077592496175946220606181507825293474522543253451055507881182972158017677604410852240133485723493681381044715499729820266983148093336126679056528972698376361739842420897438948091966229645622969951691565538142147133847811597934647615379361256044089163889589810616482860831691397926249351051262857389016419305248985884853130426000405757724286613984782228300636343460670534725577462960675787656468000947418545810521450975755559656727813704515852785351243324883141423765810025342291556845117728769724089371202244131744159123038914753867497437586363355100870548492274843947258595877503015009506070124643007378509325447917828194170789071289117077774362323461186590081758088557206663705397664775200584294534832193112553457323846999637095906847852256550908175800461717746647998475896266187664305050550867643992081089777719448510490348481556922844417468983166191363462469210900541240145058222756194158451570661936791230023330894618924463579958391464001906034171805973648810072106786430838487888509386462689052971533375521548407909001836356477427357623206568807340342838514365749766112635316208546055010784935836270339288145442187629220950306322195630071736498953404822246016570231025493626011821627909584789862973269381848517625797017284493698396923936222025365656729571846354484938867290370598123766997089062533858492)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2463368236023018708490403688946360989726508033613827,359572968685790736892893469039371952134,1948524571096235687780803357135921470893562524290771201651474842450768420816053573651620017336683175943,40242836246226749388602029670440968,366887292782708737477606301156369899562,2967429076082324603288062675563905038327851,2528774404272719611123321455041563656768151611088944,300738741180654621347898825092590840300603383863,2480461167440319339333392542460772729582513389936764,3021869602897763608088399082635996689440903,303082807224774321541270775560430264457,32453885830527166342785341260570781,7989550346710931461697806496,547040583443329916317234404111786147,4333295112513194257991554461672841355428,568949567130793450269223302164750555,34400957517845468795921689612591325,6106192650954706691718751085419825911500346727732819894496,359574915797112685091926811352596947169,68560481435372562509921805770990,536331471165347834514038716812337391,10725508188455698021739594429771629722443944330417991173148241928434,4331966777151479587148907549510984638709,108675291384770568528979530822147931337786813437939229359546621,7880733741073656192197304575,68560481435372562509921805771009,281811264752620426343080500552014209284,2967430405310508553880243159746167185711368,329668097495413062167505083074109415690,1892527067617583315990009849520397607383657868264163996543597857911102457446354399949441205780254662928,27941653058685646477376585685537391329108813039924769009430517224481595670,227086119949183062808325560196907311046901635624083460681573807446917047492892,93546855033405958197341037376230529233473721737501,5395006947398554677759440548431757324078984678694575677735,33184161522239918892531411247702313,271177359656683338692977124710313369898,763346332381255921648207972329059644401120571638522168,2480459036722784841422815459346353719246501298938179,85374812417503805733884641100555489375874628401213484415983944,20319920428833053422931494061055594399984873287947755856,1071210285219972808913142020647542134784311231317428114633961889729109902728624382026485741168104874123002153902419,699390463299599408900692166252088106855891535895241379936958030178,128267943948979000023161250338136532341749279511256679700379445691884675675688153749708623122249199822849876326,5040496584281934004780917666464718211929776507,759305289785853248341780945068968397727154906462199979375870332200638587261,36711271452651829259719205708138235427922303,34400789154372463027592885321343360,5896377020848002743073324551627368491931287455989877147772271844867850104840586,13560244974684843428190358614485260698858672764759021035918,22068222383337875112896821497045391,53792891032441080084193973050567869698041336168089747842369152879423634745221700112576480961397968971022850840028107830544220410348495937498905051430839104493635231983706553,1984609699233384982850196892322165374435189126145396660547505260460883308059503816047141770255887877896744965601439535234567183133562475235627253298193209115849290186159604187514956123656528369,21724300990340959824630432636530724335533582241529094097209226167685780622068944556879630618969718024551939623424581503263243656527365778108948991]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 129174411310687204003922241625164338613826562832231893991923602381367486890694150894880559229628210742720437914466064355079696511594454321986505438645788518428703673130541387647114735239154154056051762588914694516842137256854503038596214097409728551424530990978745155813489368564365034943169858592516552521450101953213535005915242242431139483435399812636889157196011559867513249482220744374900048559445656844305301745960536891206153228125649391818061251504816111089919259532387240774759601939118756891932582860660427475696129635844522872979829923409440615692607297623896416566996176228865970365250472265091700384404522700194241383621692611195577494251847311609462172827825572825597621465979079694232119233058133850287921924592981972118987050953016804176339864895068724848909636780873422752988839446579035645318477209926933283187779165313817867580941639951922331479922229990814889582934439342495503309079538182699141465548649342474492407454211634853263776761341630227758349360477294612184181163647244723629991205192806492940828420385315137546454125250628807471367926546952965626856171953047444968523151560486319389630903266899062623199086305765792633407543263139413015538073385891165329174473605730974381125593812807903657102513373898080514801222012099808538778090019015659235526589288476876797442848612319352212984638704099718211168176738346499372717006807527715620222960125280339374604546071161054948150931625461765874481606454072952067959713432194293908215504228748444166288617377315339906673812277423388898304864038993501405028606040389691631122537462026816150269796787340304618383448040972752616898592187520560802277443170433790260544627857166254212658629342657618119653949305747026854597493526105445284885211443318209813620974393085361686927969935521115199222765770826801738235590670835961970330863951119333934481642260008115235301383741697923534333965506843068854696903002574426162039887181763043646028445045376833626797790109056876601704660569255923475389847440154492802906392428864088825330187189247429370604720261669023306032126577222783637727525666965287728906319559903527819564869107700604685801460842819689690085841811230533422234214648643947194263909430563625488677386290327515992013697530088201258449526307603057698417890833336466102178560133490653471363947166732156060623599843328433389362378659476797119375648854234722484765100124527425950971125402078736532106760117130067793621226222856446355660096416154936423156186542662409525913513733302081521612894415976421047061201684281128870657815565190857304737175312963829795080454986454580507457976599937795453852581352623965690755916928874157147662325588492762571871121031355378741403517884388679097068743540462787513886684279909409140740096496169313089503181996461771766531557434100796751445517662124684777438931508566645473223094955716293684759416781616810408064172572967284980586965527414952554422679187796476005197439695550666386575298464649697820387607848289424426812016594667230683345394298406861037642)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [567164715066326928920753265366278760,80553924677041616943078183348073366783196692958853518541103723,1013375300061713848353521367917694954307407136849924847132499113038049789634545714311784903597578778726563693306505,29856974723800339592255804840256159,38432053344993552248673372393929582379541183,64551321932034152465048713405151,19509585732900467235971015551081553831384417058102026976,22068044119972070678404813124149999,9233602980593028737465075579219059800191214323,29856974723795912049418941108757478,362234832528289651517136359332399621096,2967419105412210899094883944179756536603626,4736712157835671195200899325692905661419,11390232969025131385377895551352029386284300594961274131999006761974,127005348322863281671009411033808807145076817663469341997250635048631141922690778663249417297531055777962370040,8775374647298792380124464482671432647565011856362715691350378843617341772090533051269103829757625367359695353924396031]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 691896428144731657486986961052463441584856930278487785279157050381828428263368767881824115515942722418577273487351885415127469164506689950802058555001120839448423413358661711710294063354071069085653747133189183097383293275071505097002983902726230222311284135560786439129777393966420035063096817164813277872611308558440641396504481594707907972262413512877235694563105842071352162764348253313447514027490268412993225640891380279890829247708857533090796271340643357079414158551546793262778387815772174729388131703382709443518726642196801878525485496224224307220497174144271467072397150628714316944607812814663056960523170727679682917074338959796360521731904373724547627154059396073512041511341510474239299417488513790118396857525015788049601520532628387265360439890861941169278183414651571730677572223888308865910020356210358259616093980153547341758074106175992638751646556428341995544104884160819644021347361897259350577010007231172587626064967780048535333935673646664530250831963310920604286423254723013374780325413899799064908944538149666064660816667320466932109090327760482027598852282240548446725432811166645945098895677463259897367889799814137840094038592321726912507777828867384289405218452349780887987890827842033671754475475948565757162260655938988300263585886293114021375250281889483329352564813436460438614048440718028502323096612279343579420987265662052926087411657610831474424343506024246139867761436264622768150073357344082819108751728783976141827656244001814332361185956797613169721072185953428390024126200890168558096374640397993566419228816076723137566577648989119686138803170844864963953946529022778048661910077597098279666829096473909147816990160939492961129900247997229328985023171207104386844048133713910471757566927935298690837632057967047881666281096108267920582202534096797994949185325030696303215478660934937158369700531792412461389489202254187644809039456508795072549731624123874193600074636892091150885888928345831313274194872267959501860006465229106210455613046088718615915098533049441518055213463208141827347141220269990112529711405832067999926501146488463119807308437776621644300587719298857152624125486083965462929273058560928556156487019519414571018350833707994004109562871406974060716619071282325420989577554585567969035926575240551523494712045916469793487481596475326836327721018870509945671288229040075134075869530140885306562826206186398252943451063261067840873539719519473863546468477456218837991099434644204684690656717657924289880128797996471395339973101108911582875350699377314437157826228164678032096508811815824123247977114785321650356296420684413340403662818165438097217896126543211098075387962327989797914920542976671508418168870104160542361188541026054544527599299982720639926069815015433768928239849606601759055425008144113307282111326877125351735050143316749785241388941362822753196445632)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [428057165493154186554480465496598508359310709054171670645469258738606261571280557422221456894117887721873862493384823680826228970761899164078594748742360093697072357494032016466,302790409756199321462746027752222383665691337882,120309333018770788968587458448642516192,4660840517936971705478263832781708600546,572682221904299898749389324118140131,2967430406040942752696154964602677319804133,312783712443921794754788862510266355367167960294,2221526136619016140598567471888444362073319,4481356459508333922265852250655828321515,15503582558943271688355640995337989153451755031769276474707949821731428748307899049491270663703987293889797,313854148213452319380735181063779210012899452179,1040549313843576693477308190036711271490244929126007028502288324824741676256966522380531543804244115073224528733693,120309333018770788673439553269289690622,364887933359519907732695522460077663743]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 226399531209044106339127588770781422217361150665013732599107441162080962429913635311191850771946386925394402874033157444910942544756318957299406676613047870599873665832519854974074715411521367200289112762452793508247994253672388216174112835581945636410314110494908107189878461097777428370394390144096240257971588287531941092949827568083328574523794413791919593460924708796759256091952326486116297321601971107401023051138663524944209109700690848813114366952099234320175260842881325223654166572726691771702201889408125980345823816429414964950056336570274329711907688530822109782576798045546027041884981342184403662346735332167038781387836180070709854246356152129834478773350876309799754287085207025481631460589009031686307282476855114759374554589584945445254714903584269814657402649952486584683703421667707084350209347929366127825074916607369347613334080112445147794120011150024302688168068971624702406395188974626233474445498793114854039026890972875889112624972088355248480300934256076574780964790933685994089544339231442908464608071844103404333775741859468977683774404322699056877846443943969461038086683658463384466562061252182948732387539809428049292287487275748911942544876437197705061130406963177163454238484827865323783125545949719278824539996729517689939478135566328215924426267627559946055624527649348218938944501353355394951065227790118838987257616810114625700273631216740192539268832976599267294943676299212961093946213897233420571214841125551340832137263944632967003430400458049532945532183032466130499046060392742888585410562289546316432786617283752807991752897571381558637355529489638430100101415506986614939515623812328717696496838127464768775584652258291755335385907546625137110522177795452906357092395283889739104377175186659336486034084616780246773683487856877173732307533224768018469328967600698595539851493774783670670069548286015847080778290335682592512214637124368712836623083553752623953925853376820199798327838439333656918486061225453706158424159808615462658080943030747849863011888890969617278250203476265178275883949700300104060631437546574264273432339877436117278560983425611020550617620748295478005980824950478356942476908949269359282022478983948165117786545032636397173902133104637911126549356787994996127560236605709239798418047814283359654423979675321016091910051079400291502849921568355080524621646908331602301216230356309992522885326744548505459771246830151480030091616736310229838423560244193618450668616215372744178505753775287670441292767698145051749460699731759990745836390616006509241431088118342863254722949713231412037309418510296453626470084225768554930373017059800916264528763765189999907118941924726832852646834576112363809734138455411925941471353028564828668342295611700055804238110349311753623064192987763757157287559234092221622847193645867305)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [14686197878267918539238226717287983,36711271452165051429231565509877110340167217,5387806432348279205700546340659,1892527067617583315990009849520397701746766631681886695986144660504111823657665396843453510971553851188,4391781955832158749420239879263330871094,300704163044333945338324763727164997040569689913,15505344662808425002337213592444710787069854570128622096277603410794490316184115698722635228356157359892290,36707047829397158407444506466638507261667139,15505295996479798580321896304270157419994475462108784722300892937398497694729883512608343505187968596944721,2967419105087613117273942953059006972077906,127005341597067202761442596350124830973933535680539885231380742045533689241777426921384620832164686640588105652,1843529093629017248731596114365402987204289263884644337254571330725155129195733868709166131087298111424,4686213866278728945304794052705752593529359689242725566807930971299104526721163025222708064278050770417885256407551253239790938111]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 9690947307748623645485930647587604524723565607771678973095734323592312760427836781580970274329222991003443089189397905440245582545617212556017258855000278160627004356960873476561853365049965451638597386098704663109193244473192041743772289634009171132105223353913513760263607207358306442090863664684905242709419216141206212136219103745215913013787203505418379290666251682637679702622212559599320190377839432613731762720328412414333159947327640485034916561447020153955395332861940547410513233973874080194349134059258146582148995398429399353979095598136873773487230062366155275848679230618598045419480703062743461928126694370414545521023924287411335597320166610128183422454907058866819703670756247486491892343758031587605764820822822473046068527374750082234878991055094357274175596956633527590079444622109508857247020312468637735047171332233682210176245708335471527008131040583102395223939959088116792068014358940583011762500217908184328849432977436678389622752064972121252761337385367147100056733620244051339257663632950470605412538408962878151423763779610748802773865478746920460899597945382664801969629020316779461708034741194874805497733381190095647673884961919090782782459511668540394224460345938724345749777671062271767316284856635686154510253906527028433907306773501479217552649159788421501731002026983466508629196051846028130734837933193341763410837572458484677792872082353260244733442675605478452630770972979459071005707361675735244618839663192159874885441434076974635489707413171696048267867447333281461128171071537363796032500767182792333675815232936924507084474241492138171652900524365234681248588061566532581086855544721818164213732161592347802477206281662319059638120886155344545848153171114356918645297726168734610946762212237052259724736652281165020062684199085037918106695552853765173184556160028353853121555714068303265462713396865524348647088610287836067898959168518498782510227221706807933393728507521442269357055191672251485364423691126034392761908047669537391023067870839479191374134168816186418277446355801965742053264529247991713573823909809834072864616633390989122863745906257154066017513474939264036828991798195798429910782525759032706137776255925644762351336108544860532987515407539073779782768617242121472633872139917426664753208100469925250593830789560318362979387208893678051538497161619386647382237909009357028913816520450498779817698191181513630689127677023238568245462318493477079385452991940556246972851558342165528833492938097089781758944833563833911687319639051660788680397889283449579192024088374991286660629116048729581196042874709538480043233944546375077088401841097135030688933226667676367883397025249012619732873215213987053993624170416428983860831002577929050583530031052347147094395242754202142947065249985886427557517389530057836392604532678)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [300704239262931756275883428421448925836013054036,8207177065542196180011821160,4516285765982884989921915054187,234826097466521146961941120605525928713085866383751089043198480769120093381932054153192874948274289,20317621486757531910645613948782853466052040712976967819,124546711080725846100995796350360997392233730960953512047458161099884255886220561272969140222863340946677934225,528804518406159715863413404949653650,3644650234838350151290476472467,32453915510862602248077800548444311,3367343201196612512266693290139,35498353562520027586880086553607694043949213,766338759793916995195297696270913834044454679795050654,44136821136728013373724545211705503,90989004122527888791344183013264885447252287531169,24309140885626566414948164072607541318466513058,8533844406189608695456704678,220641808556108853446036679698556487984037055462905870614636412984761594793470457950506986850330793,14802541633621589806684891992340852895472369916838245764383357052799142577143194570209352280289065035737258,10000216203717714525100978969502285309229188051453551419908443840431194043436463166182777500192103081399396523,1782891125037834843280741829128998537032148592157745678190397944822316556456445688640075863065974909100,10165348104068999673936958073964035568966540730673667660817550236867052490514834072363818836016032130831329453,10000222929788000843755838596498367491252413847429653671658888650979773802384192379801339174639244921712781486,9926830974076318555384292327848700709146923767776268675699285808119392270349360865943098580939720899743033519,10055266896571762560034498297985617577831531407169692418628590783125059951410316015195019619913887938190092464,220641808556108853446036679588061146568720158264463109280486456668859758376478257947326262687148209,10128652126213158529751184939639202177913795690846975162837748815436861724497418315434698539166270119846455476,1923695390498705664420265046249579472345337506454188160333196341181172369647469598834773193131426949302,1782344312356639090299648703572440001057176359807023602710876557582114299706426593140119001336043907255,1782891125037834843280741829129219406398514652164746905819983000233716787956226437120924879630299670712,11317879981691822385942015771280406163567062196845511435689706760383,29856974723800044570451415052888256,4736712157835671195938823138435496552649,34401264547526950503678560564979914,1022704966094778651087426829456695353409024273985833961401480847750875536881281502964711795114,4199373111055454801342875609516,28200850898289431869833372581946236685406836659021792572233294345218874733569447787386456091054,4605853704214400821762163497897229359815946504157691972190574523796231429086661750904408824843972271971346866,121294807778161807121407943665754026476534675048455411954191614478622370193989523998443169026032602961942784437,1311151127527080117860891938087801555586983393466526134,1782891125037834843280741829128888082094450568296985577390372574838963620672994987270023002639556520376,314022468434757270052756729778776675936976828653950763632526338785824456819631120158970989265849928396054532945193423,1038482426398829167847888,362235157135993127840170233060392806866,2693853041988778158984962550227,40242687682545539815369272567704020,32453885799094652310978001356728789,1377628529735974857917716623284116271835606,108675291384770568528979530157371674168499663622644121209088471,126764632968600562136,69017936546041208619382311561689,362234994638950804198923845641690589659,359576538647371299865823578582244829661,2967429076082324593615475382930757362559455,4333295842650173814526793290686203537888,4199373110760162767775937898978,4736722380605915902956699162668294384100,20771574463036098654976681659607526,122303256003417948548090835301592476136,35487470508466857282481726778534444700641771,40323728127613983951363633636977132,29031961576633902193030898422817262975115835763637494562492839648555462303872889163509282220525,570896698239230686653231712162654702,1929936778037278791424602030995126867668464719278910752521038232074102070087255040334490800693969005043,4571769439691065910622448474284546992628,294816733639495939345880299153454550860699904510,38317703971679532379014017311947087225661951]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 240051478642249075734264151808572250650939927017242291775745780705510467466158416798711106185770914517491224298051955415084773913971040067865931171859773054745077830747847801478804576452612338673730065198919268266312705821880593124987287313750477586946639647898367601121395544443991230665953491018307088872940763310066122858755318492457279595393124425332940101266435137383110298043649736393956092014105778192823262392362189604198772710521263850619206793236560565502246032381207276856724585541342923407880148335994253014872814531427549916247221145720581924725676283596644461178370982596977609151916001417640876623997602423571236598150117304766929303918824085962687968885139622887974000654798117578637252944212284332467238880012840379752206543753420603657374391004207058666399996170258566383430785390316961148846932431192764992096037477751034483071034589883391699470327860172750114591957977896431215734891681065788515815590103328077744474311194045777935669177045805091306932032621978032147510893245618656790114026614302658876088754783195527585086712108939284127348060413584451673121659987819939898043216978147547821927344448273207151016409382156623497835720273291067435586871718010593656249505730443022297179926408427983789460026341816962112121973503455685679399405873749978617021304202914287046809817064841819190139126700362892627859566929630197939287932242959299424311774898647906023971029153962109228602467553672382789910784723241718907073366886392084943352735142581224208842868620294608607611259961119990635668970455749794695452433862080006871401222838479541604424748506365958238817777044337846885324728180544545489205701549661849719991810542992669715663591002411689909952235696097026952498170222503431635008565472281933872574023271766328424904141544419050736356720112911974577171639489123112858245731222945052141133640777819507592701959889148518964505952331159486728231754843592928605902434692993137853845553506809014329365498768245737289625205930818075713752912067940691523290819185466186322411728505845205705004665696155830597836064234577999077563517888287899868926618491877737006645832703793636337093711438391130688193399991773986715052293644148072756691568078109628670695729209285096857303545776064235418292963232280465013518464610196986096249976385526187692465606349586363077509963077918807774158746113924773590865534278235970717330781966977547871024227004672581137162374870369318155467713968692282014009819146862551187045502517144234142784485617983623467402354049301004078709028159602501965929378205267409223497152829580265494178655364599674257684916516398727643749402026058669417099903042352790852940321995250609746755226708382451131695353914967162227325994461252254816691689924303328985596678181806317915526135473899702415446913368621622948415593303233578918884888276660257541530069331839128180110050789929105425481376182934251604191916690339512271668796946798357271548191657985583174091409665180994954154914320022325524755676939768234114588291337102253353613700141039335905962848222235491165191573021377374999459860989745508684679324609581842278621791295463972220418325670043905989787520110903878625024008)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [15758912638765152093878301954372201304317943793708663367967646910017526083270373066364442162025999622056450,217571327191972545202593835885267172458427973179303758309027120074279794164556771407617398575049220,121280769051555984268455521707599109472005803887812288530825706558459085138713128992919672299133536346524723722,8378003157813502621671429188784995399916118345641188933897823668903805742649610836065017649015307,1256565432930229941233481072042256313684115644671941800514090852884606801825602624061620683210397833079317,290802583170207788659885270475169223009342958103,1057562725078451573640943431423785517950746063583015712571934647486180850543556588752289057153714610181325256239640,1057562725062773086839097187790565222885463251219839910404194479537031014810957128024901767513076626930602296322585,40242687682545539761317280946235932,362234426345247027546482342635132529182,1057562725096369531578365865108245056195293617807988876549811843765380763351266923721730344716761630127498113165855,2967427747260402916223941404964564476471841,329669233399483757972621903179025918511,2967430405716394486055687212578685037161009,136260555765832144891215490702471572018,9144301998477233014609364077439847851946158643,8832080672674216534359837585255741230600628789,1856107287260203313560559116121158589107020585479590492568846783212958113321656390884534536732481268280,1905103759289161199631071111248636994218010490426333673681289309810654879398169501227222687287747914298,10165348104068999673934470972033243234291928819300004459122367339072414733873417471563093811833222929760496187,81921771174454423420241331450012770578710324081269458610929235017349654492343561614759500884843280585753614199356,84176372053917303319015232822930534124990979328221445686808234350020575156453585720484651923292658540664271776317,232556611240855179999396410042612936509223499786150370312813454177330880701510690176182194865809982,1238647474992807507549021533797708538603259383396023406322703347212081988420674227046203898063449814575680,1220729517055385073864561995553161205234169316716187407955691027269186131886720048935526643318052119226945,1022704966094778638421783402950031854044914569799984829299125686708057143450292432197650590276,15205169654215291620354217849202172641589069737422724659012770087438833370945600470237796178219793121389125,671103149589584478205790650701082329542394616515287150382978527040519975842769770462963161292741210498490737941916230,15203455942471416760374674153141958723133143875462251672804748910047766443794810994895393614846719248411209,60190521625808869078453541940763335196336376600781659729081268680246340178,40242836246231324685605836648917588,329669314529127012267150834990901013082,372202663164069242732033835730715388507,329669314529127012267150881179784620636,35498362203394485628873694475347246209673835,1236407730250629703338767692827051047108617638042573907637138620155716814376885464280575293939813875559021,362233777308130038105880238570134940271,40891873370475058345429379814435441,15758912638932026081059623054559312375112440052661999658776760407669638708881483982441054704996543535098482,8776623130278302407740299847505410430348058423920204594995342218864533822633378029837958154404671188925389306169764470,35498353562520027586880086589658481832340089,37731153544924371698782227111091766568029572563222969074501971094347416532620195092858768576638043618170607086204,22068222383337875347116988274518657,19784816082737261471950353002553982085513922167181519494,562243742636088842331202325371370375587014721121589653929628070192130150597866112648601529219266184850057,69691375925493147428529279969934,38313239094111395236626066630860337257163408,8378084639252556001114879926612531775042560455262038212102367208803213587798736900784037369588369,1022712923448827228546632964130328086091424547081664737464168946220904286851033353220564036242,40242836246230733957379544970734228,1022704966094778638421783510793113951037957166575147145594009164812278922883685043480515685014,15758912638531512204592919838716599971750386487167450311542217410068212725694940641896536492597767242361499,568964071288992016605634679035788688682567530073731030794960279459198116054448910991886667419124909583004,68632835492390267326272609870025794610875979275056689645302106308777575008199497993243683249052560030,32453598578868994207128212440459936,1855890617977467866256674090958938695168050719153464977694352104915789186829352520536355821481120344737,306806014112479769489648937331233336475817388707,4331966614783260394419316114584426883748,3644650234838800511252675734182,32454242362093741034879657877711527,281815159054498534754738261753352333992,1022708944862935950253495721072342911524703743432458358682429422509089141575057252953559771818,271180036964455537027206124799605353132,1112346484993435894635581817478325899744409960052172311273898649704312209316596268559637785261,1234568643573505059811688558782888589407498063672128486312067076665575087302396470930641627822,1307901938721546558917352603565626203205350925844102191334968132842332814093876592353243933359,1340494514342898336297647734580176253782174420142757171345146380032002914890089979652178291376,1389383377774926002368090431102001329647409661590739641360413750816508066084410060600579828401,1503457392449657223199123389652926506666291891636032071396037615980353418871156916146850081458,40891873368057206742228918752422579,368963764171054698768682452689738978364568194161958531158928703132111487861038710271796042522097534214269731975184614717657295548,1843313926309965547691532203154447962548613685933358144872217046711262120981999669847551994782302710462,35537247881445889757286355971549887,1807224289351045850939385916405571619788942699316091000983878708923167732597174869168362036040590011076,149014833624924935774482665472245805054880279099100835196414030803343331721019223054414301595011492551,562238001002734475312764002517245022116004090076935875100251692250529217857087063575521383635042860903116,368880972378460000182699468181652744911,109478809488669219427327286965893471781345343704714882217061074,612000140148179729368214355342492614217599777718919355796768394503679510501177927669150419079673367413243118398581478,226549147702327620392660411494011071186903393317022283014658528909655249266547700122659271609527028,15100427684331237766689092575934192581223434269102735723809145314147130847291635313103309656005954775395096,562243742636088842331202325371370375587009780389116681205433025826599905687761496857848411349969981778728,996467079677526580929101913581822694665161,1905377165678647939553645340097469393410504712470457506178130512352489013279174825477776270273858874315,15608849740805599322485571205918514205116241178982501772438243564579212874182510519842040998260466300070862,271182389694265044307278292403639561167,124546711080725846100989330662538928574004662010485206322556123433726174592960209779775536812724977735068396498,4605853704214400821762162708621271221174305505910258688797314427748625078736107593892974636737192569075772373,226549147702327620392660411715109597099634180756504582227953607170612664776097144649460190074219484,226549147702327620392660411494011071186903393317022283014658528909655259191829122150845140225338336,226549147702327620392661317003374412924305050998561525380828154277674326421360812207437577380277221,65474081366856689220311792263696557102818093256511133889572096926839196615164556264241053841973667033393550176995315089191108829789109889013455142366207]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1650576975740570757356322204845335708077036064699620315330235579661576694831181189607671614590036991108195156384770310036888436988471269695794961084381606728721369007206984025997188486161538725561865413783545408628470940111754291724463082341155851594730299314370439034687840694505606517075113586622339940758473869184561864417129515302832991817934928943116846361925959073698642831901088743968732745524325190098939849660601797016431428211314450369384370201917260461400396213243348999257410183598947117687446552741899488664724517577190243945616775354465025646012945374232752638144670621244861093741478948157860976194689875638829634267590045972497140210273135688749394938022016031144059365109434000782141822303110450993972778844733283607100978651500809556190426309346076696358248251581615178947094595349335082140879324869542225604957015116524700133580520666702974542371781279253184584755317970483104262231596877668857541348858344700927362085828873138607697869069679907339709788313403968815089954530427445218814344960570135642327517821635260645197328546584503743147201555479560438289878668615131654611280866916394764319523702589598372192522218630272869566377808516443848832217524698336316534064917745101495889064628166376977193932909385758594158965615467951704811883353496968047630941074341057725846482947146988543612960370198157958318370420597997180002263361372211693079715116983058133478902448634625926346021715786755952887479641405905605743776332054589528554401872867399354239425766119879788801246556743043521024741442547265359224092540863531053972941293589331256463252241553421287479616507752533670059245722802308588670953677924926519502629908218852592306843384401859276365086615718747432295112094965679836744314985109195732260586970907939422939874213900876080555306597904468175343596752671578981178560269974229596530887742130109254355016806503714996857330906506229353206349533185100811801244685101632088921760712868495564496008809235163023348683557752151709573303182976528295628810378300817829799144663166272487805237914183003913086390437275938222867144331101583298068033041271458178688733193437523377068643505688285537453043890660956106713494960751237797638974955169156077622180276198568677834137907177043166236278244528630697044716909442445421393769257632450402721477846912762613872639382035565049740575163229811203842139512475403147737144790171460221226632280008630366155594289567867695158860908601692638499091840291973936060490595994791697934982369878853985514224020234757913561449196156224146264547399570471579560439391088369677573011916843115201083214400221337076748362747240651180646073576680064159912190718714496395491329786206946776743623429120720059745267173394502292967179317070460137923586325509068310819221157696791222118166047898673801091727704667665633018803058310368127268731332447821528115976108355548608978657507677463488575097036775306967671409182233158173149015561919946709861617921034711640373897918844351161568706551822627371393803502125934318074105484287618858842634991841623902341024995506212127538474368429239243616763940132278846313089423629908397234612356276531615640699122364483175672039636853105347253758648152729347515502535103819545314988808279207230273068655977630514701707571394270567174802486552512996057)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [68633002366377448647372796981096589107135535188534302657642950828227597993687538952150776286424444042,362234832399535420818180432880251022571,1923695390445741235912221659999584957489060850410739133565049027333278520637727501694027505779775483122,37731153544924371531875636909025453843858806371050192356977035778862827936912522341612842341094886127060922772723,37731153544924371531875636909025453843858916852942903547349860882117505953776439400646057497494913668229122600180,37731153544924371531875636909025453848384143604479537853683697180227982763679787069428654063034537321144518814965,562238001002734475312764002517245022183420411790385650725457143493139690276803855944297184882385483836662,14806495090107642470874993123260988897515767547020833448064009248872834982569070494812259500510094754426105,121294906326930462944793208193214367869248799430662099424416540127035266791391667880642188809462327729748815100,1220729517055385073864561995549542371161678542072717747647501046523876110727925490671745261331767034490109,1240887219734985311759578976071944161168104662289411424623931638193364422845536059801520328666821874003201,1220729517289033111791354951590099786043543082700931342294904042151635250108916834912504900603970335124740,1254325688421700174949716585798626450215367765159451085318403878666092128176619249093218063003044441861382,1220730338108886817768528018826377937662948305135167776437647167469831128582947577927828306332229761608968,1211771359140175600926298249704104160550461723146229178298047211065975961098226934146304796359143333145866,24755193895236041968161772894703365289791040785,151202084349707947698855167699363426420233448529994047632839801409753284720218598977637814772034546962,28669369172846363669675115090280393662448674389564957909879606648570382432515015229808637488403,149014833624924935774482665472466660937977577140298747384006895617821767208128675424179502370173070614,121294807778161807121407943665754020143602318122983200259794609958935360549956212003718314779250645536849636631,4605853704214400821762162708621271221174224626070256942623820803686434771153137119505946651501359007189282072,4605853704214400821762162708621271221726580029842689126705599285346327397637236543581163597705365755124624665,10000216209732987880323031941849549674655526197546264963513939236652256276893976621489996283076193625481260315,562238001002734475312764002517245022116017254113443550456776270510541542536377359814047922093857416785181,4605853704214400821762162708621271221174413345696927781814935857072694202782580548120212448521844805379140894,38332820853852205816986905490573324699337991779035205142060903450088502658957454143695564594735940769421442788639,37731153544924371531875636909025453843858806398041406021270973430398039755790518123514848880467072385252237356320,153389335074490959623227669926701903668683916002085172256858436830641673206527427270626528724219178273,4605853704214400821762163497867584775609344287365680445971608858611864122315811681453741751601358854340848930,1057562725069490680527385201549943197955243276228394918233247237681976837733653977037041949521383549488128453618980,4605853704214400821762162708621271221726580029842890092100709381612730861362611837445523840996893138813562152,45039521993536950533286432213102902632393578351850247507192410045519885061493114872120300005360642787998742660992613073661225,896850407331178245548442100148695351711725145291878642846058523946,27292332852844251075357756340726608827506795046650305801101141301488836928124647054728920935723,4912437461100192498391180553518,1676260544810931056515026775153643837512777406735625527,68633002366377448647372796981096589107135535188543283585293552207454082129550723384397155437924953402,3383869918927613837934460902045028918842515868787647164735275605536062,368879349547960068857082329375143505216,37731153544924371531875636909025453848384143604472955634489020238022323509176831584588803736002956358633207737665,68632568481779110755967474698482982592884184446528155648812432070302095452397372426116241873703120195,271182714410914497495021633079165594953,129097012340865387936006378289515701873434948292187977384608244793228723722027442747916693473106305521071271247,5588652540107608194339598943647337030973786363324029763363213170857197438073995716537919148160766201482716230016183676244,562238001002734475312764024752042683447260593582707582008731678603451154052342177091210670090041516207445,309093609840020451589125217558736517888900388490582746551317322022936733015096331145950486427200172322923363193433431,4287253527948847732894581495594015949380275615531537774809307548621780563315854903757201169009422424275989159285132209503,22481536029108124047941974923106342922111069540,27292332852844251075357756340726608827506795046650305801101141301488836928124647054728920935781,1272184572344690469675378224019603090964788792313425255,217638076786845073642668680313598454227557201191131064232226311623817939020562070223542989269085544,217638076786845073642668680313584970958795235387815622240035714702021926351683810778956458455313769,28392332280064873561942606476656718232545674688026390579793091547458186575747201437767695445356,523346377923425405530244177335230832653283650179992416953456605745368638303200008155289794322758271326446259326266750,766338759660074409054001255915629131189409929249598849,562238001002734475312764002517245022116004090076935934964820258961643650398231399987504434803894946737542,11630811632073863895650214910701828975330013578106331900208665121464810273984117211577084415810763782967139983693542932922761333440621964,45036969989621615127428860047227652825267020834861636121439570456389860024684106056554712632877200554821574286246973888638351,21156323113379946501125606187509892091499568816112427680520383470651703659642371424628926946588435139681912225975182502768018,116206072753179756908895132065591925999399545922222696429475492331376948756556900512733001809609731475,37731153544924371531883794005052774475070033015697593848350967514840536597284683931955819320537333529755594632600,173312599025492747410336584594380706195712458699803994589739929418152946520326355118999674630511896096424366865774254595565006252,8378084639252556001114879926612531775042560455262038212102367208803213587798736900784037369589166,14603204351567765231945279621955043079455242952901078144480642735680785393067254625601124514160390426439088,562238001002734475312824844326185913670251433549727574663860465189687406681146876992940359678048675671473,528966777667262268247206356217605555,8377999082248426746761669142850430870669442055272082637090427413985880553248346374281110791237044,8377999082248487492218019752825079639396745493018045992959485268718377863441196869352563010547125,1831284047323658982107483440905301045039171254063445476471875308376007379486403102269822672308675915190,529029348137634969220248439609634231,8377999082248851742635312077025877038504274902813041711850749927246090276696642185686377058905528,35498359544208228207994370729065984387395002,121294810017906549299212154223196300712046771502388208975883025335489764722402859446973326674704402013973753275,4605853704214400821762661124623774175191727446557474180134858885957301280731429413394983881965456817121242562,4605853704214400821762162708621271221174305507556567254615000406414968415132856454153112566306056570165898691,14603204351567765231945279629370259919129312123893354426638570709690582770444262218224144583657484896546245,1393962082374574712287889921390534571699659,21156323123229395811400474243942636136494234423089261966031374782257671940795669796727829326045468076053416638485285732199888,184167405105737848784637013284394341128216672742867,562240188353661069936825220055251309452300959136670906190205439332108694193022250680240570408192840936916,2582558975003551653181561364429587233821284511053722814974434861720867340114585529438773098476261054387681653685517135331,122913740066140915184722426306582164257505940141417740475512732348124689653382471870194283460177757127005285860,37731153544924371531883794005659858503890573485166242655644255787781788574857081635746767168758884131578344222184,4605853704214400821763158447867596466894785027180562210079756925981221135388140790836474906509272530458619369,173312599025492747410336568913159607250648782557618198110349400653213197923831649679452360432090978038284863123346268715523091963,581403727969257398910983298640515678273688642855511433338990598992489098652724274461917397534294434680154051764180955066117631]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 12300909261301896509921177970354758979131918953428874026142404287036750208160155630866660322767119463625887332255888450618653481669558146246358590258867552361966676253074361214008792951366997124683941457806055211087634227592585481544487758408821391946987574799726736025485473474267652574442100061637759541287645586077293841816160428447934104712935830365877773353006418392514808125798812849765342657005520768338135754319793458879631258505087398882575095802117896655890392561577039038025640667111506024138962599976273240737869312097142730736541153317955433503651045355814234385983103028751595948211320928648583771235313449723398711401841377015480274794246818283262721924511837186855889759991467242783292174574975157263909795173517578642510652427932043951570541271794369640895485464173445045540597744279344067623564590371327182833106766639711453983602283325649732420787246115538361126140146179509343129057842089023240331113876572064891255752371004714016686711260847615764925326686296781711410842118537874005365507832103946419263968113346705137608305377413621078708569999748497303675335487552387208577970614874705110355519055217181503898969011429820113758983952618551152452120485334885663569601948481003348089201404347443298595483329469276524225301516120551689211575426245437735627174531310894557217839127142833672957071764302141656722903422478166411481551469758306836050237686093218611192605122341964835453182099817570236081406068571033859236981289151791256418310462372045847553630043175744343781530184479991739542665357801279044296791998141360176334479218319088797682997718398149267717968177152774677239981455316939955106713943777039677564232869415178450435882022933962652109886800334768725984700431567148696136534524071816601179711748230554896542914499159194954338116892662206146503331350958048590698099339806346852610949393109907362952912637789340781510507003947940972800145998665807260942064521318077434378059924220830263042386119565683015099261037426656989284757852826732073277584266099236667173833164617266819879310797808605390184302809565210508603505810613156967070220428545347689873173631349242312236070321775280314285999546630200376716363405651228049954937540788520544185984157990316826527923720165113468829484800625430836057877136886906824155455383412538265970172447235797520237072082541574586334989372182596648323271554769784764890616168303356077532956786008883253928176174233203481002611297085425831033039605318334634817452436972021774765555485026909603309911374687788857876739610033016378238764192605132635061386577600238175810722366148624681303000107606298686870487589435246296097900168514439160865776316546325063649575413516997572942487526852037517405436620087378852602628431402365232480919448554362719492736568060360085600677560137956220483751575240061564382526838801924378716136988171468758780146708669901343522326452102365734537026218326906353817529660592474016344292770148706792830996032042097238602270971455601176175410572788514478463914837694330715149348040414101430680337326360796284020193841374624811437246730341380354078488040758390932125224420399367833180878733990257782802584145526570589467072611391702371707361356848360756218657803482111169884)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [523346377923443326769224573162281867191800868693221993747088060204656579480102020903839802702186295966432833524837959,234826097466521146961941120605418085630988873341154313880882185885641989160152620760581592083181336,4715995398491629457312055453613024899043027298179521285983258601723833627239575584948226172083465612022624152,8377999082248426605951249747421598646359800966776052865112661243575056179281927735823786376802301,4605853704214400821762162708621271221174305505910258688797314427748625080065578978593134329686086996371550207]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2318853665635780675268992768734016441189884440383611223153273620215489420822017814569501634305220713525880341602981101840861445589057115566516101330669303250566402582872733563019870248289180663264294389158947502469384266286114748837382846353413193126323446550565988851296981842279440624407753095420041104069613792521451355520363247195081521604621039395041680116126410397682206953098572957075176516548326552866020925974090998694261827983463321427350523589841857132223206398076378978532424610672704619452865690896647563474481704774529471106655453306644089782650826293045796144214798809103742564184317810619994555736979899274301557345049884668067342255114900358071447072669168290650447049479113766371502877553226567649512788343106107788883406280554271173108136520439948650103496989836434395715776910887073153113541904327335216084873800652743891159467369842176109552783205093883370737641675787782680720765766384830922814155850731231177474722656396563042317024117503915591380057160129475734376347411090004252016986427546425165560778437679479305980125633945377865642721211366402074440151156405675492626702119930378388969799409443912344718846158752025473531992951735531165972334215759482752747634862725875489692264110897163541426489445372823638818452882763702930074920700314637960359681600913255206985576554103858537383319757208323395731324883494702774364257726579004557747611526101769726008297462840095623435942148302160557815234456671582878793147071678207663250459220422338712408541227593418461954040411734859443723592883687112973339387020423619316331384646178678420679133678928345413632002997771789204378819406682854101008905344471550781594527482082509086116710843802038158521204768854935305418223639822885799901632649808321014091353121139575289739139404953180209852713263888382482807196271984333323381279243833327524519294306735840256649587407808689294486683850439773491289906603733766925885401586726039875774876837226966985593061879204849188142559040151182128635708287366838866321908884758041310499059895553771087783924716039478666478809500818217569484906938000849490941483352791303701381550412627571041834483956917536530738385391955691869104309007641667998028744443330149246291852439008905637191877392546625078640520964706453470308694750314670936810722822360797204928368570948983381172096458533625940270573249896947938764580248442403842632752548092235378649534798482673172388792051311357414962677835063193190841065988296236400779670413825576932821694128192023415172980505317957391779662782116314121070244489275726921256796159213904741594250725314383297019566668855913406246421220353764076160775405379646065909413140377288189408104970428315666395030132900875263782216407008711307689920850017094759680229412325977684571042156042840306529575723519205076202981063787258292587842272271585052526496161631199721441470914191358504088052347519300716265215566332486158783590678471451758212049)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [124841914806491533010471606805423810308217110571118426565964356820019645814426983502819660]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 333 s16 12288 (Replay.Compact.unpack 333 12288 3740961322062527025806543334465611484505808726501770814158752288076427351237523253905460274476133664306186385254375927240250558574541268143381836560112118130851828537484162788666027287453228227052575538802346190817445535383554536392278196818147621547205490748827208824053457481916151935895718560277892074299682477514571001333806502168383068573744459435245557917082970366258710279834435976449255057982899582359501675951110883848396702172244910004098986172416657014899079634872687440226466465117265261457021566282509650793039966535259113497178103914730067523935595530818775908232703051126219882483622081350945402077495908191095205879414364754085780070802291060290946667182276808595645361432742162307110560324925744213510073167120214591571185793178801972587364500313823373274529691813433449434051803855061191082993250877108241912174701000506722388091005735062255725428701364716814587545496950401312073437366321369771859656548193796431369997650609481531403968353964703600144676835903725544978882757738181065297337592462257901673946689148167147204518061936639306973579238352456189645230535741596047027713726901327575737568031779608705549523468463330561966762875196660508706174908016435810767298356957810842074066776664449738127712326070487006490771099370771332316819970062021528826906412937008234697281930113589218257031491649792776328288621254230174367919084668105475691626140267392295229832191413354103581845484716578031129078201064746468110742135374300375810795935735453089991962148155825344354089828482901001949832140715438754875717422476951480730858927870867373007299511147825941320956539112856794723064994945862315125140268213861427946072660533699486780939520986081111134880910939411761078110067459331005747734192744424797601379355345159675508248348852169996712860059336960452657628608199381188803698424702453519937451371140023686432417038326)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503031305702533362844684973684949292871784730446945197517519779518218824 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12620
  rw [show get s17 12620 = 3618503031305702533362844684973684949292871784730446945197517519779518218824 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503031305702533362844684973684949292871784730446945197517519779518218824)
    (b1 : f 1 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b28 : f 28 = true)
    (b29 : f 29 = true)
    (b32 : f 32 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503031305702533362844684973684949292871784730446945197517519779518218824 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503031305702533362844684973684949292871784730446945197517519779518218824 : Nat).testBit z.val → z.val=3 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=45 ∨ z.val=53 ∨ z.val=57 ∨ z.val=59 ∨ z.val=65 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b22,b26,b28,b29,b32,b49,b51,b61,b65,b76,b77,b86,b90,b102,b112,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have b32 : plus l z d 32 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j8.mpr trivial)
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
