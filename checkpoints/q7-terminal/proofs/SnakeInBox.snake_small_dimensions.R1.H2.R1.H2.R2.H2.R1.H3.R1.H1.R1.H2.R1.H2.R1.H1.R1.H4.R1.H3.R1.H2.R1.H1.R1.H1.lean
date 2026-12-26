import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4522433)) (.fork (leaf 46734412128261) (leaf 4440547))) (.fork (.fork (leaf 4489617) (leaf 39729766433)) (.fork (leaf 138003676356763) (leaf 466329117457)))) (.fork (.fork (.fork (leaf 131404458746023) (leaf 66526426882121)) (.fork (leaf 4407807) (leaf 70926889590849))) (.fork (.fork (leaf 16084282273381965851) (leaf 128108474212521)) (.fork (leaf 56007327) (leaf 136902151184565))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 15 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 23 47 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 44562194537)) (.fork (leaf 68723570810925) (leaf 442166977231))) (.fork (.fork (leaf 56628540203047) (leaf 1030024147065341137164166103072)) (.fork (leaf 57842559) (leaf 141304224768221)))) (.fork (.fork (.fork (leaf 70927023824959) (leaf 62129454243881)) (.fork (leaf 52615184480) (leaf 56630687883271))) (.fork (.fork (leaf 55597677) (leaf 42548682827)) (.fork (leaf 713101823203087120943374598160) (leaf 68727329300533))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 7 14 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [43, 51, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 5 (by decide)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 97318524526761)) (.fork (leaf 139104396091565) (leaf 86322065858587))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1188499817268455153417691201632)) (.fork (leaf 4456847) (leaf 54516201)))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 72018749857795)) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (.fork (leaf 121510599237829) (leaf 125908377247941)) (.fork (leaf 65427854876711) (leaf 51004375112))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (missingC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 1000319630567095617528907464724)) (.fork (leaf 4473269) (leaf 41206341687))) (.fork (.fork (leaf 434381398715) (leaf 114912724033677)) (.fork (leaf 21441080778755) (leaf 141304358904001)))) (.fork (.fork (.fork (leaf 4522455) (leaf 59930162339885)) (.fork (leaf 56318661) (leaf 103915996946589))) (.fork (.fork (leaf 689) (leaf 113811198713999)) (.fork (leaf 124806583574659) (leaf 475457037097))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 96211495673895)) (.fork (leaf 54225993848) (leaf 55794309))) (.fork (.fork (leaf 4407735) (leaf 53332555800657)) (.fork (leaf 43219853397) (leaf 1183547452574598831010953281630)))) (.fork (.fork (.fork (leaf 440421933773) (leaf 66528440279127)) (.fork (leaf 106113677893777) (leaf 1074605100974805312646807699506))) (.fork (.fork (leaf 68725987057693) (leaf 38118957065)) (.fork (leaf 4538825) (leaf 120409073868827))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 46732801187861)) (.fork (leaf 106115691389089) (leaf 125909316427875))) (.fork (.fork (leaf 54860307) (leaf 95119231787051)) (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936)))) (.fork (.fork (.fork (leaf 58384713) (leaf 4440491)) (.fork (leaf 139105066770555) (leaf 4407763))) (.fork (.fork (leaf 124807926014083) (leaf 130307766132963)) (.fork (leaf 85222285795459) (leaf 452503003883))))) :=
  ⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 601) (leaf 109412615250051)) (.fork (leaf 52828443) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 4506095) (leaf 467537224469)) (.fork (leaf 70926621089857) (leaf 85218258280467)))) (.fork (.fork (.fork (leaf 673) (leaf 69823350956079)) (.fork (leaf 54139323) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 140204444672183) (leaf 4506029)) (.fork (leaf 4424189) (leaf 4538837))))) :=
  ⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩,⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 455724622579)) (.fork (leaf 1084509830362490931464203583542) (leaf 42817151055))) (.fork (.fork (leaf 35737953542185) (leaf 53598585)) (.fork (leaf 4506097) (leaf 470893077275)))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 67626072629275)) (.fork (leaf 107213323526147) (leaf 141304358510783))) (.fork (.fork (leaf 4563499) (leaf 54696447)) (.fork (leaf 132505178579145) (.fork (leaf 58384681) (leaf 97318390046765)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(monoC true 5 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 1158785629363652716748094996564)) (.fork (leaf 51809779796) (leaf 56630687899719))) (.fork (.fork (leaf 4588005) (leaf 55450203)) (.fork (leaf 42334217805837) (leaf 42145980485)))) (.fork (.fork (.fork (leaf 435992208065) (leaf 114912723574861)) (.fork (leaf 57285435) (leaf 141304224686273))) (.fork (.fork (leaf 62125695672337) (leaf 56367819)) (.fork (leaf 124801751244899) (leaf 54352341))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 62127843418129) (leaf 100616656707719)) (.fork (leaf 476933612333) (leaf 48934106603593))) (.fork (.fork (leaf 140204578889951) (leaf 96214717030447)) (.fork (leaf 70927023808577) (leaf 106115288719541)))) (.fork (.fork (.fork (leaf 43756789853) (leaf 94018647187587)) (.fork (leaf 25841275035655) (leaf 139104664330421))) (.fork (.fork (leaf 123708011454609) (leaf 4571523)) (.fork (leaf 4440523) (leaf 4538779))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946)) (.fork (leaf 55530505183301) (leaf 129207851573347))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 137996964618299)) (.fork (leaf 4342099) (leaf 4424185)))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 58384741)) (.fork (leaf 4571561) (leaf 841863304062557166928214507540))) (.fork (.fork (leaf 139105067229307) (leaf 4571585)) (.fork (leaf 49796268086) (leaf 4506083))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 49 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 55220799)) (.fork (leaf 134702591025205) (leaf 40132468775))) (.fork (.fork (leaf 138003407790235) (leaf 112706183635021)) (.fork (leaf 4407791) (leaf 1020129090227928585098253926428)))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 70926889525313)) (.fork (leaf 15940131898786537499) (leaf 136901614280873))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 44964896879)) (.fork (leaf 44535523156041) (.fork (leaf 4440533) (leaf 69827243728991)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 18 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 66527500754985) (leaf 55614063)) (.fork (leaf 31339772813353) (leaf 140202833862871))) (.fork (.fork (leaf 53565813) (leaf 4227361)) (.fork (leaf 1138976170883397857448144502860) (leaf 4424177)))) (.fork (.fork (.fork (leaf 57465681) (leaf 22541129293831)) (.fork (leaf 132503030849709) (leaf 67626206978075))) (.fork (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524)) (.fork (leaf 16480603444543774819) (leaf 130307497500845))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 120407060602907) (leaf 56548065)) (.fork (leaf 792339658304644129070137147440) (leaf 4489697))) (.fork (.fork (leaf 54663675) (leaf 732911281978543932467369525284)) (.fork (leaf 1252872095844639916863203786938) (leaf 51407077454)))) (.fork (.fork (.fork (leaf 4473317) (leaf 4473237)) (.fork (leaf 623) (leaf 92918464454791))) (.fork (.fork (leaf 53205321) (leaf 53330676293661)) (.fork (leaf 121510062301325) (leaf 141304224751841))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 62125695672361) (leaf 123709622509781)) (.fork (leaf 16516610251866202171) (leaf 106115691372719))) (.fork (.fork (leaf 42686259806) (leaf 70927023349823)) (.fork (leaf 444985893593) (leaf 100617059377319)))) (.fork (.fork (.fork (leaf 58203051) (leaf 96214716899367)) (.fork (leaf 135804653068499) (leaf 1124119076801860423673539772486))) (.fork (.fork (leaf 457201197817) (leaf 647)) (.fork (leaf 55528894341157) (leaf 69826975162455))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 57662313)) (.fork (leaf 4473267) (leaf 575))) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 140203907735727)) (.fork (leaf 4440475) (leaf 464852542219)))) (.fork (.fork (.fork (leaf 99515801968661) (leaf 48051224604)) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1049843277800734667185862017064)) (.fork (leaf 58384725) (.fork (leaf 140204578660475) (leaf 95115071037453)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4522451) (leaf 70926889607261)) (.fork (leaf 117111747322053) (leaf 50601672770))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4972718)) (.fork (leaf 139103322218653) (leaf 53008689)))) (.fork (.fork (.fork (leaf 112713566101581) (leaf 911196409186092210184164016208)) (.fork (leaf 4571549) (leaf 57105189))) (.fork (.fork (leaf 141304358969569) (leaf 35737416622125)) (.fork (leaf 85218258542619) (leaf 68727060930605))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (dblC h 22 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(monoC true 2 1 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 15940171481205268579) (leaf 56187573)) (.fork (leaf 138001260109979) (leaf 45636067449))) (.fork (.fork (leaf 69823216672815) (leaf 443643552467)) (.fork (leaf 136905775308983) (leaf 58022805)))) (.fork (.fork (.fork (leaf 4489725) (leaf 66527500738601)) (.fork (leaf 53823291506) (leaf 641))) (.fork (.fork (leaf 128106594902153) (leaf 123709890896077)) (.fork (leaf 69827109511271) (leaf 4588017))))) :=
  ⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(monoC true 29 10 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57613155) (leaf 132503030833297)) (.fork (leaf 4432411) (leaf 4456905))) (.fork (.fork (leaf 16228415060087103611) (leaf 120406926319643)) (.fork (leaf 464449839883) (leaf 129207986053219)))) (.fork (.fork (.fork (leaf 448207512287) (leaf 123709085556881)) (.fork (leaf 137997098901619) (leaf 58384693))) (.fork (.fork (leaf 4588027) (leaf 70927023825015)) (.fork (leaf 52212482138) (leaf 631))))) :=
  ⟨⟨⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(endC h 25 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 437334549187) (leaf 121509793800269)) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 4506031) (leaf 76425118900227)) (.fork (leaf 69826572574823) (leaf 16516663028424859803)))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 1188499817268455153417153937504)) (.fork (leaf 132505178595533) (leaf 931005867408065628105368862776))) (.fork (.fork (leaf 4473335) (leaf 58399683)) (.fork (leaf 53332287348809) (leaf 140204578824383))))) :=
  ⟨⟨⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 70927023611969) (leaf 132506789388457)) (.fork (leaf 136901614297269) (leaf 655))) (.fork (.fork (leaf 67623924883483) (leaf 112711552868493)) (.fork (leaf 53959077) (leaf 56628540153895)))) (.fork (.fork (.fork (leaf 473577759523) (leaf 583)) (.fork (leaf 101716972740661) (leaf 4538827))) (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 56908557)) (.fork (leaf 4424129) (leaf 48856629288))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 28 56 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 46734143692805) (leaf 55073325)) (.fork (leaf 4497955) (leaf 4424105))) (.fork (.fork (leaf 58384761) (leaf 4555177)) (.fork (leaf 140204713140347) (leaf 4555201)))) (.fork (.fork (.fork (leaf 55530505150469) (leaf 4506001)) (.fork (leaf 101716973494325) (leaf 593))) (.fork (.fork (leaf 138003407855771) (leaf 1223161534459014884902752075886)) (.fork (leaf 105015105871919) (leaf 4432411))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 70926889525345) (leaf 4506055)) (.fork (leaf 16079778123998781467) (leaf 665))) (.fork (.fork (leaf 35738356211759) (leaf 56628003266567)) (.fork (leaf 141302345244833) (leaf 473846227747)))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 66527500755017)) (.fork (leaf 52883652708) (leaf 131407143526567))) (.fork (.fork (leaf 455456154355) (leaf 635)) (.fork (leaf 35737953558581) (leaf 123710025162959))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 437603017411) (leaf 121509793341517)) (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 57449295) (leaf 106114751783085)) (.fork (leaf 123709622493385) (leaf 80823433846787)))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 16516663028425121947)) (.fork (leaf 132507057627309) (leaf 86322065793051))) (.fork (.fork (leaf 56531679) (leaf 1104319288879598739917588643902)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 4424161) (leaf 54532587)))))) :=
  ⟨⟨⟨⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(monoC true 10 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 72019286728707)) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 56631493189671) (leaf 55401045)) (.fork (leaf 4522421) (leaf 615)))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 35736342732817)) (.fork (leaf 114912724033613) (leaf 141304358772929))) (.fork (.fork (leaf 35737416605737) (leaf 68726792233005)) (.fork (leaf 16516627844052246619) (leaf 139100905971885))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 124801482793059) (leaf 5014110)) (.fork (leaf 54303183) (leaf 4407759))) (.fork (.fork (leaf 53331750395977) (leaf 99517413531813)) (.fork (leaf 58186665) (leaf 141304358985975)))) (.fork (.fork (.fork (leaf 62129453998121) (leaf 54494462076)) (.fork (leaf 136905372803303) (leaf 645))) (.fork (.fork (leaf 53778831) (leaf 29140078370853)) (.fork (leaf 4506061) (leaf 66528440279095))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 123705863938193)) (.fork (leaf 57645927) (leaf 40134925950981))) (.fork (.fork (leaf 68725718556749) (leaf 569)) (.fork (leaf 99509627953173) (leaf 4587977)))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410)) (.fork (leaf 464718308107) (leaf 46732801122309))) (.fork (.fork (leaf 106115691323553) (leaf 129208120270947)) (.fork (leaf 54876693) (leaf 4210987))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 88, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 137997233119347) (leaf 58384717)) (.fork (leaf 4489643) (leaf 140204578857083))) (.fork (.fork (leaf 70926889607285) (leaf 124808194449539)) (.fork (leaf 134705812644067) (leaf 98416693764227)))) (.fork (.fork (.fork (leaf 55253571) (leaf 139103322218701)) (.fork (leaf 911196408632676376074215096368) (leaf 57088803))) (.fork (.fork (leaf 66526426865737) (leaf 123710025179351)) (.fork (leaf 70926620958785) (.fork (leaf 67627146567723) (leaf 1208304440598833875861399470184)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(endC h 37 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 56171187) (leaf 45501833335)) (.fork (leaf 443509318355) (leaf 53331750412361))) (.fork (.fork (leaf 4538785) (leaf 58006419)) (.fork (leaf 4555181) (leaf 4440573)))) (.fork (.fork (.fork (leaf 69827243532351) (leaf 1084509830362490931464203714614)) (.fork (leaf 639) (leaf 439079592649))) (.fork (.fork (leaf 4530727) (leaf 40134925950983)) (.fork (leaf 106114751766673) (leaf 53332555767885))))) :=
  ⟨⟨⟨⟨(monoC true 19 7 (by decide)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel)),(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(incC true 5 11 4 (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 955748349207967563039883952259)) (.fork (leaf 16480616639220310139) (leaf 45631544647683))) (.fork (.fork (leaf 46843117578) (leaf 4588001)) (.fork (leaf 448073278175) (leaf 114912724066449)))) (.fork (.fork (.fork (leaf 58384685) (leaf 130304007577645)) (.fork (leaf 51944013910) (leaf 454248047345))) (.fork (.fork (leaf 629) (leaf 110512261111943)) (.fork (leaf 53330676293649) (leaf 67627683438675))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(incC true 15 31 7 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 822024830477183337389646970892) (leaf 4456879)) (.fork (leaf 141304224555201) (leaf 123709622509769))) (.fork (.fork (leaf 4342043) (leaf 16228362279233740827)) (.fork (leaf 138004616012003) (leaf 461765157637)))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 124802288115811)) (.fork (leaf 1188499817268446144018875940960) (leaf 985462536780692576485103419406))) (.fork (.fork (leaf 445254361817) (leaf 931005867666333555936184696888)) (.fork (leaf 62128917192777) (leaf 58383297))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 140204578889919) (leaf 70927023743073)) (.fork (leaf 136905372803301) (leaf 55958169))) (.fork (.fork (leaf 101717107974313) (leaf 53332287299617)) (.fork (leaf 653) (leaf 67624193450011)))) (.fork (.fork (.fork (leaf 4456927) (leaf 111610833232003)) (.fork (leaf 53942691) (leaf 56628003282983))) (.fork (.fork (leaf 134705544077493) (leaf 103915996995637)) (.fork (leaf 99513654485013) (.fork (leaf 4596271) (leaf 4571547)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 56892171) (leaf 1109271653573455062324326301760)) (.fork (leaf 42336097181701) (leaf 129207851311203))) (.fork (.fork (leaf 55056939) (leaf 137996964552795)) (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)))) (.fork (.fork (.fork (leaf 58384743) (leaf 1054795642494563965795006758954)) (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771))) (.fork (.fork (leaf 95115071070253) (leaf 1153833264669796396540917596242)) (.fork (leaf 4596271) (leaf 61029942616163))))) :=
  ⟨⟨⟨⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 50 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4571537)) (.fork (leaf 452368769771) (leaf 599))) (.fork (.fork (leaf 123709890928845) (leaf 112713566560333)) (.fork (leaf 911196409186092209084383756336) (leaf 112707257376845)))) (.fork (.fork (.fork (leaf 4456943) (leaf 53332287332425)) (.fork (leaf 1163737994057491022557568221270) (leaf 70926889394241))) (.fork (.fork (leaf 15935627749403353115) (leaf 132506789159081)) (.fork (leaf 56138415) (leaf 871577492225609516479488393296))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 4 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 671) (leaf 69823350956087)) (.fork (leaf 54122937) (leaf 53331750412365))) (.fork (.fork (leaf 473980461859) (leaf 4440493)) (.fork (leaf 846815668756404478836625424406) (leaf 4473301)))) (.fork (.fork (.fork (leaf 69827243728959) (leaf 118211393167559)) (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174))) (.fork (.fork (leaf 5218380) (leaf 53582199)) (.fork (leaf 4456945) (leaf 470758843163))))) :=
  ⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 106114751766697)) (.fork (leaf 67626341195803) (leaf 4358451))) (.fork (.fork (leaf 136903762026697) (leaf 89620063739907)) (.fork (leaf 1129071441495734758279361364040) (leaf 69826438291503)))) (.fork (.fork (.fork (leaf 16476099295160590435) (leaf 139104127393965)) (.fork (leaf 463241732871) (leaf 125909315919971))) (.fork (.fork (leaf 46440415236) (leaf 792339655980340863884071403552)) (.fork (leaf 4522465) (leaf 54680061))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 21 42 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 58384669) (leaf 72018749874179)) (.fork (leaf 4407803) (leaf 56630151028807))) (.fork (.fork (leaf 4506085) (leaf 55433817)) (.fork (leaf 41877512257) (leaf 767577834835439091427274276886)))) (.fork (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 110510650499207)) (.fork (leaf 435857973953) (leaf 121510062301261))) (.fork (.fork (leaf 57269049) (leaf 1064700371882249584611865968782)) (.fork (leaf 141304224751809) (leaf 35737416605713))))) :=
  ⟨⟨⟨⟨(endC h 13 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 16512106102483017787) (leaf 812149115899509319876720771140)) (.fork (leaf 56351433) (leaf 54335955))) (.fork (.fork (leaf 4506063) (leaf 62128917192781)) (.fork (leaf 96218610196615) (leaf 476799378221)))) (.fork (.fork (.fork (leaf 96218744414255) (leaf 141304358985919)) (.fork (leaf 70927023808625) (leaf 1124119076506712518494186946630))) (.fork (.fork (leaf 4522391) (leaf 55827081)) (.fork (leaf 43488321625) (leaf 85221614641283))))) :=
  ⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(monoC true 9 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 472369652513)) (.fork (leaf 4522419) (leaf 68725718491165))) (.fork (.fork (leaf 38655893521) (leaf 4538755)) (.fork (leaf 114912858317003) (leaf 132507191861423)))) (.fork (.fork (.fork (leaf 4489627) (leaf 1109271653573446052925511303232)) (.fork (leaf 48185458718) (leaf 55024167))) (.fork (.fork (leaf 137997233119291) (leaf 1247920940039705221737177612408)) (.fork (leaf 58384727) (leaf 4571563))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 42 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)) (.fork (leaf 125907840344261) (leaf 61029808365607))) (.fork (.fork (leaf 452771472107) (leaf 139103053717709)) (.fork (leaf 121510062301381) (leaf 467805692693)))) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 66526963769417)) (.fork (leaf 141304358969537) (leaf 4456919))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349)) (.fork (leaf 15935667331822084195) (.fork (leaf 460288582399) (leaf 138001260044443)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),⟨(incC true 19 38 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 681) (leaf 62128917192783)) (.fork (leaf 124805778268291) (leaf 475322802985))) (.fork (.fork (leaf 4522493) (leaf 4235779)) (.fork (leaf 1005262323854377006304043515926) (leaf 55777923)))) (.fork (.fork (.fork (leaf 43085619283) (leaf 66524279119913)) (.fork (leaf 53746059) (leaf 138005152948451))) (.fork (.fork (leaf 40133315338245) (leaf 68725987057741)) (.fork (leaf 99513654485043) (leaf 4440451))))) :=
  ⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 16223910910703919227)) (.fork (leaf 102814740209691) (leaf 56711925))) (.fork (.fork (leaf 47245819920) (leaf 133606032564323)) (.fork (leaf 132505178579089) (leaf 137997098901611)))) (.fork (.fork (.fork (leaf 4506023) (leaf 58384695)) (.fork (leaf 141304224768245) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 70927023825007) (leaf 66528037642343)) (.fork (leaf 42414448713) (leaf 110512261177481))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 53401953) (leaf 66528306044981)) (.fork (leaf 1228113899115955196763739390064) (leaf 141303956119745))) (.fork (.fork (leaf 757673105447744466510940487698) (leaf 80823165411331)) (.fork (leaf 62129856897103) (leaf 16512158879041675419)))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 56498907)) (.fork (leaf 140200551833775) (leaf 124802288148579))) (.fork (.fork (leaf 133) (leaf 1188499817268455153417690808416)) (.fork (leaf 54483429) (leaf 931005867666333557036501631032))))) :=
  ⟨⟨⟨⟨(monoC true 4 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 478410187567) (leaf 37933755179011)) (.fork (leaf 131403384971311) (leaf 66526963769431))) (.fork (.fork (leaf 140204578693311) (leaf 70926889590897)) (.fork (leaf 85216110813211) (leaf 4407751)))) (.fork (.fork (.fork (leaf 16084264681195659291) (leaf 136904835899593)) (.fork (leaf 55990941) (leaf 106115288703145))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 44025258081)) (.fork (leaf 35738221977645) (.fork (leaf 112711552966797) (leaf 442032743119)))))) :=
  ⟨⟨⟨⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 1030033819615609698666218192928)) (.fork (leaf 57826173) (leaf 134702322573365))) (.fork (.fork (leaf 134702322065461) (leaf 91818415939715)) (.fork (leaf 121506840682651) (leaf 466194883345)))) (.fork (.fork (.fork (leaf 4456897) (leaf 1193447346517305449837751713954)) (.fork (leaf 451160662759) (leaf 139105066262651))) (.fork (.fork (leaf 4522489) (leaf 4456873)) (.fork (leaf 58384765) (leaf 70925010083873))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 61 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 64328208916533)) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051))) (.fork (.fork (leaf 97318524526737) (leaf 136904298930389)) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (leaf 16512158879041937563) (leaf 139104127590573)) (.fork (leaf 102814874558491) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 4456929) (leaf 4505999)) (.fork (leaf 1044890913106860332580175134758) (leaf 95119232573485))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 138004481400955) (leaf 886434585716887172541300916262)) (.fork (leaf 4440549) (leaf 4440469))) (.fork (.fork (leaf 55417431) (leaf 4555189)) (.fork (leaf 41743278143) (leaf 53188935)))) (.fork (.fork (.fork (leaf 57252663) (leaf 141304224751857)) (.fork (leaf 16512123694669062235) (leaf 4456937))) (.fork (.fork (leaf 56335047) (leaf 5014111)) (.fork (leaf 54319569) (leaf 62127843418185))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117)) (.fork (leaf 476665144109) (leaf 141304358985967))) (.fork (.fork (leaf 54628696190) (leaf 55810695)) (.fork (leaf 4473271) (leaf 43354087511)))) (.fork (.fork (.fork (leaf 440556167885) (leaf 29140078338053)) (.fork (leaf 4538829) (leaf 139104933028021))) (.fork (.fork (leaf 123708011454621) (leaf 472235418401)) (.fork (leaf 4440499) (.fork (leaf 51132995575837) (leaf 38521659407)))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 6 13 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 99513654517813) (leaf 1134023806189564056888371396682)) (.fork (leaf 140203907735759) (leaf 4407707))) (.fork (.fork (leaf 47782756376) (leaf 133606166782051)) (.fork (leaf 54893079) (leaf 137997233119339)))) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 4506027)) (.fork (leaf 140204578791547) (leaf 65428391780451))) (.fork (.fork (leaf 50467438656) (leaf 128108474425541)) (.fork (leaf 116008879808643) (leaf 452637237995))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 134702322327605) (leaf 4972590)) (.fork (leaf 123709890863261) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 112706183602245) (leaf 467671458581)) (.fork (leaf 131404458745903) (leaf 141304358969585)))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 136905775325399)) (.fork (leaf 70926084087873) (leaf 62129722662957))) (.fork (.fork (leaf 48933703852041) (leaf 460154348287)) (.fork (leaf 138001528610971) (leaf 679))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 54155709)) (.fork (leaf 1143923699357457876775989264462) (leaf 62127843434569))) (.fork (.fork (leaf 4571553) (leaf 4571565)) (.fork (leaf 846815668756404478836625522758) (leaf 4465183)))) (.fork (.fork (.fork (leaf 53689057392) (leaf 455858856691)) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (.fork (leaf 66524816023605) (leaf 1138976170883411369896697168012)) (.fork (leaf 4555249) (leaf 132504104607917))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 16476112489837125755)) (.fork (leaf 102814740275227) (leaf 56695539))) (.fork (.fork (leaf 4456895) (leaf 127008962797667)) (.fork (leaf 54712833) (leaf 132506252353741)))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 4456871)) (.fork (leaf 1158785629216065251710269030484) (leaf 56629748359175))) (.fork (.fork (leaf 42280214599) (leaf 4440541)) (.fork (leaf 53385567) (.fork (leaf 67627683438643) (leaf 141303956250849)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 4 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 16223858129850556443)) (.fork (leaf 138004750229731) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 985452865374135659451705769998) (leaf 123709085573325)) (.fork (leaf 931005867666333557035696324664) (leaf 4456951)))) (.fork (.fork (.fork (leaf 478275953455) (leaf 70927023743041)) (.fork (leaf 85214097530899) (leaf 119311441666247))) (.fork (.fork (leaf 132506789388489) (leaf 55974555)) (.fork (leaf 43891023967) (leaf 67623924949019))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 441898509007)) (.fork (leaf 1238016210762704572061983604852) (leaf 1030033819615609698665949691936))) (.fork (.fork (leaf 57809787) (leaf 39058595863)) (.fork (leaf 762606125262424593148619816980) (leaf 4473305)))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 4506059)) (.fork (leaf 88521223397525) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 133605898084451)) (.fork (leaf 990405230067978467210733617168) (leaf 451026428647))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 137996964552763) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699)) (.fork (leaf 65427989127267) (leaf 50064736314)))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 55237185)) (.fork (leaf 134702859460661) (leaf 40266702889))) (.fork (.fork (leaf 139103322218709) (leaf 52642485)) (.fork (leaf 911196409186092210183895384112) (leaf 4440477))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57072417) (leaf 131403384938543)) (.fork (leaf 66526963769429) (leaf 70926621089889))) (.fork (.fork (leaf 85216110796819) (leaf 56154801)) (.fork (leaf 45099130993) (leaf 62127843434573)))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 57990033)) (.fork (leaf 4489645) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4522453) (leaf 66528037642341)) (.fork (leaf 53286355050) (.fork (leaf 118209782145159) (leaf 55630449)))))) :=
  ⟨⟨⟨⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 66524279136309) (leaf 438945358537)) (.fork (leaf 4489713) (leaf 97318390276241))) (.fork (.fork (leaf 67626072694811) (leaf 107212249784323)) (.fork (leaf 127008827564131) (leaf 4538849)))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 72019286745091)) (.fork (leaf 4440571) (leaf 4555237))) (.fork (.fork (leaf 4538773) (leaf 454113813233)) (.fork (leaf 42334217674757) (leaf 625))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 21442020302851)) (.fork (leaf 141304224686305) (leaf 62126769446957))) (.fork (.fork (leaf 136903762043093) (leaf 461630923525)) (.fork (leaf 140200686117047) (leaf 445120127705)))) (.fork (.fork (.fork (leaf 53331750395921) (leaf 1242968575382764907675556167798)) (.fork (leaf 127005338443943) (leaf 58219437))) (.fork (.fork (leaf 140204578889967) (leaf 70927023808609)) (.fork (leaf 136904835915945) (leaf 457335431929))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4571575) (leaf 649)) (.fork (leaf 85221748859011) (leaf 30239724216359))) (.fork (.fork (leaf 139104664461493) (leaf 577)) (.fork (leaf 4563499) (leaf 4522395)))) (.fork (.fork (.fork (leaf 56875785) (leaf 1109271653573455062323789299776)) (.fork (leaf 46734412161093) (leaf 133606435217507))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 55040553)) (.fork (leaf 4358443) (leaf 137996964618331))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 23 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 58384737)) (.fork (leaf 72018481422339) (leaf 97318390292525))) (.fork (.fork (leaf 138005018534011) (leaf 97318389293101)) (.fork (leaf 125908377215173) (leaf 65427854876743)))) (.fork (.fork (.fork (leaf 4440501) (leaf 12644987756547)) (.fork (leaf 1064700371882249584611597336622) (leaf 141304358904033))) (.fork (.fork (leaf 62125695688749) (leaf 4473303)) (.fork (leaf 86322064891931) (.fork (leaf 106115557138605) (leaf 4366867)))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 46173003905) (leaf 443777786579)) (.fork (leaf 124806046703747) (leaf 58039191))) (.fork (.fork (leaf 4555261) (leaf 643)) (.fork (leaf 53762445) (leaf 4440525)))) (.fork (.fork (.fork (leaf 138005287166179) (leaf 57629541)) (.fork (leaf 4465183) (leaf 140203907735783))) (.fork (.fork (leaf 120406926254107) (leaf 464584073995)) (.fork (leaf 47380054034) (leaf 125909316690019))))) :=
  ⟨⟨⟨⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 6 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54843921) (leaf 737863646672391243276268879882)) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 4571559) (leaf 58384705)) (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913)))) (.fork (.fork (.fork (leaf 633) (leaf 437468783299)) (.fork (leaf 112713163448397) (leaf 66528305913909))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 57432909)) (.fork (leaf 141303419248833) (leaf 99517815234611))))) :=
  ⟨⟨⟨⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)) (.fork (leaf 132507057823917) (leaf 56515293))) (.fork (.fork (leaf 1105924) (leaf 1188490447982663666200514658400)) (.fork (leaf 4407695) (leaf 54499815)))) (.fork (.fork (.fork (leaf 931005867666333557036501762104) (leaf 7129)) (.fork (leaf 1262776220732490710621275799678) (leaf 70926889590881))) (.fork (.fork (leaf 85218258296859) (leaf 16079760531812474907)) (.fork (leaf 136904835899561) (leaf 871577492225609516479219892256))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(limitC h true)⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 657) (leaf 33538661785629)) (.fork (leaf 473711993635) (leaf 103916265447477))) (.fork (.fork (leaf 138003542139035) (leaf 109410601984131)) (.fork (leaf 112705378295877) (leaf 1223157303181730225354450518126)))) (.fork (.fork (.fork (leaf 56924943) (leaf 4489665)) (.fork (leaf 49259331630) (leaf 55531042086981))) (.fork (.fork (leaf 4456849) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 4555257) (leaf 4473257)))))) :=
  ⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 103, 87, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 23 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4522433)) (.fork (leaf 46734412128261) (leaf 4440547))) (.fork (.fork (leaf 4489617) (leaf 39729766433)) (.fork (leaf 138003676356763) (leaf 466329117457)))) (.fork (.fork (.fork (leaf 131404458746023) (leaf 66526426882121)) (.fork (leaf 4407807) (leaf 70926889590849))) (.fork (.fork (leaf 16084282273381965851) (leaf 128108474212521)) (.fork (leaf 56007327) (leaf 136902151184565))))) (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 44562194537)) (.fork (leaf 68723570810925) (leaf 442166977231))) (.fork (.fork (leaf 56628540203047) (leaf 1030024147065341137164166103072)) (.fork (leaf 57842559) (leaf 141304224768221)))) (.fork (.fork (.fork (leaf 70927023824959) (leaf 62129454243881)) (.fork (leaf 52615184480) (leaf 56630687883271))) (.fork (.fork (leaf 55597677) (leaf 42548682827)) (.fork (leaf 713101823203087120943374598160) (leaf 68727329300533)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 97318524526761)) (.fork (leaf 139104396091565) (leaf 86322065858587))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1188499817268455153417691201632)) (.fork (leaf 4456847) (leaf 54516201)))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 72018749857795)) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (.fork (leaf 121510599237829) (leaf 125908377247941)) (.fork (leaf 65427854876711) (leaf 51004375112))))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 1000319630567095617528907464724)) (.fork (leaf 4473269) (leaf 41206341687))) (.fork (.fork (leaf 434381398715) (leaf 114912724033677)) (.fork (leaf 21441080778755) (leaf 141304358904001)))) (.fork (.fork (.fork (leaf 4522455) (leaf 59930162339885)) (.fork (leaf 56318661) (leaf 103915996946589))) (.fork (.fork (leaf 689) (leaf 113811198713999)) (.fork (leaf 124806583574659) (leaf 475457037097))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 96211495673895)) (.fork (leaf 54225993848) (leaf 55794309))) (.fork (.fork (leaf 4407735) (leaf 53332555800657)) (.fork (leaf 43219853397) (leaf 1183547452574598831010953281630)))) (.fork (.fork (.fork (leaf 440421933773) (leaf 66528440279127)) (.fork (leaf 106113677893777) (leaf 1074605100974805312646807699506))) (.fork (.fork (leaf 68725987057693) (leaf 38118957065)) (.fork (leaf 4538825) (leaf 120409073868827))))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 46732801187861)) (.fork (leaf 106115691389089) (leaf 125909316427875))) (.fork (.fork (leaf 54860307) (leaf 95119231787051)) (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936)))) (.fork (.fork (.fork (leaf 58384713) (leaf 4440491)) (.fork (leaf 139105066770555) (leaf 4407763))) (.fork (.fork (leaf 124807926014083) (leaf 130307766132963)) (.fork (leaf 85222285795459) (leaf 452503003883)))))) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 109412615250051)) (.fork (leaf 52828443) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 4506095) (leaf 467537224469)) (.fork (leaf 70926621089857) (leaf 85218258280467)))) (.fork (.fork (.fork (leaf 673) (leaf 69823350956079)) (.fork (leaf 54139323) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 140204444672183) (leaf 4506029)) (.fork (leaf 4424189) (leaf 4538837))))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 455724622579)) (.fork (leaf 1084509830362490931464203583542) (leaf 42817151055))) (.fork (.fork (leaf 35737953542185) (leaf 53598585)) (.fork (leaf 4506097) (leaf 470893077275)))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 67626072629275)) (.fork (leaf 107213323526147) (leaf 141304358510783))) (.fork (.fork (leaf 4563499) (leaf 54696447)) (.fork (leaf 132505178579145) (.fork (leaf 58384681) (leaf 97318390046765))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 1158785629363652716748094996564)) (.fork (leaf 51809779796) (leaf 56630687899719))) (.fork (.fork (leaf 4588005) (leaf 55450203)) (.fork (leaf 42334217805837) (leaf 42145980485)))) (.fork (.fork (.fork (leaf 435992208065) (leaf 114912723574861)) (.fork (leaf 57285435) (leaf 141304224686273))) (.fork (.fork (leaf 62125695672337) (leaf 56367819)) (.fork (leaf 124801751244899) (leaf 54352341))))) (.fork (.fork (.fork (.fork (leaf 62127843418129) (leaf 100616656707719)) (.fork (leaf 476933612333) (leaf 48934106603593))) (.fork (.fork (leaf 140204578889951) (leaf 96214717030447)) (.fork (leaf 70927023808577) (leaf 106115288719541)))) (.fork (.fork (.fork (leaf 43756789853) (leaf 94018647187587)) (.fork (leaf 25841275035655) (leaf 139104664330421))) (.fork (.fork (leaf 123708011454609) (leaf 4571523)) (.fork (leaf 4440523) (leaf 4538779)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946)) (.fork (leaf 55530505183301) (leaf 129207851573347))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 137996964618299)) (.fork (leaf 4342099) (leaf 4424185)))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 58384741)) (.fork (leaf 4571561) (leaf 841863304062557166928214507540))) (.fork (.fork (leaf 139105067229307) (leaf 4571585)) (.fork (leaf 49796268086) (leaf 4506083))))) (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 55220799)) (.fork (leaf 134702591025205) (leaf 40132468775))) (.fork (.fork (leaf 138003407790235) (leaf 112706183635021)) (.fork (leaf 4407791) (leaf 1020129090227928585098253926428)))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 70926889525313)) (.fork (leaf 15940131898786537499) (leaf 136901614280873))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 44964896879)) (.fork (leaf 44535523156041) (.fork (leaf 4440533) (leaf 69827243728991)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66527500754985) (leaf 55614063)) (.fork (leaf 31339772813353) (leaf 140202833862871))) (.fork (.fork (leaf 53565813) (leaf 4227361)) (.fork (leaf 1138976170883397857448144502860) (leaf 4424177)))) (.fork (.fork (.fork (leaf 57465681) (leaf 22541129293831)) (.fork (leaf 132503030849709) (leaf 67626206978075))) (.fork (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524)) (.fork (leaf 16480603444543774819) (leaf 130307497500845))))) (.fork (.fork (.fork (.fork (leaf 120407060602907) (leaf 56548065)) (.fork (leaf 792339658304644129070137147440) (leaf 4489697))) (.fork (.fork (leaf 54663675) (leaf 732911281978543932467369525284)) (.fork (leaf 1252872095844639916863203786938) (leaf 51407077454)))) (.fork (.fork (.fork (leaf 4473317) (leaf 4473237)) (.fork (leaf 623) (leaf 92918464454791))) (.fork (.fork (leaf 53205321) (leaf 53330676293661)) (.fork (leaf 121510062301325) (leaf 141304224751841)))))) (.fork (.fork (.fork (.fork (.fork (leaf 62125695672361) (leaf 123709622509781)) (.fork (leaf 16516610251866202171) (leaf 106115691372719))) (.fork (.fork (leaf 42686259806) (leaf 70927023349823)) (.fork (leaf 444985893593) (leaf 100617059377319)))) (.fork (.fork (.fork (leaf 58203051) (leaf 96214716899367)) (.fork (leaf 135804653068499) (leaf 1124119076801860423673539772486))) (.fork (.fork (leaf 457201197817) (leaf 647)) (.fork (leaf 55528894341157) (leaf 69826975162455))))) (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 57662313)) (.fork (leaf 4473267) (leaf 575))) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 140203907735727)) (.fork (leaf 4440475) (leaf 464852542219)))) (.fork (.fork (.fork (leaf 99515801968661) (leaf 48051224604)) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1049843277800734667185862017064)) (.fork (leaf 58384725) (.fork (leaf 140204578660475) (leaf 95115071037453)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522451) (leaf 70926889607261)) (.fork (leaf 117111747322053) (leaf 50601672770))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4972718)) (.fork (leaf 139103322218653) (leaf 53008689)))) (.fork (.fork (.fork (leaf 112713566101581) (leaf 911196409186092210184164016208)) (.fork (leaf 4571549) (leaf 57105189))) (.fork (.fork (leaf 141304358969569) (leaf 35737416622125)) (.fork (leaf 85218258542619) (leaf 68727060930605))))) (.fork (.fork (.fork (.fork (leaf 15940171481205268579) (leaf 56187573)) (.fork (leaf 138001260109979) (leaf 45636067449))) (.fork (.fork (leaf 69823216672815) (leaf 443643552467)) (.fork (leaf 136905775308983) (leaf 58022805)))) (.fork (.fork (.fork (leaf 4489725) (leaf 66527500738601)) (.fork (leaf 53823291506) (leaf 641))) (.fork (.fork (leaf 128106594902153) (leaf 123709890896077)) (.fork (leaf 69827109511271) (leaf 4588017)))))) (.fork (.fork (.fork (.fork (.fork (leaf 57613155) (leaf 132503030833297)) (.fork (leaf 4432411) (leaf 4456905))) (.fork (.fork (leaf 16228415060087103611) (leaf 120406926319643)) (.fork (leaf 464449839883) (leaf 129207986053219)))) (.fork (.fork (.fork (leaf 448207512287) (leaf 123709085556881)) (.fork (leaf 137997098901619) (leaf 58384693))) (.fork (.fork (leaf 4588027) (leaf 70927023825015)) (.fork (leaf 52212482138) (leaf 631))))) (.fork (.fork (.fork (.fork (leaf 437334549187) (leaf 121509793800269)) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 4506031) (leaf 76425118900227)) (.fork (leaf 69826572574823) (leaf 16516663028424859803)))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 1188499817268455153417153937504)) (.fork (leaf 132505178595533) (leaf 931005867408065628105368862776))) (.fork (.fork (leaf 4473335) (leaf 58399683)) (.fork (leaf 53332287348809) (leaf 140204578824383))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023611969) (leaf 132506789388457)) (.fork (leaf 136901614297269) (leaf 655))) (.fork (.fork (leaf 67623924883483) (leaf 112711552868493)) (.fork (leaf 53959077) (leaf 56628540153895)))) (.fork (.fork (.fork (leaf 473577759523) (leaf 583)) (.fork (leaf 101716972740661) (leaf 4538827))) (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 56908557)) (.fork (leaf 4424129) (leaf 48856629288))))) (.fork (.fork (.fork (.fork (leaf 46734143692805) (leaf 55073325)) (.fork (leaf 4497955) (leaf 4424105))) (.fork (.fork (leaf 58384761) (leaf 4555177)) (.fork (leaf 140204713140347) (leaf 4555201)))) (.fork (.fork (.fork (leaf 55530505150469) (leaf 4506001)) (.fork (leaf 101716973494325) (leaf 593))) (.fork (.fork (leaf 138003407855771) (leaf 1223161534459014884902752075886)) (.fork (leaf 105015105871919) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926889525345) (leaf 4506055)) (.fork (leaf 16079778123998781467) (leaf 665))) (.fork (.fork (leaf 35738356211759) (leaf 56628003266567)) (.fork (leaf 141302345244833) (leaf 473846227747)))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 66527500755017)) (.fork (leaf 52883652708) (leaf 131407143526567))) (.fork (.fork (leaf 455456154355) (leaf 635)) (.fork (leaf 35737953558581) (leaf 123710025162959))))) (.fork (.fork (.fork (.fork (leaf 437603017411) (leaf 121509793341517)) (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 57449295) (leaf 106114751783085)) (.fork (leaf 123709622493385) (leaf 80823433846787)))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 16516663028425121947)) (.fork (leaf 132507057627309) (leaf 86322065793051))) (.fork (.fork (leaf 56531679) (leaf 1104319288879598739917588643902)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 4424161) (leaf 54532587))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 72019286728707)) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 56631493189671) (leaf 55401045)) (.fork (leaf 4522421) (leaf 615)))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 35736342732817)) (.fork (leaf 114912724033613) (leaf 141304358772929))) (.fork (.fork (leaf 35737416605737) (leaf 68726792233005)) (.fork (leaf 16516627844052246619) (leaf 139100905971885))))) (.fork (.fork (.fork (.fork (leaf 124801482793059) (leaf 5014110)) (.fork (leaf 54303183) (leaf 4407759))) (.fork (.fork (leaf 53331750395977) (leaf 99517413531813)) (.fork (leaf 58186665) (leaf 141304358985975)))) (.fork (.fork (.fork (leaf 62129453998121) (leaf 54494462076)) (.fork (leaf 136905372803303) (leaf 645))) (.fork (.fork (leaf 53778831) (leaf 29140078370853)) (.fork (leaf 4506061) (leaf 66528440279095)))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 123705863938193)) (.fork (leaf 57645927) (leaf 40134925950981))) (.fork (.fork (leaf 68725718556749) (leaf 569)) (.fork (leaf 99509627953173) (leaf 4587977)))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410)) (.fork (leaf 464718308107) (leaf 46732801122309))) (.fork (.fork (leaf 106115691323553) (leaf 129208120270947)) (.fork (leaf 54876693) (leaf 4210987))))) (.fork (.fork (.fork (.fork (leaf 137997233119347) (leaf 58384717)) (.fork (leaf 4489643) (leaf 140204578857083))) (.fork (.fork (leaf 70926889607285) (leaf 124808194449539)) (.fork (leaf 134705812644067) (leaf 98416693764227)))) (.fork (.fork (.fork (leaf 55253571) (leaf 139103322218701)) (.fork (leaf 911196408632676376074215096368) (leaf 57088803))) (.fork (.fork (leaf 66526426865737) (leaf 123710025179351)) (.fork (leaf 70926620958785) (.fork (leaf 67627146567723) (leaf 1208304440598833875861399470184)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56171187) (leaf 45501833335)) (.fork (leaf 443509318355) (leaf 53331750412361))) (.fork (.fork (leaf 4538785) (leaf 58006419)) (.fork (leaf 4555181) (leaf 4440573)))) (.fork (.fork (.fork (leaf 69827243532351) (leaf 1084509830362490931464203714614)) (.fork (leaf 639) (leaf 439079592649))) (.fork (.fork (leaf 4530727) (leaf 40134925950983)) (.fork (leaf 106114751766673) (leaf 53332555767885))))) (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 955748349207967563039883952259)) (.fork (leaf 16480616639220310139) (leaf 45631544647683))) (.fork (.fork (leaf 46843117578) (leaf 4588001)) (.fork (leaf 448073278175) (leaf 114912724066449)))) (.fork (.fork (.fork (leaf 58384685) (leaf 130304007577645)) (.fork (leaf 51944013910) (leaf 454248047345))) (.fork (.fork (leaf 629) (leaf 110512261111943)) (.fork (leaf 53330676293649) (leaf 67627683438675)))))) (.fork (.fork (.fork (.fork (.fork (leaf 822024830477183337389646970892) (leaf 4456879)) (.fork (leaf 141304224555201) (leaf 123709622509769))) (.fork (.fork (leaf 4342043) (leaf 16228362279233740827)) (.fork (leaf 138004616012003) (leaf 461765157637)))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 124802288115811)) (.fork (leaf 1188499817268446144018875940960) (leaf 985462536780692576485103419406))) (.fork (.fork (leaf 445254361817) (leaf 931005867666333555936184696888)) (.fork (leaf 62128917192777) (leaf 58383297))))) (.fork (.fork (.fork (.fork (leaf 140204578889919) (leaf 70927023743073)) (.fork (leaf 136905372803301) (leaf 55958169))) (.fork (.fork (leaf 101717107974313) (leaf 53332287299617)) (.fork (leaf 653) (leaf 67624193450011)))) (.fork (.fork (.fork (leaf 4456927) (leaf 111610833232003)) (.fork (leaf 53942691) (leaf 56628003282983))) (.fork (.fork (leaf 134705544077493) (leaf 103915996995637)) (.fork (leaf 99513654485013) (.fork (leaf 4596271) (leaf 4571547))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56892171) (leaf 1109271653573455062324326301760)) (.fork (leaf 42336097181701) (leaf 129207851311203))) (.fork (.fork (leaf 55056939) (leaf 137996964552795)) (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)))) (.fork (.fork (.fork (leaf 58384743) (leaf 1054795642494563965795006758954)) (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771))) (.fork (.fork (leaf 95115071070253) (leaf 1153833264669796396540917596242)) (.fork (leaf 4596271) (leaf 61029942616163))))) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4571537)) (.fork (leaf 452368769771) (leaf 599))) (.fork (.fork (leaf 123709890928845) (leaf 112713566560333)) (.fork (leaf 911196409186092209084383756336) (leaf 112707257376845)))) (.fork (.fork (.fork (leaf 4456943) (leaf 53332287332425)) (.fork (leaf 1163737994057491022557568221270) (leaf 70926889394241))) (.fork (.fork (leaf 15935627749403353115) (leaf 132506789159081)) (.fork (leaf 56138415) (leaf 871577492225609516479488393296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 69823350956087)) (.fork (leaf 54122937) (leaf 53331750412365))) (.fork (.fork (leaf 473980461859) (leaf 4440493)) (.fork (leaf 846815668756404478836625424406) (leaf 4473301)))) (.fork (.fork (.fork (leaf 69827243728959) (leaf 118211393167559)) (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174))) (.fork (.fork (leaf 5218380) (leaf 53582199)) (.fork (leaf 4456945) (leaf 470758843163))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 106114751766697)) (.fork (leaf 67626341195803) (leaf 4358451))) (.fork (.fork (leaf 136903762026697) (leaf 89620063739907)) (.fork (leaf 1129071441495734758279361364040) (leaf 69826438291503)))) (.fork (.fork (.fork (leaf 16476099295160590435) (leaf 139104127393965)) (.fork (leaf 463241732871) (leaf 125909315919971))) (.fork (.fork (leaf 46440415236) (leaf 792339655980340863884071403552)) (.fork (leaf 4522465) (leaf 54680061))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 58384669) (leaf 72018749874179)) (.fork (leaf 4407803) (leaf 56630151028807))) (.fork (.fork (leaf 4506085) (leaf 55433817)) (.fork (leaf 41877512257) (leaf 767577834835439091427274276886)))) (.fork (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 110510650499207)) (.fork (leaf 435857973953) (leaf 121510062301261))) (.fork (.fork (leaf 57269049) (leaf 1064700371882249584611865968782)) (.fork (leaf 141304224751809) (leaf 35737416605713))))) (.fork (.fork (.fork (.fork (leaf 16512106102483017787) (leaf 812149115899509319876720771140)) (.fork (leaf 56351433) (leaf 54335955))) (.fork (.fork (leaf 4506063) (leaf 62128917192781)) (.fork (leaf 96218610196615) (leaf 476799378221)))) (.fork (.fork (.fork (leaf 96218744414255) (leaf 141304358985919)) (.fork (leaf 70927023808625) (leaf 1124119076506712518494186946630))) (.fork (.fork (leaf 4522391) (leaf 55827081)) (.fork (leaf 43488321625) (leaf 85221614641283)))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 472369652513)) (.fork (leaf 4522419) (leaf 68725718491165))) (.fork (.fork (leaf 38655893521) (leaf 4538755)) (.fork (leaf 114912858317003) (leaf 132507191861423)))) (.fork (.fork (.fork (leaf 4489627) (leaf 1109271653573446052925511303232)) (.fork (leaf 48185458718) (leaf 55024167))) (.fork (.fork (leaf 137997233119291) (leaf 1247920940039705221737177612408)) (.fork (leaf 58384727) (leaf 4571563))))) (.fork (.fork (.fork (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)) (.fork (leaf 125907840344261) (leaf 61029808365607))) (.fork (.fork (leaf 452771472107) (leaf 139103053717709)) (.fork (leaf 121510062301381) (leaf 467805692693)))) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 66526963769417)) (.fork (leaf 141304358969537) (leaf 4456919))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349)) (.fork (leaf 15935667331822084195) (.fork (leaf 460288582399) (leaf 138001260044443))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 62128917192783)) (.fork (leaf 124805778268291) (leaf 475322802985))) (.fork (.fork (leaf 4522493) (leaf 4235779)) (.fork (leaf 1005262323854377006304043515926) (leaf 55777923)))) (.fork (.fork (.fork (leaf 43085619283) (leaf 66524279119913)) (.fork (leaf 53746059) (leaf 138005152948451))) (.fork (.fork (leaf 40133315338245) (leaf 68725987057741)) (.fork (leaf 99513654485043) (leaf 4440451))))) (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 16223910910703919227)) (.fork (leaf 102814740209691) (leaf 56711925))) (.fork (.fork (leaf 47245819920) (leaf 133606032564323)) (.fork (leaf 132505178579089) (leaf 137997098901611)))) (.fork (.fork (.fork (leaf 4506023) (leaf 58384695)) (.fork (leaf 141304224768245) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 70927023825007) (leaf 66528037642343)) (.fork (leaf 42414448713) (leaf 110512261177481)))))) (.fork (.fork (.fork (.fork (.fork (leaf 53401953) (leaf 66528306044981)) (.fork (leaf 1228113899115955196763739390064) (leaf 141303956119745))) (.fork (.fork (leaf 757673105447744466510940487698) (leaf 80823165411331)) (.fork (leaf 62129856897103) (leaf 16512158879041675419)))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 56498907)) (.fork (leaf 140200551833775) (leaf 124802288148579))) (.fork (.fork (leaf 133) (leaf 1188499817268455153417690808416)) (.fork (leaf 54483429) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (.fork (leaf 478410187567) (leaf 37933755179011)) (.fork (leaf 131403384971311) (leaf 66526963769431))) (.fork (.fork (leaf 140204578693311) (leaf 70926889590897)) (.fork (leaf 85216110813211) (leaf 4407751)))) (.fork (.fork (.fork (leaf 16084264681195659291) (leaf 136904835899593)) (.fork (leaf 55990941) (leaf 106115288703145))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 44025258081)) (.fork (leaf 35738221977645) (.fork (leaf 112711552966797) (leaf 442032743119)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 1030033819615609698666218192928)) (.fork (leaf 57826173) (leaf 134702322573365))) (.fork (.fork (leaf 134702322065461) (leaf 91818415939715)) (.fork (leaf 121506840682651) (leaf 466194883345)))) (.fork (.fork (.fork (leaf 4456897) (leaf 1193447346517305449837751713954)) (.fork (leaf 451160662759) (leaf 139105066262651))) (.fork (.fork (leaf 4522489) (leaf 4456873)) (.fork (leaf 58384765) (leaf 70925010083873))))) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 64328208916533)) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051))) (.fork (.fork (leaf 97318524526737) (leaf 136904298930389)) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (leaf 16512158879041937563) (leaf 139104127590573)) (.fork (leaf 102814874558491) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 4456929) (leaf 4505999)) (.fork (leaf 1044890913106860332580175134758) (leaf 95119232573485)))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481400955) (leaf 886434585716887172541300916262)) (.fork (leaf 4440549) (leaf 4440469))) (.fork (.fork (leaf 55417431) (leaf 4555189)) (.fork (leaf 41743278143) (leaf 53188935)))) (.fork (.fork (.fork (leaf 57252663) (leaf 141304224751857)) (.fork (leaf 16512123694669062235) (leaf 4456937))) (.fork (.fork (leaf 56335047) (leaf 5014111)) (.fork (leaf 54319569) (leaf 62127843418185))))) (.fork (.fork (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117)) (.fork (leaf 476665144109) (leaf 141304358985967))) (.fork (.fork (leaf 54628696190) (leaf 55810695)) (.fork (leaf 4473271) (leaf 43354087511)))) (.fork (.fork (.fork (leaf 440556167885) (leaf 29140078338053)) (.fork (leaf 4538829) (leaf 139104933028021))) (.fork (.fork (leaf 123708011454621) (leaf 472235418401)) (.fork (leaf 4440499) (.fork (leaf 51132995575837) (leaf 38521659407)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99513654517813) (leaf 1134023806189564056888371396682)) (.fork (leaf 140203907735759) (leaf 4407707))) (.fork (.fork (leaf 47782756376) (leaf 133606166782051)) (.fork (leaf 54893079) (leaf 137997233119339)))) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 4506027)) (.fork (leaf 140204578791547) (leaf 65428391780451))) (.fork (.fork (leaf 50467438656) (leaf 128108474425541)) (.fork (leaf 116008879808643) (leaf 452637237995))))) (.fork (.fork (.fork (.fork (leaf 134702322327605) (leaf 4972590)) (.fork (leaf 123709890863261) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 112706183602245) (leaf 467671458581)) (.fork (leaf 131404458745903) (leaf 141304358969585)))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 136905775325399)) (.fork (leaf 70926084087873) (leaf 62129722662957))) (.fork (.fork (leaf 48933703852041) (leaf 460154348287)) (.fork (leaf 138001528610971) (leaf 679)))))) (.fork (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 54155709)) (.fork (leaf 1143923699357457876775989264462) (leaf 62127843434569))) (.fork (.fork (leaf 4571553) (leaf 4571565)) (.fork (leaf 846815668756404478836625522758) (leaf 4465183)))) (.fork (.fork (.fork (leaf 53689057392) (leaf 455858856691)) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (.fork (leaf 66524816023605) (leaf 1138976170883411369896697168012)) (.fork (leaf 4555249) (leaf 132504104607917))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 16476112489837125755)) (.fork (leaf 102814740275227) (leaf 56695539))) (.fork (.fork (leaf 4456895) (leaf 127008962797667)) (.fork (leaf 54712833) (leaf 132506252353741)))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 4456871)) (.fork (leaf 1158785629216065251710269030484) (leaf 56629748359175))) (.fork (.fork (leaf 42280214599) (leaf 4440541)) (.fork (leaf 53385567) (.fork (leaf 67627683438643) (leaf 141303956250849)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 16223858129850556443)) (.fork (leaf 138004750229731) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 985452865374135659451705769998) (leaf 123709085573325)) (.fork (leaf 931005867666333557035696324664) (leaf 4456951)))) (.fork (.fork (.fork (leaf 478275953455) (leaf 70927023743041)) (.fork (leaf 85214097530899) (leaf 119311441666247))) (.fork (.fork (leaf 132506789388489) (leaf 55974555)) (.fork (leaf 43891023967) (leaf 67623924949019))))) (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 441898509007)) (.fork (leaf 1238016210762704572061983604852) (leaf 1030033819615609698665949691936))) (.fork (.fork (leaf 57809787) (leaf 39058595863)) (.fork (leaf 762606125262424593148619816980) (leaf 4473305)))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 4506059)) (.fork (leaf 88521223397525) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 133605898084451)) (.fork (leaf 990405230067978467210733617168) (leaf 451026428647)))))) (.fork (.fork (.fork (.fork (.fork (leaf 137996964552763) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699)) (.fork (leaf 65427989127267) (leaf 50064736314)))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 55237185)) (.fork (leaf 134702859460661) (leaf 40266702889))) (.fork (.fork (leaf 139103322218709) (leaf 52642485)) (.fork (leaf 911196409186092210183895384112) (leaf 4440477))))) (.fork (.fork (.fork (.fork (leaf 57072417) (leaf 131403384938543)) (.fork (leaf 66526963769429) (leaf 70926621089889))) (.fork (.fork (leaf 85216110796819) (leaf 56154801)) (.fork (leaf 45099130993) (leaf 62127843434573)))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 57990033)) (.fork (leaf 4489645) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4522453) (leaf 66528037642341)) (.fork (leaf 53286355050) (.fork (leaf 118209782145159) (leaf 55630449))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524279136309) (leaf 438945358537)) (.fork (leaf 4489713) (leaf 97318390276241))) (.fork (.fork (leaf 67626072694811) (leaf 107212249784323)) (.fork (leaf 127008827564131) (leaf 4538849)))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 72019286745091)) (.fork (leaf 4440571) (leaf 4555237))) (.fork (.fork (leaf 4538773) (leaf 454113813233)) (.fork (leaf 42334217674757) (leaf 625))))) (.fork (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 21442020302851)) (.fork (leaf 141304224686305) (leaf 62126769446957))) (.fork (.fork (leaf 136903762043093) (leaf 461630923525)) (.fork (leaf 140200686117047) (leaf 445120127705)))) (.fork (.fork (.fork (leaf 53331750395921) (leaf 1242968575382764907675556167798)) (.fork (leaf 127005338443943) (leaf 58219437))) (.fork (.fork (leaf 140204578889967) (leaf 70927023808609)) (.fork (leaf 136904835915945) (leaf 457335431929)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4571575) (leaf 649)) (.fork (leaf 85221748859011) (leaf 30239724216359))) (.fork (.fork (leaf 139104664461493) (leaf 577)) (.fork (leaf 4563499) (leaf 4522395)))) (.fork (.fork (.fork (leaf 56875785) (leaf 1109271653573455062323789299776)) (.fork (leaf 46734412161093) (leaf 133606435217507))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 55040553)) (.fork (leaf 4358443) (leaf 137996964618331))))) (.fork (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 58384737)) (.fork (leaf 72018481422339) (leaf 97318390292525))) (.fork (.fork (leaf 138005018534011) (leaf 97318389293101)) (.fork (leaf 125908377215173) (leaf 65427854876743)))) (.fork (.fork (.fork (leaf 4440501) (leaf 12644987756547)) (.fork (leaf 1064700371882249584611597336622) (leaf 141304358904033))) (.fork (.fork (leaf 62125695688749) (leaf 4473303)) (.fork (leaf 86322064891931) (.fork (leaf 106115557138605) (leaf 4366867)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46173003905) (leaf 443777786579)) (.fork (leaf 124806046703747) (leaf 58039191))) (.fork (.fork (leaf 4555261) (leaf 643)) (.fork (leaf 53762445) (leaf 4440525)))) (.fork (.fork (.fork (leaf 138005287166179) (leaf 57629541)) (.fork (leaf 4465183) (leaf 140203907735783))) (.fork (.fork (leaf 120406926254107) (leaf 464584073995)) (.fork (leaf 47380054034) (leaf 125909316690019))))) (.fork (.fork (.fork (.fork (leaf 54843921) (leaf 737863646672391243276268879882)) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 4571559) (leaf 58384705)) (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913)))) (.fork (.fork (.fork (leaf 633) (leaf 437468783299)) (.fork (leaf 112713163448397) (leaf 66528305913909))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 57432909)) (.fork (leaf 141303419248833) (leaf 99517815234611)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)) (.fork (leaf 132507057823917) (leaf 56515293))) (.fork (.fork (leaf 1105924) (leaf 1188490447982663666200514658400)) (.fork (leaf 4407695) (leaf 54499815)))) (.fork (.fork (.fork (leaf 931005867666333557036501762104) (leaf 7129)) (.fork (leaf 1262776220732490710621275799678) (leaf 70926889590881))) (.fork (.fork (leaf 85218258296859) (leaf 16079760531812474907)) (.fork (leaf 136904835899561) (leaf 871577492225609516479219892256))))) (.fork (.fork (.fork (.fork (leaf 657) (leaf 33538661785629)) (.fork (leaf 473711993635) (leaf 103916265447477))) (.fork (.fork (leaf 138003542139035) (leaf 109410601984131)) (.fork (leaf 112705378295877) (leaf 1223157303181730225354450518126)))) (.fork (.fork (.fork (leaf 56924943) (leaf 4489665)) (.fork (leaf 49259331630) (leaf 55531042086981))) (.fork (.fork (leaf 4456849) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 4555257) (leaf 4473257))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,118368613908542942973959,984185451737702101558333459,120139825651574157971477,984185451792022408108281879,120139825651606370488345,212692057483930019773614647058216423451,15575365796859935,127596536662731886646,955101107435453978611772,3961659608259595000986059673662,958347734392426859696191,1611688953327247546187051329411645689663552,14383355602767937,127596536630518583372,116292382422731106390093,8451416384296620163979120720,2520761214370643857659362973193361171407852240965736,8451416384296690532723298410,559878120757257931113495510918467722,212692057335377215059296949878408515727,126803903128046243993,122368679916897112225,3822993396831870252159535780002,4001278522268382470115626193059,36775956644,38386765989,38923702438,40534511783,43219194024,44830003369,45366939818,49125494955,51273240748,51810177197,52884050094,53420986543,53957922992,54494859441,55568732338,56105668787,56642605236,57179541685,57716478134,58253414583,59327287480,59864223929,60401160378,62548906171,64159715516,64696651965,66307461310,66844397759,68992143552,170744811713,965146494490694926831810,968393193505261845844163,971639856491031745892548,1895449268421,1901354979526,1907260625095,69233787912823995730329813979354,127989809984170758364,70363060031578063471875343061222,15624128417435893,15575371702440182,1038482444534174224814329,8507328170868614942659023124,8451416384314775299976958239,303476245283290184458277189,955101557795416715661638,7986187283418701674301198663,65443329059914051002731759505741,1761687081294,534384122154074030099481116688617810,146848911699,120541450580,120540664150,1439801270833192475938840372119165069064391943890276703,146312696160,170726461793,150605435234,148996395363,145238757732,133428187494,146312434023,147384996200,955102134256169019085162,281811264703101614960239757234191733099,129132171629,133426352494,114098213233,88065688506734300762017215771376346345883749060985,121467850038112489850,118260847290719539580,121467608145554379138,117432083801528930700,281815159004974887521045105129060307356,121503834853592469926,1344012992422486294958008871585589908982561201649193394,244597424051107799771622916636940865984,4586566354429101257452281882572462297555,252573684006177816238196290913606439380,4377160610137801504031589335584487870934,4480886232084468780681088871228734804446,8153984033592630577723019745,89161234958923429303961611988374793111188594627048,1038603843585520562967038,38192495893652981771561370962235691834085887]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 59112295014789743992697575088718706147108172711186290115780289538482687617985091477643424274434812261834245469409870835057008550307497362047342455977492399813864286646850807665086725997454016023954387555915207733214326512828540949574897815976202345792244094305481535558778285924567840903470410349920291897847309631635126612743191166374664066866683672539891083881827320616588478502200324236078585045731508599635495390381696147989142065535297856271654250750345411574967021750747433706424222807083456834086683473885655899757389993491914400306658920977787004323724750119901134522153009444275315062223858376629616656987939841465756206118022881088046362898216518360283168886776641598731731029573284636565414803181044363717789156763522715045284507349802192829202509692864565772992272672762204344622167935929072569860420130161782542346648105434053402122084503876497055407987601979201520583465055079510488918319960684827775983229526106301657316819821011594247539268775722089700641545079372095671188297675179587380931774683338039476511397618295575371181465327215735712517871821685583405543140574055174401778984909235378355259494694598307163536365027883372248215299221496106190399613174132900371617584045593888708497940422150220296703823819889006499747546728195563017647588412412288806026460856282105633792853886042264999353561114587062070247399169714086944139879685860371165616308911633575446646194318014604149384735447286396433945252713504366402298207985161350857396394835295291493024022052048254622439493909532471059518546769540357748199730515411095551612133263637222799799097180668484465561904960494248250429954258857750337163759783807279275016636942872012697194631037362476034764141499965366169245114708934626861533649123518323838798075181936302579665961888899279744613806642822023231208145805586638099525146777368418987969531262327370098543012693502131315706263519059771667147317022158979049957040466428267106541377614562303230093273568867974502740385981175118565969562999953480791568331642336015437779049420255954866585069696846613723987598709677772158261464805793415740143720717210951023274279521101981027073596405681505300977383714058208810454361575286904286810617600353098382120630744515719667195598171907383370494947657234036591253714144492742634391467109778027597943532812000609893938644675733860030246071865543789673602721981605119478458158579040093852378185216541591525054762667328579162859457065518340720220042448795522591995191819735783073925563573082707956466227541360068517211503094176815044706654287148249037420237788256696913687750689342423270889160301394595748170185250525095900877292355932409857837424360610846219762554379606066561061243178863476545519612146687755050717286017974814498577401488011010159255907124000222830357146509561362222386900317160855415228531500935244055667508691148242288521553480127903010486279015934436611139575494791639414739433114560660799535741604990293090494695135902462962476482155799079802841457794840727891877408055371369199258484618752212945176173648843265638897050683707110134280913997370472419355412910907664237623526086936819939153395653360170673277022718543887562117261144110950146117996571476651493222297285340712231333076628740964085282429288213050638390210364182037584797624838053352956363718)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4646865466015383120349840965525550502402,281815158975264327168581929053797487175,148461097544,150606221899,9530754214083876133330598719583571904770591255290765798614446328877681,3644632100508856551023087981178,328339924373105307060460657119346496123,15324652449206914,1797660381829,15320253865824903,1798735696533,311057201673539447808240220712296157847,148997968536,1846523040412,121503641340619854495,1834710438560,15223485031092905,14634074856264362,1786386158252,14682447462109870,337644682622688423273093138116352283312,121467801659600868017,15421421283807923,123125328636371276473,15131114779873978,119089606531404501693,126764729727234609854,38682501290526603175637321275183071092642500,147386503881,730416145139295392617681729139864373028979547398476490,70581075010332554258768285504206,147386045147,123954087878666982110,133428318943,148458738424,147386438393,14928779943711484,122296565148254540541,127161046494980150015,1051739115552189626389248,8398524109233535368553403138,8345329897430965788102202115,65661221013938113306664101843716,126372767029025149701,8371927150906203168004215558,38682441475266792854423040603865357403099921,8451413137669663191098037026,38944454999495923014058473184826153,1041729071504341245629228,121503834854666343214,126764681347112178479,4971874301383395579727426818864,8451413137669733559842214706,244591987909763624186192053007472300851,121936281575574475572,150607008565,3367337155829698736964179202870,68800059097207241285037682955064,90989004122520579011160741663113041916900956967737,69235813985132034476676201386811,20402606911,1870148244288,69235813985132070505473220350786,70581075010332608579074835452742,15623750214062921,145237971793,120674974606304744275,69235813991036703948119510979416,4692738435204877347167925724912848835418,65443336313468968690506807743324,133427139421,11374692336923245319910532005471452449430049636,14730843690865509,135576195942,69235815202176403069772645077864,69235818830280045900932190638955,4498792517521652513444419076240152007542,147387618167,14590089022247800,297767761025218769955777777254577214331,15623756119839612,121900248380509000573,4179563652427549416711757435774,329669233399475295934678516137870136194,244597423456874819511909412645270721411,25962682735907564155162430087795592,46710264713,32534807464790994680689261532156810,148457952139,36696155470342062293791609068263752348046229,14827588903342998,127596536656289436571,249914985150582943811691784691282252701,35861911382346078796625172526751632570028965,36696158793655678444068371104450788408267686,127596536630517535659,36707047164783150582437720865122922616951724,1038482426519775446143919,244597423575720690355786573903255999409,2635308834400125780231226743732519950226355,24015571421208787734643801228252087,7959590915387179832457663416,118657212436976702394,36997412994932236559293698757727165,1798197318590,314843287451682364179987028236702886542369756105,1785849222090,1791754802123,1051739561584473791108044,301819652241779611036573086726936753154423886813,4646336825053666954309271387596708221919,116157129663065461730,1864239780838,8451390411280832438460290037,1845984662519,1038482372476579113145336,196739374185455023465907422772568724473,1845986104314,1857798706171,4615764905906974142465186883879851627518,3070233959825051595828613551103]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 13918672899361098457179155830818656371782157228714707022827922133280634626152259987380164153725251839306296536597626819722149858018449305729646998983881650221826055315015753982354848771645563018498028996385336114850039972603329918563317945868089564828858154844460646983376536489715813536515341907572204982148836697591125728726183180819708935376211544846824810873935547364529369771861164590687030523148343450522558837414614860495263472676888325635081757114376638857949711391423235132093139892823857919152518461293891198595759255092458990320760599191511939405161452586605101391497170417749296964055110458466099980163261743318331204819787258658700954795668296185038010289846668309519573621279974119242506681998207180638499754598211625409264101319980627110366678269429390063885264909150913698701549183900430362414618091670807341132976191272273888036310779367641175026083321570211390183169478308573396268203883258866874854123261950939004776647078960180879656018466040839558591490643438059539406843610034638938114724514101683833484984270393155138592169861898729241179001486977771186092679547266602793671775636226708469755681308755195683632185170525669473720525822358514014284031730735631035596244008782575087657035320629141016207969437920723838829427645835640530444388212521539692358776327712363056637067723558727952236212541112475062768214643839817236061424798501906542918891460667306519719577444832178863576786872701219949249266419124469181357029205105663799645591271861060264997404969334351165979444143271737761753043087054521995939038957710510381314499945312555469033112276242578860755239763416958473375019476199414825308420687465043784080539172660146710834733298486660674131760907019264808711182764135777874897836256816262111219172570411632713502064021842374877086548727374631600719319621768173554743307317544840246741490325153671725668923751670241302646454079386567323958727069894049683525686593798396895893219511570388972099722868238423060359473497587099388270040167802107917789417544393082001205276524215553703437860666882296144440813531578801390861774689887468448237352229844484605073414174767020850217482320469398907235848412274461662311528856915448355052039416305221064658318269338537009825604920187685918713539422127975318821827662741198645881897694573652843589987344746383075290440046710075778792587833119606942992914325826425798256986582264799985311769157777638436944979170935515535071395620321643821643384652515548818819054308480644905283791321090831736583768217861821365503142330170940213827949108039992278535654408102911344366798879591488106762121180857135928046655256881995782581111490012474009663284438026802313436038477759083548055080198388325806586021172667645410635931388857440123903109800748192113228940387557452169433481487276411693394671938346804539192420008695279837363457112006416820589968530798216774226954914484256142056739240908116197306695295174074537497555436476457369121541835548411422748519965836924377683218477758096309449102068261002578281890317990255572826311234916799075387482845339439088199597375607897567220452882900640284880871369208590416415135912067137440530712496837580160048554792365006971770018038081288269268314268683352504905006905801108055677877555806024814970795317076967409443559001119570158599376984429554520555529462974146696506934700702711064272101810263517298992)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [730416145139295398599856786899428540779917382645847045,14808364562631199524194012085828302203164726282,2852329912262680086762054226955,244597423456874819511891398246761239564,1031694024579704590013455,30506536735829361033118341839623187,36843219267795362675362925625846765180785704,30506011840789485154589468643824686,7932994252207748413214790709,3070233959825051595828614075446,8451637450077511537241461818,8207659807780135383183833690955486638293357638,961890536075294134080588,4991683760158820886944415487053,25151445798269497118827035401327695,302755777152101763892436112452510478158272762966,128386078372599272537,302755777152102412929543429305964044470313915488,11355677373321278302341091785894987940958942571248912591606362772619,11135179762640236692692325915432302973291255965254012889917649163405,1377623211850386526378156541195948244702372,283144549279841255679351079270186554533,4575714142308998702820921644198,147385455783,559878120757249813249022404493907119,135574623408,281811264752620426343080500554430125235,11169735358344164603151325450642914913081583110571489329485682152641,4338039321449963725856814863554,3961699507091521129016755229893,4337971620718603565688125330630,536268841298041063501850345748927691,148459984082,123918058931033347284,4912455596463784758257938601173,225978739130287441632479847558395630810,303472702211391326654403807,303467979844908465599124708,8451637449356935600889205989,38682441475266792854423040459743572257477862,2931588308253025844315112641768,29857420400348812579478538015905001,27585869709377320450984302746440940,30506536735829361033118351235912941,37970849813664483375029323816408304,25962603507745049944881226211824881,29857420399141067405525622757692658,36348603640773775629367404450026739,24015403004543931401038843736167668,38433018487753313394195782588405443281425653,25962752096817538778953089885312247,36348613544294089912409603643020536,32291319492581300620417374741435642,25962742118342495460176383590798587,3961659608259324778411347678461,4912437462133768681051288769790,4516285764802221305012859180287,236621000826574076888484617188686304513,3644650234838908665829292250370,3248480404358026903089244673283,3486193907448908483640414967044,3486193907448872446047302980869,3644650234838872628229737813254,3644650234838908665822849799431,332327446071478709594743429250420479240,3723878398533908756916214699273,3723869935610413541557664486666,3367337155829698736967937299723,3486193907448908483642564023564,3486156430305742534773857850637,3486193907448908474844321944846,4120135278462438794663798773007,4991683760158784831759117456656,4991683760158820886948710454545,288462110706147077643479683010251003154,3723878398533908756920509666580,4516285765982939033117445461269,4516285765982939033116906624278,4654951975344502349295367427351,4654951976229964090230272890136,4753961791930654664802058638617,4753999269073784576075503768858,4753999269073820604872522732827,4753999269073820613670763238684,4635142517454610866992379991325,4635142516864261006841076127006,4991675297235325671585865274655,273838817444890227954842297307277169952,3723878398533872701730916668705,4338039321449963725853593113890,4120096588261364548656664417571,4338039321449963725856814339364,3961620920271913868842934474021,3961659608259595000986596676902,198068764628744099781425390340964422951,4833217762395335503445597885736,4120135278462438794664872777001,4674732419752592854441660257578,4575694797429831507103957062955,4753999269073820613668615755052,4753999269073820613670764811565,4912455596463820795857493038382,4912455596463820787054957565231,4912455596463820795857494086960,4912455596463820795851050587441,203386325649000752713786837833012024626,3387146614605051960198850876723,3387146614605051960202073675060,4753961791930654664802059719989,29856945013239396743135804331038006,11107018054345552226680508951688139331301643577,27585275498158020602459598824805690,10883939814321707678706251463424657362205644091,8451637450077511537240413503,1762224018754,1774036620611,1810011362628,1810548299077,1834173502790,1881960846663,1894310384968,5486784809631421341623958738249,44785719597174923942692205560665418,44461201043516497215909049540089163,44947978874004137306083783570953548,44461379309302662587322272380753229,44785977091124784314196519618745678,45435113311025921607346067968169295,44461557650050641426996599906440528,42999599746691952033254819246708049,38803181887362579871762539768573828396356946,578212002633638396551788109022762323,578212081861802091551879200240178516,4736722380576216223084564762222084166997,38803245693227757678421519636638503999542614,146312369495,146312959320,5397653126802873961831221794138,44217812128272677170821682524656988,44217990394058842542234905365321054,44218069622222537542325996582737248,44218049870799285927118155486926178,44218168734806821381909232891008356,528804429274476887153904025895802215,7883151592712914041070687594,7932993661911929258416117100,118260847289645667694,145236661615,145238496624,145238889841,145239807346,43893293574614250444038526504080756,43893650181148394655126076870432118,359576944572955039761373216648038552952,150606681465,150605960570,150606157179,5556109451831402637018309694845,45515886342906384077954306606962047,45516064608692549449367529447626113,147386570114,147387553155,44542588175880964269109152603313541,148459918726,148457887111,148458673544,148458935689,148459722122,148459853195,148461032844,44867027501375695995801217406473614,44867086978116139380684467528078736,148998231441,45029286778204909359192795416761747,45029346254945352744076045538366869,4482841781572202090898263411151802996118,125539552712201344408,126332283006326478233,69235813992955435547764557419932,558093268712135992523297119877666206,127989809983096886687,8615846824533484254498002336,118693294010553800097,119053577582696928675,123125280256248845733,36843219267795729181776880734129774940722601,554523564621892117937061686239761835,554523564621893003380777224298436013,37202557447264359055945085551459665806038448,2528407556567705457218744265723780476716254035547570,124710789224084608435,125539504332078912949,4586521565243464228630873813984763254200,125503519518209742265,125539552713275217338,4586521565253371375722615702271308928445,127125013299914675647,127989761602974455232,532536491686423344079410922740880835,119053577583770801605,119089610778836276679,120710959421247788488,536106255205041478798066194369844681,7991968198422224904444122571,543245722806648752593635213037376974,120711007801370219985,120674974607915554259,120711007802981029333,8100778310805555430850565592,4453598765664926688139461968050586981850,298786750894781312776087301023970678516867601886,3049092192575986951805936803254530428999136,2967424424514961720574726897470906058249699,2989202495997901782236382872346539223782886,3010980567480841843898038847222172389316073,3021869603222311874728866834659988972082668,368213356108491385600665750834849158638,362231830127459264172598619063587608049,364890286119029095918406233184148297204,27422946894268903300566948704785910,304413576891686011279253352534727824889,34401264526975211570229864595396091,34401264526975211570229864594413053,281815159004980933183323050757121480191]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 26316993388245089617466570168044835876205792780332277418838529109480591045822970327245417381741296170125794825916744096274694349840608340730820254167264819896951860407552375105384189419128764140406420115760710230365642443017436129745899955723164411874876899171423644141911171473879053164891801713138414535980733442678686524634295827726589260404482212664446489298931514503191221334992791654824143500971959327736929404053666882902971430361301422138930288285633849044662825377085886054053189901767302869762682313093695082292441011745373815637774888939709659969703118443339794714671784466720277137358340804489637846578146131554075924396860213277481443446779254685880314950583770668753853129535336561024570943273960893996125682875410332022647313440142022049790294735203146840333853703610350011499514586473532344282200046763267813000832190176515158044970847215228663963793399406449892473148804195506001560283678036275095697730387357282245886142780478043265896325201506101901055599824562503555700495983842213398020767651746565619676582638843785962168568205538007248869645702473786125823764055352937195181501591327594574692768457784613712578765120528514095942622158792460110205029786055970090383062677747129909795141027965152347246711384862988791137763065447068231766174403188009948311156311742677343511177738371022906859121732733713782734121729181875962335778936331400431623678160722535581417420733700941119909171343383237841979694431235116916822022955238899189041557871843819700873446776534214709748475762274290904953149264392753795832863337229372548659126476684922586951471352515969377682467523940081176295053585677395957308950871017995408738686559108959338878393680607261715754901503734803522579995025083776361492469030659419388211016475220291307947591656222423366702971269771712868509773291234470613572176238952647257757825064155937708022999792080257907707826695185682847101832613361457731791658693563354765385885358393308454741537211765744405812214421757081727700674324080288837406609562591277947317928689895917173131324351037855454657255935669780939820550320514082363904973079531102871756571006152607209150628390800888121302847437736825675349842473385560894584448503716166942491275827260849477946996706616314468955953647330766864049671010832243877813596907479575348258361484850197737766889414549382926686097189093182330251547690520019634787436880048986259652310559966830368957478474325121913917201242498096129333442479881867938603945783469157102233989752587318422335077671109023564609043350374641911580381911819685737817393428973227785984086100741695425230887683872716022966417163855624945976830835324222960864752411975707178987514775053738695051599351742100234365179185532256278118335888666938766306969022556203075065831933930982816278754397899650728901981618358064447848907605026555421869520542664441482931928161400413205814225783843064890358356968898062767442192882132139575844196216929373704560584670749464774746240878352147118152036735811561737630851463725947396549144124363226486769890415138246446380822830848330380331661955847641643535945235584933675013609663284556589875989396968081938781273722690699259217784516315151052270648812015686877026151924096256462094908493115679424928801765753835203943463747482860196216151230369046813830328367580129245169140638052467649019101394488333015610490208195655687063819051573616384940568902074068495171642311518027364428156489991467243261082299237226471098328833284371049544758642933687940365822881406783607966693395529260124364233784959702554386550535046148014602857917517767854425991464997660836688465582913125924531266569978308812464041099018585106082603398054328932479473715570362560758866819930273654877033223093344615456997356270902475555959672211441413639838060389818733067541444355891966882482613152150441899779457979530394585274903639350128015811340933009710455059336875233014)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [34401264526975211516177872167638529,34401264523347696187571036261455362,34400789154372610601545474997753348,32291636405231357677767748917237254,40080557174451183692190109838808584,40080557174451331428278888808519177,36348613544294975410179332346222091,36186334530542978556260243550869005,36348613544294975356125141701498383,36348613544294975410179333151954449,36835133924360283479665662222243347,37808897577396936539983683141572117,34238985495089327314007140776121879,34238985495089327422093531833013784,40729594281769365617581106336044570,40080527450592056827302591338059292,25962752021863695240988312292726304,25962752021863695186934120842270242,25962752021862809743218582783792676,25962752021863695240988311486993958,38620203875945421084130078857467432,1611646414137130074417645222943598145803820,36835133924361464071286379633546798,40729594281769217737377141439010351,32940435828060668482454060588439089,220661827365028850651958753277446886963,4912454387537766925862673225269,2983762629694529639861422054052716298442295,366887292624202845604939561667837630009,3005544026357473576047363135114132470994491,3049100169323353699370675084865398802060861,2983765954874533514385707160238499305461311,2940209811908653391062395210487232974394945,38803229741518084215638617454737763683702339,2967429076082324593615180072895991424292422,2967429742644047912125308513112351477241420,2967432401262328468139465179081774431311439,2814930727371633718759206087874850406602322,2891153977561923934575001999939566485968472,2891159294473986312073595172158340036367963,3021877579969678622293605116270857345144417,169496124042916973231889784417352586851,212681753306747125441132805437084669544,1312281020086024712950247761180644427929194,730414683503842707470013374334550686873569741094622828,730416145139295399929084812394907570286338637953078896,294816733641491485062033289065175746039179744896,2047259024915776499853330042610937665066629,2447661063330048512720323292452462393123468067575434,1860289489322532846427504429430705442825980462496075340136562693429975322823071410,87876359228822973338559290498475807836444651610101111237400025213540029,8533844406189608695457748675,92122550828898365422658803624635074373797439013645040269938789483386576,166461458640625722376684604467534562948403269432100528428759,1807661689774316348168214275873845123880669,35988370805846098837042130845093833505609438,28558850972219444088855929193076450,37970938956228087074861534895806181,729932077483438028903725846162695687247300849969504348696863522009745823466,1051738321682768973371123,961889959614541830657782,69909257002875334939249959606011,8615847119681389467405227772,317876188716927786579346616863273541070505809661,68344497162750221343874805241600,29856974733472189069246165476153091,317876058045839865010221306329915910777189340932,11386941959910381217142036200363577600791307502719480924194841138952,118693197253530556169,34401432883192891425335827228759819,35988370805846098837042130845093833505609484,281816538684202956582497904731472631565,281816538684202956434923952141796218638,8534839054684247048303482644,1051739150345100408493846,4736713131391332170481079675160967386903,7991961705168306560635377432,8151539913357442009743169307,572681550304903623136531133438465829,536169201980159061814284265038386982,35988370805846138451123387977271426370606887,70580908382810644895949970020138,40242687687381390667784776989447981,559878120758468183801602772959041331,1393962083591657975272665940582864705296181,366887455121130308600791643515655132983,2989207147565264664949718650439538203858747,38944752140164938215969236926338877,6100630836158211788224633481120053987104571538526091009686672108061282002900800,212686864563100137711684613937781184321,559878120776602071095822210579633986,3644632099475280368362979759939,281815159470450015470008697354968143684,297767842768886324823196557418796848967,38944762012252738395109119047931723,3353851806806128315907097329452685783853146037321876851685045104543750777223948670779627342,8425041082045989695397926735,565394975812547989158280073147684690,3383846868002744626066168277475396071565072764266622874960100732278614,38944762012252738395126713922525016,3010980567156293577258751758876491555903322,281815159004983351772886099363722729307,8424816769656296485252339548,8478009210553350222332925791,112692685562221422453917425194896618833640752834509375247128420,29856974723800044138097053927774054,169496773159262127252953691915801761644,529029348126754341461529853692057453,11026576461857120903357185760017601541312350792989767454829368678258,1041729107541934894618483,29856974723800044570458011318130548,7965365337064718327587018613,1048517509358860717889398,576495772315336434556851234006439799,20188254482696649509584547267822051033286176756401543036,38803245693227757678420338630653635521320830,29856826167367962137818616701556607,69909253375505382526183864833922,11419244798079607619054818774003908577789777810,45516262685145530441803490733234067,28558850972219444088855920334706581,27585225986601521151303505958016918,329669314529093158654852810641228863385,93319401991470221366436449314124325279298356934761067084033716568299421,317876188718921790901629089601302459705138780063,36348613544293647100473243922864032,36348613544294089912407404619765667,1679253699093487605404628431961561347854272781555177382,570911811031784087508575155484432295,3383846875434906649537099164800042912073961223381600277235008123541418,6277775275733387951613925712262623883757730664175192905643,32535520538807575872707520401250220,4763902792930310916362976630702,38803245692984348953718776250015560152553394,10397712945570617615947055018332961264727055850198551074739,4736716538915394298952778425544968345526,570911811031784087796875900380321719,129130600376,38803245692984348953718776664379711219472313,38803245692984348953718776105847593370556347,4736724327756878534389210805982197094335,2967432401262328474184094277154920304842688,2967432401262328474184832146917868686907329,570911811031785120832488057880516548,570911811031784087796805531636144071,3169280043742926342063968491465,570911751599765191739505286534174668,38803245692984348947671785824559403101493197,8533845291507447745933613008,5546280896577899459006290204625,24086198779155688579583142302613538644418205650,29856964820279730161315023364265940,739760164281273416682243886332092822106389744744524995646872232214682245080,175401517386083552689561918865833988542398756394970,38803229740544459223974146615461553366276059,2444758685671766988259721782066578458515420,24665990914442893041162545829457291687306368989,111085747517962432178375463102555456231118549840726582411827166,38803229741518044597930287319503132826179551,300704261042332467211768688625004167275751774177,7879799745257247265131698146,7880733741073656192465737699,212684349544316538607043684842809104356,25962445012733952466680137309919205,65442650848543003074790019930089,40242836246230734011486512979810282,4753999269073820604871717427180,25962128087993308903481781278218221,40242836246230733993472114470328303,362234994718233369408034506071582578673,40242836246226749388602029670438898,366887292782708737477606301156369897460,2967429076082324603288062675563905038325749,302755973156740007031967831052502108107180185595,3021869602897763608088399082635996689438717,38802293976206368020737975903838248289802239]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3784079094083973379625571185393275097525511337132813764331147593817312531730130244563159686752540235097432331070850004077838845130974226848831549301014216301818960243297706682312262838174270762216342279546682884628911103113591762778096020247211234004223592846719484441340154374078491109729018755028939237047836935733676547416400832902362578133568136487649154432327233272767143357072059450288212236313328929956285325216233027182377684621677752485022865200918653486741262821414438757613240236252868429836656045199043387131835237599611351519619838329854362003072977132875599581645029822677771574277622389515049685661389982901672625079413744683235394303210475240736616255604340504227003741264671721853866769280612314950059089696643761085620462934105843682476276763035719763118114506927053772502996485261274920742247363794206818883867023561696057401794665069641274152589568962745884211042729651597803414887968616807137335572933398041390625035787495485357779150471146010968678512653918025175530958445378150279775321292388619391185846684408737172655965305883846913451026485241333276728505375519176304190637803918724666945114686744379828406033750423679500240909504078869206242022064180050257210088278971034254723930308889829360319881429198019963619267924982350292207062690340745651683993663081080687129557102408054368457315476951179514560848653689734951603854093550374369038598155869838054394609977341572218155377914364669564433240177176254809576622019962125634979439918331147469572415674973771690472638192690078873253324694265119070259457966646911049113382518870298959191748596891098754469220526743259148780291380376316422586673011302359989388862338069286775079042552918880045673656131153287864184107274225379942989660641093286968194684757271896468696141165908108275286873173815490275217136564163290552959521875879913322927107527577327245951258199936015720350885885140029310962218667026915223729104108997068642478457454338560493911317627696552295074588558136641277754860563850018029402609955952949072536193051045273389722864725832752393099496582950899436680879276721875520879007952461432487718906002408349333141130891180843060253737390151559336714689778807978122308111578531565594366601977585059260033637001224573498130873336794390585384366820108091985019004951859103501306432377037017999594348463427620479311765641023098268349891328080560065803357251039924095225755351603963378332426171499463518296609834978058063117900357234617591637059974332278253264104415455341959291027740886697943290187885877606551867837555871298961254653893730370749139022374301108880057232782418142516027039494327199275796205865252290176969659848699475696652229229729132361381899272272307216994915143352958978198872827396841260079312401840002565189767244165103700776492125857384187883548326061813003509120619429504680523579898819786477628162382336475126864872043290075103728072285912379460360469083232906593004140690354527449693850094672850655235246914175307456440673446623905678085121681842672585815991841476129536373308351694993112848048879187967839177640115766314371169301400356303031907358989827711290459954472314971552378099636604738367769176344444642447095141146707391185544558782229339851847579398718267912951373240670135188282866069334742769655122088408141051519253278707232475402030216971751273205848051609437035957982840295751511481909529743781926681637978181120013951055192469661467194570182843959604126923844837628764419078662097191114451802081143199959711927934237723190444215624028817635156840031140876292686091135434658508520398183766576606061039372032414888804745438)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [40323728131241499334022461970913286,34400957517845468795921689612589064,2314082280026759870725047651201911092254729,7991961705168310958681954318,3971621164245424242339257260058,167569773160545334981703493672210564911232275665116433848356,281811264752620426343080500552014207025,2415138681991098910241917104952127580282267409422413,24309206231140994860516101056755233255442978896,69909260629505039908664060516434,5387824571549370783819202304083,281815159094112616011870430549858424924,265863530837507261644136817027384252517,24442983462457586809747188646730808072246564968,29856974723800339592255804840253554,3644650234838314113696827480180,362234832528289651517136359332399618166,3169205088866370713557492832375,2967430406040942752696154964602677319800953,36711271452165081139789704345824710348609659,29856905399157844589162622336112764,2967419105087613117273942953059006972074110,4736724327786591513478630894235364530309,8180580401732247608327215239,554506273035526762797588609878530185,37212167762996407806430302278387702566951051,88496438002167290946238427329868950788777284963387276490217904182237325,367550121552175152984178522314863155343,36997412994933269703086823033673873,6277859095411165738428906736566172373154893040637814347922,13364112482025311994312601148992771479673917780395671001243,559878120757253355600389289494288557,2480176932121796198720562977848577345961582596823258,36348613619248818948144110744541406,93547211823567016050057733042921903520351226271970,36348544258338844324355649970378982,244591987919657471765626453498810243303,244591987919657471765626490882205587688,4736722380605930410362078749169836005610,2472506591164687157612164326887615296999139970193645,38803229741518044597930287319514127942457582,32453915510862602248077800548440304,29856964829951874786206165306415346,2341300877963929563555027906858278920296696,29856974723800339790471362243762426,27585275504202649700521749582059772,3367343201196612512266693286142,27585077433796806905670514036087042,38803245692984348953718776574292325509273862,766338759793916995195297696270913834044454679795046668,2931567749430542671314674817293,297767842154857184857697456816582465806,4736724327756878534389499069343697639695,40242836246230734317731287641004304,90989004122527888791344183013264885447252287527186,218001829662727834747757170540064905491,1785882288252054406883970969004665204742421,367550365178822037176870511019734178070,4736722380437556057614031569266182363416,89116516775511461410398203816487503643487893352302294615674152319818013,5978698953047184130686914136072531871657589981175946674596321873716582614669598,6304193924464874483264543518479905441280138703368022496151863247969777744976159,33087939860211531470483875438206536146798366805515305301642834462434635491793508079904,33634315486150017771679974099500650839291543728998719541994906702673702322007472970017,271056585645387664695324690087238330343469892303902037248667277851381535792791758041094434,269067292699748518126703161094651046983068067700712646378905421943808897804741624538962211,278516434191534464327655423809440642944976734565862253010274237504778928247979758674090276,272548555354617024621790836831678792863771260756294080400988669782061014283829358167693605,33270065068857693570882574991971241044296092446676443381760191875847657768531496376614,89116516775511314290826280691157101242173286915367112299030647645772071,88496438002166604367281838615949246694523196161091774781126997388138792,32845106248683315336618942699853596283468065950633787861486357911217272456142857017641,33512898680385909704747507730324180907626393301557960821916668427065020804182147438890,34059274306324396005943606391618295600119570225041375062268740667304087634396112329003,6364974125912620489427004027371356033889442936044774276646314534596895723067693,51141424387140639822342575434563611979811445230571827484974528515581814616302393646,6242849656619893974716055381836543443053268658126579483492546695925124133132594,87876359228822139652004497268947795189029541839373341614061614352406835,37572784663285785039942471425247932521978164,523346077309943447490146571948538572341701964391085209989379587246457002431354672611505265640774019566411589752035638,52147883801577146322740273587936935662419652559913657595830599304609487772165708087,570911811031785120832593610996783418,5980508204441517196240407432713292620217797324686377025015010345666449709832509,29856974723800044570451415052884286,26611551472501694367971826265692480,25962752089563983969351706162403649,4199373111055454801342875605315,87876359228822139652004497268947795189029541839373341614061614352406852,3169280052007283877461758482758,3644646609242095474844290685257,51141425294306179644494279654987922883771126174966157468679020478101844691578362195,35536663516926800193920150494353749,7991961705168310958681954646,87903319175489290291799164284034814819703178983795882186542717962656087,65442653266394642308446415853912,739760164281274621983856795190216365512893210354108764308913019420806322521,1860289492856267420841390603229661974104005917731497425599747384652721640213420378,362235157135993127840170233060392802651,4437086614293658086721343986012,69691383182590831029883487754589,3169281252668782003083959245150,38803245692984348947674147368148181741640031,34401264583795167904051596503587168,38803245692984348947674147368062417686665569,4912455596463226243725028268386,30506536734620435123429530490542435,36348613582981044359705234965567844,160190554209719813444949550970515462501,29856974733472189069246165207652710,249909548939914123369570110705032141159,29856964820279730161315023095765352,32453885830527166577005508574845289,149014933851182473722185803473349849381484337659390917753424449223027081555685700098082001227582904683,1393956766192847453664284018181140706138476,1393962083348150193603015755314243566999917,126764632968600557934,69017936546041208619382311557487,27423036036832064224478404014086513,4536115777825355249546074102131,364893450630520635944731459762251274613,362234994638950804198923845641690585463,2891159294473837759268880926525352141461880,2967429076082324593615475382930757362555258,3010985219048204716938787332682023693621627,3005540701177430095905482099562093550934397,2814930727371564394117006106579456055646590,2891153977561854609932802018644172135012735,294851338997077876820013660409253127139211975040,3169243775968373949579543353729,4912455596463262281318677256579,4991682551232442757785551804805,122303661810090528225743513374509209991,6277775275733387951613925712262623883314972777609144670601,64551319513147819960320678533514,1220796502510061102233334975871268508247946067124581429689711464387532758411417113597552672213528916105617,5897282640302169850296318012787710671202126739015790721916574495455884144122258,6242849656673818804564028625044003938134856256382755528246981238617818555062682,1806953185969250294724614314168685574319633322132100672682001699096225505328875611568330180601216866717,28762305956784385697936629517373637761978643677108039413887175203443904069050945277118749186463,28558900521253972311823613499906465,40242836246231324739649037546199458,32453915541088109462127916481747363,8533844848983805534306933157,230320499816106921688640147337870977432163535978946371486998431320990357360293275548435430923934120,6385625144981971500789522726386801644924338811495674390909825886561877882935727,40242836246231619959664596086069685,532536452062670680318249906347284918,294816733641491485061964379703125873020496878008,2415141491906775321844655098489443294127148486465977,294816733641491485061964379703125873020496878012,52141868038813632993607873574504768577872367496995651299900183543017709707129362877,3432042894066666027194764657928679502472918414630356045369767231136019359061745405693893056,5979603578744324332779322170678746557554100992661340843182336149720824436333003,6366613097569366904224533774299085411068969821782017853058645044530774502644173,779403795321929218406076773707811435924040530195631921298149599674900781518,4362538858765541620091906663884242655696,35988370805846098837042130845093833505610193,165382447064116284650793756970112257253314422897690493950422,27720473542678684917612228050739206290564836366930212039546319075568359897,1041729053478947349436893,787002537184715168700013910290527902531313334807402872064368314304610539998,4157626258095916227459482949179834709410203489506200960456101660445056198976313825,96058703042302358829685936347858253098478415171614405362076560063044079,3049084216640055236460821452539610069572081,24665990920427745792970289903944241071243270646,362234426345247027546482342635132525048,90195381303095714107065505057322398806741865778937442528762362,1393966071032206892333433952576040139659774,24309168108215920090025241142576135859923425791]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3148728018913014904629054271963578971893241309878276507204412345387650573803083603429549465478788142149510880912337365222807629896413171558486783293947918380833310342078851677475186830153923593325898788700967822147587734200892423643241012160919576699901170161660514472743434847842881492638224704710476028404531034103798951907153137973107275778864672648907334769988941371868091423918220939068797891197324634765107267496734213250700308180258107195636238638374952493944897466427472881890960819727992201008205320601637570907727329108595404261580499307230072749342260932288487409212310440150543343129702061100277833448059001519250550053737845607083588394342530281293104569890164996056778242208083264685838527380970996967158367979589997894306455106428449361822432927428954820014410785863004674683711331709484212729984315469290475425831509310424032615854611605731105902338478794972170443937819101062101077200519553712695988369124073721147194613677026047751658461347367815044307936771313630633473274063547537924795592848962701067795219125616841916630523644955149566745291817614538010953224388265011538560983320790092333452935148690665000903354187124585471107929169838635563785130539731381842855833346047065220940257993468121805455909088362704358299688271591203657856120124512872659887526898024544655605943905641340110488148546306359082862613817392136751449924858148156605887462119392007163472725069355642597581322704280986185938052169874519311402106460374712374165572280826176113393318357252483012273309162259083275099411118138038940221306594752801201883656555979448289588820817989773079814357904211112326895119329336163431728081139638912147040945692864899481510520869487357186082685907659868816112357682506977058504003517201619353003830096255077582856176130633009308374462502540879201659182722123028792837918779545781220178859407798360321380937580207778436563163490571352899755111873892781154942932413443455460315769259253046981173038734326947490013403541870598422367031730425433594813287185731703750767151769095036117017524107541284201734493300043883437877313861222644182805403046515125652192441273065589027026201575289541332589803371066249096998721989594490037165046856958089844965546314281281411207199180532492808298481577219702469456859417632656667531157846953076814563234768298904396451102694204846706870439055316324797873145416872417017837626934948813706194533059621328359912496330672789714869836475441271812390510841211601389515626523620695311964648168011641337277337330644278132346253992339699536968854963360366665748193712959859771486046171106734894856948999865133919043209508676511366772119112569354309841837390224838228432610556349638422986838538405693861646409481325631986413136231674204485480037562061330221285929022003117411518109591838125269844979209246756090834299531879519782158903218831685435255763184380660667676772246593659690698133840793904135861127952025263906885299761910662246519690687539143615068284388724741862046315097133007295014690577183913403234078149652710192677212363697118289441674147443353057168825959528993047897282659070554847364777181585802873165030939622667661053177617131294752249862727772157196003504373123533995058734946401605591092765011060403325078895804954965696591281912063433225667682948305895368540489750289853197141817909168235796464948388474643329482415602884037224499692016548303847170968330193712146451733888754572410011051266986155490793225918878134411078396259775845027397089869799039717262238966323036773322596076712466323018942213931276610764103027774945119542258249981766183661783223390948814797501212596460752634593389899317085408117914211611694543275355366620769271860428373178898376626929605705289843579968681)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2967427747260402916223941404964564476467712,11419293827322253657708513373811359311058049541,11010178381725551038460144660317675635588444486701069474310,745384844908838507618057089486756044506302605077617159,2967430407258055697222784023499687776328200,2967430405716394486055687212578685037156874,24309140885626566414948165253199162035877812747,281815159173340778526134768151724005900,30506011840789780536677429768100365,1631361387635002802742304345586505555779840617553238542,2967432401262328468137103725624361966475791,33087939860208881199885061754405929878756291133076506015374148614381020815896564832784,6121629813199539090522628797960561570258995264570506110402403971051183585466897,33634315486147367501081160415700044571249468056559920255726220854620087646110529722898,276029635810154567880827739312252137372936131268303968639486111992686924225203559569922579,275034989337334994596516974815958495692735218966709273204605184038900605231178492818856468,754755771936082955592252488211958809302206620000746515860292767189133531669,3453610357190329169648682065817326779707174589337728467654383385788764890326997527,50644907908380047362493598346805677901180425669879079445480893143338074603127937560,2220494057455114607697494595218864794133460035395039537138747941904147794648102813864703400473,3399113563658872521098182126098641996440837308751520920822500976405076693758636261254470170,414929535835346620541980177884738706413498914328910456265665299044940593919234242877979,749588251079098358112930933454461369789091209914969320496019311886071863836,410815622592353936822379893945894505876236723069905757749984181402225254055651634682397,2967432401262328458466435182585465026746911,367550689291269701597495466811256314401,27585275498158020602459598824315426,421299992245101963597774311313279294410725755337803535704358558253,29856964829951874786206165037914670,40242836246231324685605836648913456,200601983772383734989459049751810835769408929307185,36348613619257083251618719209003571,34401432944856372511155326750595636,40242836246231619887554211526122038,40891863462119040783928672781081144,11107018054346282472654402926087739025891891769,199141017445507029897238936951423518152067944716858,281815159004983351772832042964121524795,11010205320123730321662732990636512262117062784849701607996,2706087566719680980634855198963308071852605,170161873816160959698550340277606062656,329669314529127012267150834990901008961,372202663164069242732033835730715384386,329669314529127012267150881179784616515,124841914317340513584213154240400894546532938791741174884417665849397625399631548573129285,15106645492130122025074160206316448117977189218561981906230554480440528142589984844463360371846532959410763,51141424389459707588253260815170198302098283269346514599468830930264823684319517269,6242849656633378884563302665352003415504326810372299811613170379896163139689055,51141427103668325552008905107113514554152222861010994439972300185109937805181688424,244591987909753952336805178617969941098,418950548578543876159052127668044246914980428339315083153703216604446771851640952691309,32453915545923369748512685433428592,418950593064427209933827091296331096710218962937265973902835226851451606545439725296242,762066608475754258369543782391601979431680437387781608152711220737836423795,24309206231140994731761874490338382261711116917,11247091950312511912858591942907414856668004904467965088403503618681,69610461762047056290298302337990704174268919827633432843350158049543397745188779230289310372649761264962820386836034198160,15456547372544942168645538706327941535031360934476377861962356078937029430629357193878261461204944495418011,762066608475754258369543782391601979431680437387781608152711220737836423851,762066608500436826729361873023926517170040694962522646137214918688065559212,93547390332982419612670688378171710177963742698159,249905005610832218566351839765571738315,401345445245683846359700498630993634832251558053200596332784632871372569797135379307227,15308723945353777638312769769075665986814492465059608358409379668454953286738905170200589834180697885088663,1037271317131926767137256083189836424795301750089480800647146803028080151268891407279712862226928150902095367740324,38268557044264541959186552986165138938468047364227059579433365820710865809905725854673915589717713319746226736579138348944899287653298,37971087498152025915750356237786057,440733550672176362153259249356461444167187081048856347387586944338381682720890817381000883111287811969229459672686773066979863786483573393698470045842804157722742616401970830313,1921729255890670828456946013737006371009860254398884557763645522625916608389359290126164173628561434933914917359635123098485502853986997952317712725788436517812055766464513291300517385485786111]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1835474495062389966671185682752981559866041988658035886184631511253138776382361650758579570638704233663135572141591385568850517927096640920222946944479059009677359941052502832241636452889276587847363390561400786854580128266708112262288152895857752850073726989919748114090010727548818509829749873911177947466068770985419622218872567153771352194244128617592953607594383590615346826257215687596886045813961158095846269892762450657218572366573820823921020469021393450666502499514235938556083540228210909246980470748590446460302074358120678364377449079758651295362493890140439621189803132270138950263547364601731140377479120543737989665261844920203259332958944517207840275174711159207957194013372843037474051865335511592279179559109385051266157469766989726607665725990191456425606831189114190604135778342106466526929196849667020705974357297463605071028542656988424859509597796807737743029376097836011765165280852456488006208999768848306894523937571681562417434562848483636879410636020047618450487064753317342606251991747373540397758072994911293724865954188611446957664824048639569064252448165823026601362478825287383419696960674891073756598681400116548586255796802193163224154100407682523903081382050307807500984412711255287617197747608536180494701629869253509408077743373314217863625274336507434860757156552525601670445808106014061039508461240236957319868925698171584397164520185609115183353784145441081869202824483601435436875812876265350829342624262775211316783246740623179087863086966988055444561617870428378687381796918490833669016802178963343756969187305133033741360753532051040872292618539427389449400240832026509164927236668236706052474651745722134886109330915130426587241831489720304283524581064800064518683128146799163126886781244187937347150684926822540123880775675347117103019757915645921908036808072085317166432462528768417762435922590228280520328274590903252979726724362625809067486891099903686020522878184732815095181768403665138026495766312780384315916541526402574438849865719895061490793623624739067569500264084601749448342614696172463177795065531223995351283569677001556186630369663374197465909277906714381765588190724174468427473973648154970299528603221360164427247886995265719045416360634808774411622700679865646154353383621742046827764501221317225319806521436572906406885041938710950473319001108070856779728012975115753566065706196622728587896764297804321805739679591471657023405851314318405058892417787209329787633195681671283780393520337422952054319632612951330824048620839739055464079963506462921043843141503125504566885960181223296444978973992064649176362741237206316069916467826007631670869014942443588359692848036240704733132894682586641404442542903561152488787364477119577037319793476233559252388591715123071463867868672427710416190051412780531066170147258120980097716339809613385046339005428808734902717841696228811026348637794078365909884187115113551793421149987804486846549506082692012890228815920911647352860394009431646959478979313307550856456678897209258924290997794721502773755776816)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [6183169650506246366938868555661725201682712973468553575231302803114620666518592,10147649647678463426616468633794511112984213729381745974760721384629394455638180543531556539527433363229088835,1037277005062251303963399027311265684683413314699095546696623729295962193674990848109661086726052584747259131960392,4090930014695545618255311002236834470258730801371062546898337482622803544505425038,401345445245683846440596794281209035107462387352736466955430058381114740414766494358671,1027351073262290095348982517818267522706760614747516047224621449726987655880549742755067705955743726883771024252156,40242836246231324685605844165336332,1027351110012022372148863917966546627544231830852488650347106553157498998953074928800927101854180280100473207364980,1386347007908678403777502677251204971390068621711070473410944375,329669314529127011824483075406943395192,28115295886063643722726891209888165182861910040366802994940226462598780346839035441829457796478,172366331122981935285305160010627595616923726912132499415769939820825073729665102059438440500999698102478915315714166402235994825359869524983807057336,570245947289005549329943171140748559357277252140999463085915946519161529522754528587701455238014380125530719920382813665336791,38268690400076972256067673098097473404703755469412982628523930887733698001695869781131360419597958141585965822481947501158349941087743]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 6845787751871277309458581262168326976255766893726403438434011094469919024007309527859900563234704971749756050229627004464810480111676116638208780908327211165158025089424615386484147842701185300863903936811906288672449978087035454912834529331455925055633752110907936380974393534448249901691194869041787477814575589528442896301576736599932443163211938510731507679847458627976098390609950650648023387650867350092791827136258553538856084711107534447800003410751385744758006822166178556878699965981810163514551147390921747126489004518440203177654878265500610062112828433739757887259587922869495790784846438802512676420993460984717114121545814995008426686580995543748119234515565297207956106826958453372897156949071241703391968811641321786427844878729524465818970894235181057983186763317607314435914531477718932620355708326589490052815475799345706130080810040664862332721584753823431124428124276003729693710355955536320968352770959770162457488951621608160281973284963300538666112926002634280173915540091702676158414911144387856859910448730387003408125116385526715795829850259750178803078581613339360296022697540072959062168100510735894472364004056225898432789616011940037919192587376824185921430560668705599994194579454585996155853663869265025879264333419855024531034463080709538388421920867209260853675204273800683221579134615498320358614475663295944674329051977500636385364683466454544982797813328898870727447082319854915329264765641589265252237770689332512465479704926764634442890474555581348377758551731015536325092027548650038397035066533436029041626901594277085210199905255398403499733246663837306076801866478354006460781944473236674247529727519905036015697620656112163336392296623292685785823297561298950289004361761964786511605886956189805869750897364237903741226121529242844926678824153592656672663831147605414407643812795627297829032356335809449343947187085328144632223158229817246953401157216328912722966525397241399821292141117455176314730117816250695388689645242418723978499320863434577672240080057499895897482304724131847722399880231510334080196850887018796631958614590341248270505513360102388725337212065058242237367938780592156238572885606654028100780580596221390384358320221728379376196549094094834971662444908670058076308785238098024288090296739706426644996466596954152989366502319092531423868677425637511693027012931973219369937821563385368233556556742629481477162610444373035879661973343443829016104878190393036615350360496445368334397139112521932074926877025978355130954666103217158022158088252527189991044505595600760175510671526797315844129973865822891665078593021041718937296314304771765532754069290578069010178297250651893751821058015985831663141650221975305953304242908544645235609649217025846328951817101159790150528454306325840440877748)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [6242849656902978351234809063298673566467081914753160195274423353639230616215085,15308723945353777637317516123298947627910227551617567841877828383411705835045632842732802914489220942896848,362233777308130038105880238570134937298,38803199170247925010986973952662101699305177,40891873370475058345429379814432475,1886789439414107169493105270352163017599287014594805005468086473903518165276141024125795735290142367456,28272963882778205114637059206242097507114417593229452390200580731978227431,11010178380629424810461967471664912011051232221959120068328,1393950781015517679604295926526328203157225,36348613544294089948449396315561706,2967432401262328468134889683972356111703787,24309140885626566414948165253271219629915741932,4209276636240164724941923819246,11419370060543033645108856791828147157077499636,3383846869007154472501138062632194542709310813292788302103836782337781,38803229741680363299508754532129912937225975,4753999269073784558470430498552,30506011840789780194377462024150779,4437086614293694133112160034556,3005544026357473582090368649492814261755649,124843189705141616999562680980103002597648706357353908609351728350811229991336338692087554,8589247504806682855256203012,38313243082525698025324901408893797280096007,38313243082525698008399644209923057177960200,38313243082525767351176026633343068502335241,1860308493750417485826651468594501861502596528673029312636375092431393581231611658,38313239094111395236626066630860337257160459,1904775371441559819495260756805850867041593669431267890619279427063016211152477964,38313243082525767351178093281168873294503693,229802758305416452849584236378420045588352980257329049531011933523473707671311,40242836246230733957379544970731281,6121629813199558836577316652433067429889185953750121564208071754359011830505234,570911791224741243513593725497483028,754755475376669616935214746874792852086269209992157867913995475049420791573,15456627480602688450133138016890449888541001970253290384058529136364900228616010699363236991997832228609816,234859484498110484138636387578398765286508896727480440574223832093845642221410436691670775051165469,24309206231140994810961018652428933074285666078,227087003615277627063055879169599342822096966565502312859858950979877584609057,1785870989814090243561679597899646721171234,33573621926372035642377437330719187770594000767439833376721873763807761521211357634342,14804866137433319125062528161738485142301185983929772134904295676816331152805449494314850359456948774084394,1048517509090578806120235,40242836246230734317731287372570412,3644650234838800511252675731246,32453885830527166577025303810973487,3383873209935575965869734746474812199046691357244262389643993042493242,36348465030176330114072247070662459,36348603708474949747414136503312194,85374787894581265775454437133432702302462249396578504614256456,762066608475754258369543782391601979431680437387781608152711220737836425033,170880134158404274163000056371296169616690684919009590550350,36348583901434321127275546935304016,281815159173340778526170805745641299793,4362538615297398215676004546408599363410,4003965147316499250795413333229724163344385540849620625348282867097427,4192684773986553729358082438838861578059845551807404632716008138841940,4327484507322306928331417514273959731428031273920107495121526190088021,4435324293990909487510085574622038254122579851610269785045940631084886,4489244187325210767099419604796077515469854140455350930008147851583319,4597083973993813326278087665144156038164402718145513219932562292580184,4624043920660963966072754680231175668838039862568053792413665902829401,4758843653996717165046089755666273822206225584680756654819183954075482,4974523227333922283403425876362430867595322740061081234668012836069211,5082363014002524842582093936710509390289871317751243524592427277066076,271056403334876388614199853007578054934500275084746907124107952295910982277469159274159968,6099014170770323114958128311357703254242561634987303418174935687847097848143714,6100823422164656180511621607998464002802768978497704051988052212597221490794350,40891843652658051479112226904383344,493048725429303042212708202368824989454351305190094861105699151256537125724019,51643957346225199875187278547362977144133421397237030887865282042313420829177782136,38268674830556237069153952257348061946625207844316091892596948005649242627948963838768086523576334569850813768042705909866314541932420,124841914317340513584213154243414246769278871154709834860631767810748047543171835033132936,40973002991962194452993388687302538,15239491493815980662135394804981648593792700685819934551526891089404479554341868511115,4676909069105394925903251599885962682252,285803329829580036330057194135986020238,6242849988240762396485462049208192694598660017131799663951986575323526122807183,1022704962087653487281874226970145307135182297136802485185550865082810208359263083290402332561,230320499812622380780016009924976123457663468118815192338354905755936864725070303757993637411135378,762066608487272790270792224686686763709581890922660759212146279781276688275,69618038029050621389040819535189299684022642103345965033527983630287839540199414524920815422960291909421027865984701145031,20743011818099380490384947934385376929654616144541472779205523160462121547679418157664366254167751477240419524621422276222924,74707048357932095870065937107098314385680268808408717222638284417594159730684759295236021320423916050238878621660,1365033770605917705623371210790272931129223180317728734,15239491493815980662135395206961412823337653306840377608859127703356183048868920926176,1022704963483968988366446680123297763654723593348866802106006966883016055164388761673169739747,15456631581898107320940443596423062034601866207701190811520322397362901996075539930478029542595625337593833,730016569995798848298751784491687159646418314438579455415602623523365953514,1022704962087653487281874159539010436960767667405006407542774630340045337158334870448265863148,13731926386379971935649667007890694231432241874805116215280,25742223126867704807324055984856293979486369719660548663528982545742111991937351589887]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 450458090640841092326332240850293534851219920073700048399120448849711664929080671019294437089810373890140443768002196833105164066471232330124439341726426158162860379976126341998842866541920684916468737168701387828443715644018775479189657871632758233852029675992444617575480537970799563910026992386088276212875690141998817366762024794613996951575071994372586771126397918813343233242033750687263261008226635214520944519978543080010225675332482037693618230575172351926982600068549636266207449566841355959200697423100587645633231555027935799542134740959138997970527939460680037520318196527899114001355945939816268279019607091178340867624406031245116638325348198726333675675720257132421048438115523767952903571114893192823634411059903931133553018481852900630206574335834155388303685632244447315389430362693577598187222245860120359398390501381643488689957995246590773756436770273773674455416593864855756576102807284982065862324042336239770677228839636146428015388196169995367918535410955134810534346121919457166742228794764505432424717785348233456885745590101939236190592523736815753487964768062437725994771212978423949280642989471476565249830487432805644027471478090063264755638735771043025457039000742871151543246981977864806356034438751169725104044248111141297675758470784314943497966014902712153005387767964769785050198924987252358818300668860078511802753170665919361912698386195370472582353743574981465319424303336812461395209001974111834170775958936416602992819405589646631151582960358630279946229959812794721970625773228871158840197700245465316387377584331712391397874524966824518531436718501585240394187554601733524889090516120611129382131519090285839809304085884316326001322391922396453247527429720617306190475849895847517679189085923040452366684747345806394214050312650564514264397951277944240921925954045889753429404996479787105891940653578812765237707348268513440818287687550820463803266835545807837003623312060846286382699767772993233274922556661614300996732825447125864741076913047956835243156956254039605788821241070415839939802975061847693156659262416699983872708775687441455545595738432403058781564998186917527648561580156110645629644508624394660882225900821455119760610429702982565107206849382943523970189976633694969417299414483584320712905347774696009742981745031036304614225126428360466962252789543665042453713777780862350631255792233301694940227622866917255417186350211496446858013997903814509886496716992179208354264693652053566320144251926763118158530509286713882133252191163940748397248261326875988178599239788331257577268783105370396515945021488911556840258107506993721456443928156425608532785423869666127693156678121123485479976244618108023477098796696764765878275749498726746190838635106032428408121241275390791869045231511622059441869694819607824969620208694280123998531352922004792437718797243621473906549684306423758673362849171330726073311123718166117333312569796341978629523749962029690012973039542432455269538094570359296948834695331845121323507054953113742107595062352164717687779339200738134603856229007265634028456739535853844011045932322616052448322925540335785574620565579283518187694816032457868)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [507522736813263704653900665704958680636708962799402033846103114562089091637250,1022704962087653487281874159537364128885318619660933387834875856519082636958752110427924176900,51645351559390081840180173854985867259716252792028915733512582829391903199649177607,8377999049422057367813113115064893259584516849334061319413349022642625948079914736088099491782666,1860301256744840153564437495407938818062319015925149282729457610585131504743063565,92095590882231214779869885130066367389453754941500941207354329356410894,124841914317340513584213154244016971135519262314380957632099351553068218070582646993428498,410754914189470336366372833000607648810418756410149334149944974564668440258628626259987,124841914317340513584213160826436812346732513678318013145026738260005402709698288904413206,3383846873827968605278108889258080819732798620859397283452215288242203,85173503734404319591270983127033513361586549203480103289004064,265863855356081474170980290313930776610,10000216206178471714879647157663036965843047961955266217064605634391531018365317713181793975854420861183434788,33270072501268496119895719299229758350529344596266735963162198986223536232422524952616,754667936390335409517892011173096546468885624525763014110566008827842502698,1005714569420016660244636296023079455229334077715380448517282729121027696733564733335887612928163263389740,2381536900892350317368771680894463194815270708420655,762066608475754258369543782391601979431680437387781608152711220737836425264,72151925790215705463391024128282917590688048206272031262231105412310273120947931125021818819563873704535467860026,729932077483438028903725846162695687247300849969504348696863522009745825851,51141424388134491373622746571841901782122114439998975586649832335539178953926352956,124841914317340513584213154242409836946798645651348629099540961861068372733672479652945981,124841914317340513584213162471941369673926328086055186054467886303813764981147936722362430,1022704962998301765310014412393432286752660492580159115147693831834627521439608406673633419327,124841914317340513584213154240601859980562459400003416167761663226816636877107998018871360,124841914317340513584213162471941124441711061082469801499769223600935028765913144163934273,124841914317340513584213162471941369667938555833287195702377243242741268343278152253022275,124841914317340513584213162471941369673926328041431904958257740002379879874808507881594948,124841914317340513584213154244016971174432109586693979789062834370215665799671545438773317,1022704963483968988366446680115066222983490657757169984699726766358240117366848816162675990598,124841914317340513584213154243012267046952406671830955575335799780168938885534658943098951,124841914317340513584213162471941124441711061082469806817817338593470922621462063882543176,124841914317340513584213162471941124441711061082448023428286283539273372791037510998401097,124841914317340513584213154243012267046952406671830946270739829285757828558885236980686922,124841914317340513584213162471941565857303724749133231140573020440440796004175280416596043,1022704963483968988366446680123297763654723593714420628299325892857487248964406694247886069836,124841914317340513584213154243414001558007653320277135941733030361484486690265915008852045,124841914317340513584213154243414001558007653320277135941733069980401889876798591083847758,1022704962087653487281874226970141691426404213974416703483612826161709565600151453760214900815,124841914317340513584213162471941565851313029493090584299557953149366358415494425203548240,1022704962087653487281874226970141691426404213974416687146735900469344644547112998568152113233,1022704962087653487281874226970141691426404213974149078204353532991646215927841218230080348242,1022704962087653487281874226970141691426404213974416703483612582663853180471353672943727124563,1022704962087653487281874159553819977976685455066789372277350222353592261329432050631497064532,1022704962087653487281874159539010436960701809217154430496380919419662562607633062176393109589,124841914317340513584213154243414001558017884991546000585946497775191305601429809246871639,124841914428503633460695118700169284959900841658855439715951480217444519735730404954579032,124841914317340513584213154242409665280354919452411647847328094898210440223123705828581465,1022704962087653487281874159539010436960701809217154430496380919459281480010819623439770427482,124841914317340513584213154244016603324604774272148395362973763615070650487747962510352475,1022704962087653487281874186530223699642829820076530426131021949323784911399245546116194869340,1022704962087653487281874159566984014435255103404029109400267730201053154393808111632570753117,1022704963483968988366446680123297763654723593714420628284703330030382062358170603464742248542,15239491493815980662135395809563179425209065422267503133140364260961810326230935904351,6099725989605162151319598811030806381765632084325875161014905275690209977147488,124841914317340513584213154240400894621370227595651671885793086334310162491223950437228641,15239491493815980662135394804736437333902619137603074699599738518121322414708592058466,1022704962087653487281874159553819977976667501250460864028070714935448553235818046032474906723,124841914317340513584213162471941565842335024934966833049983191519314645818186186287587428,784574955747018256490342913584032306906936351775019628755879820823330136165,6060115265792185242621824930465937329766659552420898198779449238428315113594982,409467098679442348901311140635800905421440484586733799224588298450922971875533205381223,89103036802177493762661846455407188384680031910598937661951828618748008,48990582713594545481837765816088120248918536439689571444096201690676917451666595945,730017190074572192763467061833034161097923808092901173848769688906401685610,730017163114625525612827267166019074078293134455756751308197207802791436396,4039055158716850518514893730288806902717612459894765045847904331666128619125710957,4039055158716850520161001036520128693678907124952825469220323948098395214130028654,33087939860210206537409574824624309563764798036440794025687284382188429774192470237295,6182239734909696786564654235426046647025941272168927343141807550180325614264432,1022704962087653487281874213490171370958095791354857854774310284741938102013464840203554365553,15239491493815980662135394805177808023023043734392450054333860959562723792414964818034,15239491493815980662135394805104269190977481397286914558378419410809495191266602885235,4105751402117544647078870617653811137641095971062174010734631900054686581798314100,4105751402117544648724977923885132928602390636120234434107051516486953176802631797,4113162096602699152643437750822671008021162538627776032630776372220600030773485687,4039057875355894324359397356788361833041922191229127276494166390941998557721370745,4061287239850415229682326665641796771986734962008628457515899804227914535020896382,4009412383872097574132566864357904589268470008878421484826222806592369452942205055,6101535461855378314171133305583754723190653906271762904280391565641108781375616,729932077483438028903725846162695687247300849969504348696863522009745825921,1022704962087653487281874226976727727098978174726308907600748000821632907475394909854446493826,6222043265585043974796194615995288974980693518577356740836038877990873997615235,1860289494955004909065732884005207764075679592315467276220307988431706040177893508,1022704962087653487281874159537364128762718972006399022043397787931154182610675742769573634181,1022704962087653487281874159558757496107544350053222967016812332741120727091683891313515798663,1022704963483968988366446680123297763654678694556977025783580620937064299196140086134462062728,15239491493815980662135394804736437333902619137603074699292726970526908877275259838601,52149284162156454475305470606465607960778664617184934794264418232080423503741952138,729932077483438028903725846162695687247300849969504348696863522009745825931,1022704962087653487281874186530225306654433865027833399075997006277351243968822568317851115660,124841914317340513584213154240400894603407275499089654983867328611402406926079130865868941,153389335111159098134877747282157691774503089375189092785872443828859435979312929425449220123385766031,124841914317340513584213157535427893848782056291109677306517382699123873994677285462057104,1022704962087653487281874186530224302318156203159446343336116818802299125941269919255905804433,1022704962087653487281874186530224302072944943267848262776658702965356571081569477990153298066,1844072936051040285171006451773275221210072713718423008412015576888762585743145199823350041292600090772,124841914317340513584213160826436567120493690996155723469549665054079863511270276592672917,1022704962087653487281874186530225306654433865027476527254483307103264273587235099041188651158,27474754001355803163908953485123855806927261939469585714791973529401775029564814927779262996631,52149284162156265752381363685167597246260949266286153673877899904830764880431784088,52149284162156562315085711456847750667736844847338264692432019582395216746841743513,6060115265792201697667398142526358879458485125926047061341248404648940529623194,1022704962087653487281874213490170366744429757435837069683185436962481025457336679520924704923,52149278731750881922663554781752656134485967576540816010808016316443961039920406684,89103036802177493762661846455407188384680031910598937661951828618748061,754667936390335409517892011173096546468885624525763014110566008827842502815,63885019202873955992449531713733202359653204766523954498637173209451259568831583507090251761113519223989151572128,151202084386376086210505245055040070409149919944295880349446673222449482980113553502225706946362712226,124841914317340513584213154240400894639321120564040669075263047864360515090213562870767779,33087939880118598360456765333629070985344440841238099970659840991840471716002074304678,124841914317340513584213154240601859980554420025851930629777504777066154664864329096077479,52149284162156454475299042854288571999676496768815570143854329420105292332400746664,414930854938827212048071860584495251319707329256666095483112187534913724926721708368041,15239491493815980662135395206961412826991585866018918267025922015012467831096368799915,1022704962087653487281874159566984014435228170121730086624382659237701182109991355771523276972,1022704962998301765310014412393432286752642533282485766828620614951426321064171591421791412397,88496438002166604367281838615949246694523196161091774781126997388140719,124841914317340513584213162471941369673926328041431895651957977776619829251252122460201136,124841914487789183150201010757037629284349050479729677181671511373472808627347761995554993,1022704962087653487281874226970143700368789512077053040326914347574455298968123111046736093362,124841914317340513584213154244016848535876724418484597385056586113266594069097320422678707,124841914317340513584213154240601859986552789459042681900865043791953894628344861064011956,124841914317340513584213154244016603324616102337243307542668510461531719432251711865069749,1022704962087653487281874159537364530668962337936821944432676823504075274218804772386839306422,124841914317340513584213157535427893878715071414530436911335424447452251560595152229736631,124841914317340513584213162472343349363322237498128298204024101710998658899953807448449208,89103036802177493762661846455407188384680031910598937661951828618748089,52149284162156562338129604746032735966577466742033621703251041063988911703272300730,15239491493815980662135395809563125542201057244707464872693181724565523527829557452987,124841914317340513584213160826437008491194139218336497257402187271955290468091073438785724,1806950883010432058223217398523326989375609419659558393281986695436342183825360659873092367758701732030,729932077483438028903725846162695687247298821411626497474337413214389772479,729932077483438028903725846162695687247298821411626497474337413214389772480,124841914317340513584213157535427893878715071414568548536430569555360149516627510269419713,507522736583967566640654575494910977936010053273299931610631349257526266929346,418950548590312403716342708957534827461378072583481224794433749452104613579751203905731,730016569995798848298751784491687159646418314438579455415602623523365953732,124841914317340513584213162471941124441699733151135800380040509978938997590384381148635333,149023010560310193143717648421785706555134651664191389971710320054481028614032430880317252550480994502,1886785567937615010335269451280382536487707943871150378677261713166846409228261981093093216383211249863,230320499812622380780016009924976123457663468118815192338354905755936864725070303757993637411135688,1022704962087653487281874213490171973805088627299294747811678505227392659468457083003211981001,8377999060860673952697931203570061862279533035383411538335712963523130934355069522712340314824906,1844072936051040286020998201773352230511029179464073295214430477400608197073864225864613027081858687179,8377999056882088061419638066313517319744219435319329963838959512856761942955938321248630989758668,15239491493815980662135394805104269190977481397288908400461228467447398281649760346317,499381105309468771449067485079479200381664471663402675344510684414034753724622,1022704962087653487281874226970145307135182285810120178047102819050782240552756153941596676303,1022704962087653487281874226970145307502993200298162399715018723208756199353983156650988642512,3287819155396607782716693001888239189169619479337266204132877656761613086020204611818856657,1022704962087653487281874159566984014435240144569930945063924650588638277927286864716872392914,15308723945420535375360231781048081363111691792980348806174116226584438420317658205730749175409983543681235,1022704962087653487281874159553821384170091795942728746977328174702549042085564441086081999060,28669370666273252444752632129656546361710731497598863505531092111566351143136913036335701401813,1022704962087653487281874159539010436960767669962768077340384868755726201084261079215490834646,1807234635636030308827874446301387666706593995482056468130742077267164471651428359922079012818903998679,124841914317340513584213162471941369655965568866337355983022119145258048073272310227902680,6304194011990380844138385521318273630042246271697799957209003072891236523286745,9119512739005382796638908034667533625606026247277688941866779221663595086641497976894071872371315455605973210,1022704962087653487281874159566984014484300947021908809692886285483109929847517828539719196893,2945654329941647685725169444878920879808734,27292332852844013912349956661217092822372993335391154028889254760845035585789592700208369737952,8498302539916922209732200748861267269852607581101348246770400435634083042442176270567878390115764535196919315428385001,423078719974523550434755984220117781380747998190485644569889557860342667389941837832427,234886564854379874685444415123128142069613024592907283431107374923746014353081595178221260322742510,15456547098637894030833992012653463916234531669188801471249862716922903587458569877670027198332434682847475,51141424387692779600845328791139123743178737099766532011198723031977566553791111412,51141424388576284055857640898201513590624656163063408000620932639228889412332003575,1886785534522066408995599462970706366183146742815308001615878411650175126160138079985220831715187073288,51141429817434854310332281000772952449721634822285834674454890608900416452014743821,51141424388576284055864068650378549551726824011432772651031021451204020583673209102,20458398077111342829034119327839690879518861983761244431,2967419107278430314271948121839390065533200,1022704962998301765310014412393432286948828900911498731335632038814508630357268309886051131666,1211824399936868643385294495150842288491559280014593666699342125858633961348820928108102884110608648741140,1022704962087653487281874186530224302318156203159446403234454028006121524830495014748472582421,15456548466170308633725826783169553206253838578532923479980061273129264876423931970019703697549747694969113,11630811637489730234396017602593121583407970906727784252741339845483293115298973357321743497980957182873009432631049099609126080987898151,81926266463102838892857629213203700259224598602158017042028617576569549171867635175081450972092488195862255739182,13437687242533721318403664177738853269229781949537259987249,418950593064427210122550008975500217684972378484768503319305203280966881072891694260531,15456614083692052124083557958236364526255083421107232012470442977846454737987490045868426543185669004566853,230321208713082517242084422602859419011430917101242756302741348501513865451519339512742166459949390,51141424389459815437918179310300454941483957820013420956401133446086021355566899535,126620033835596377709995818925831792624340275060154242016452368423251268991906409314054344481833797218243551640,1886785734811591745378960337247348531069811384724134882897301687688573008797574538159145316904199102881,127867697076678034342017726502780168339094795908899929110661433558752703328218041851318996972168910675363602856,11010193347502317306906027066050362650326565763450309550505,1022704962087653487281874186530221891665884541823892313989614321759370375864876760216742502827,230320499812622380780016009924976123457663271929452946381203827773367242613284179779894686492238256,4671455130719543714154630908787736830931668078295803512017326136451272448521866625781975253716874586853335440801574528127986672066,4671455130719544946369164897900364174161232751779460605905946392353644862018435772463884575627130203655018418998317532896106226163,313531287682049526171456455171118365507974468740935616917365785447650966007113477231305074279317118533489694900087393869654185304951726591]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 22539971147394820865902429897377100232484836823633658344278770749416333567552374731156934718656840245086044728782848966437588575555939609899991396797948994393979984403967453476822041364527580629226003207299581258934921653779730650523901321200725047362747333366196999986163147236655502756878365553737608889884456362888830927728647924355317436641812416622317025776043693136049804322558726863263829352936376916823915395007052987210490577750097365496125735376622621585949854193088908388792626090700421629682820910007604398927199586862186127899301999043480720047915527608355976343054820632479886607476836284723902009807275989315144299989995046078096657886937953131327211374549952501758813803526799197919349583282217918769094048849783604404222829562146384452360876699676564439895586837678415791883594137714205082970629482756078925556896896240199316822258615592211062723785117488152647742714548749294127948806586587502580651507486932402007495201576593703619078485271143358581736441345322793199486632527798149477676892372006492719909636740889344027802149586330516664796453917098391469839399742413668734429050150856985788946439335228882501096495576718557646726138559330601101066507640634059515978256728413019468095794666711758851249931762165533801301937209832123224435464745025986117079800660907338120135571210770136184331233204646679405284086085351420412413957576362669607414419960367981613567278819703032333442106534180781637806564874054459385555234851917477983067226770733419251704639759900380808614540943556302165739841845448278477868916414593456118664451575912277879919451520847751199833288498282913223050827937539983090948057139225364187301361256571169641369899906589462950620006176578468934746363478498729608398099819109814562063688500463019495364403620313566780420087589113949472930613392350473084780036678130019131254166492933222068274337393888039480121747510380162746129485367534757415377471072006519722717865233504376971308685124404864538799527440905995595121981440758567389824539575983627192697915575918413040704477119340513804547071576039247377546336254681266255544617264102423295374777141862995414200360382322956310244550744878345975695768463088730423894340368716564922686153244007234799393996047961912259950059634167618167393623099371954819566708939093653613317797993232848176635189407886323790624381377640325679879027149956555898443844274451257256757868226531359261959418302401225795094282358497183804129173713576902798708875777584607838042067518982536929031686619264144151616505328561206126641864544849833277456877553638930548486873223969847852234608017160924510536917990258683812770822658029910880393710931739795225430674340135730969635844764342375271967587083973206420208756132819090188587097681488440877860455198476101504241289054364291827852998920586808641387898610428004289902601728970317495505305618102406000211886896705575954958951028167656548511562309008762937802345819877854615194548959357082814410502485384546012482952883478908985667982998482604326773231763232869346383736808516438252198717379470115278938968586222515713134103204877566117546535842949726882283765386169312176505568213527545227324267773378062710404504783627408587547405767521067003840970727381004681853777115681641352837311188196381735917160840584965604219870056288142575223580589654342723994577697253542395372387398592572031580237364028331188691977146399158556702846608280304776333281627648211630764833556324475104651480679878085117944541326054223995788202104464425843792377945292984146564146669902008152986591291506220743567446867916458324525326182959457388964385202989714558010687499390922101858439094161179148768)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1904775372324983299228307087318906268454039085509793679609541205849263684643299942,126620033829579435500814011377760485442604990150582367377456025003751904879246540298352745525416287672979268279,3465860874031296925161521022731204938660807674033352093559635957737996160145314081522426554,28392332280064495574043056700168612174306051073811916280915369821283939584556013083783617159876,8377999054395471879370704855482654919080282538849443593850256766896342807088855327193457833911052,4671471078694776002548566819875610448063142212195918024290530815054300980999069180255669888232695435296966495769273024072881644305,762066608474094893898022069457457517755243090376821901224057608168076845842,1905377165625662123292948700529041414545401300266927239748974737344926897493675714920069516276575347583,15456547098771393225055686558379284541863544347558500886203404818179941322438855498631708816209341006848920,1676260544810931056515026775153643837512777406735623067,1037392120344782616241398873147232683346821427908719743804743178571217725858936712888289453149207045464203271971741,2568448263286110807061088429556406547970069009692708194019747335087758153422946321042477746575578665364290494604313521432435777680880689062826,570248902760846499610235126324289787306463101045646432994887684945966461688784531534168026629223907855626067152657787004232622,5013511306160699022590851723483584287876861233545021540838941800930736313954797543318143311950011561922327822235529749430,315253781128394597528240594554023861305859096455108987540208857416300916291887273303642583852626841319074471073653691,69610099755814128088215251182285576525994056738791332042398389200949078443195908435281527124205833787065256751340544172997,313496047049559502851461602265417960233164855745718571051917693154534549964892001825321677606794965400024985115095922777158069959308452812,2568458484455671213785040347937938957227662219497962032100485597686037812056462702911780556998783118310700107802562378220453502929461579981782,2568460519744950860788510605493895864902797704640236944598275460860638367832142894892379363636816136029727825735421437359445253599840226616284,313496019306613474968671600899678148043413709065793399410075205052778971378417631340881343106251799519346447606909172073881937416690967551]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 840951719370533721395411541605610925218924799626476481560179586705917696637032115894351306071576552224900661718661308147017297173654634707775038266953979817149967434190708512159956436786931276298222864864281902010056116863191703866334816061657879711020109615123073435200378441731373341500274265402667114141857331936288739342400365191119587221733293349458685010386181812711274818556245732563489830160546536852294016787209862018122398908908694963005105245671439580794319769163237329125989897589136230898254879214832075806357411833977118181576546097003046610145954298646496761321079693687587195539204749840336967921700277636159231011062444757117427089703800360338113073414813974106819379063299401833442188993362251083241694393019699320453776015136303316044338823124861812347600609055261559599064865849380107819136502478911009735412306189068399040656896686817929267441351990240253113692757458382450918785585018286675432789486870904820716993794866852220342662092633396816819660067466107739342339186771541079825366488981856517395989196365947362741799164378139700171927334050258126280066849507947804953860396933469431763428270303033401013459006920341729005011640593520151671094694021905438439533939365715937119956932167463247108314999722117577210232790859458877559496548109524705678303454096589104898796395445655895191680146964159837298689926761439207618351624483768633089439466073853214478466732483880764127964933984502115402502870270866118312590498661986259513154592745721252962061990013258650889082001277907574648709854568480277024414129995751396876102437346778699977795789003067569824240805348441882860805611436585724143646409822705944219146520524723343115921495679052298354450353729875134971642299267370543049066818130877271494732571738277419646338216995565399982895103163226371362096339476224446904848876248259184554021356669389793920660999015910028061459960684272747983190351667685469257756345856223351875787223140338113858433561954009410521448142116391821887589292598747698271973203697469515383924785353493675538397408001056665694044230067941050362486507925559213919874213614483743129559618562023900083778349408439807017853512516578121985017157735597908898884756629577586513622882205143075307088254671151830073282649159396791334954760252276545954682560079015747074940495656124513971758753844398461805163207088111338529267856860962999947935316472593931966387464947404032398273262017618349326933108839392390013169320321018990023300029094106878045889981946464117676747729320156286863890917161841611476501224351688636939500128386948171074767346165587977393633982525275453383680570888199275749046168585217268606589015355709673881826054485830873512594342274514558098539478433495163775213775370780485523848157493152219453892706460674744892250258859240722039098681367504175835473570969946992024749407759789400970426960742394353195081888713949928058737137349023454878160727310440)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [109478932124239123687034596447478268451062132796759971270665248,24264604741408547612135159996686886344465261605,1887005274229127493300616006970497149025096348920824276362474492705961557665427134431220809549415031953,15456547098337431222832685583462902773929657564911753798644813018681852836480187998948686240486670821598694,126620033829580236577445360299653989872711213989833665427392993883792330055521125235913474294247851638770476534,231612120127714119785434825399408619399435175722423841088760794347883351942655]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 6423285524476365619567030744938416108668519759739905925562223083326540573448283135616336752511958707792540137192495729338448821161401687257201438666906549721769415724671733010491571700634767936392098817350495849242006700269988891979642542676943562486018565542939777180042788038073237240258803202052924436474598289246042693745115316538130311933424288350825666043695168568143006456596703728835379927408628081180704477564216317349179008380206405951761407882339939157590350138146157477424564057129450742857306351600398736124856922015187272280737086846960723504946908400414308966230972799056093445692090262559732081195647136541608900453469444064353567278425667601143385655402345818878910532064955878453633796081204942724379537948246833129272291521585425325788630120281436014011014898132693822584950837305529815443475393228606695735250585205980298228602243938038055042064813698022718745041136114530849083907937494636991258006707675374088331096652716295705036063938866998194553414179838261078967416368325220850537205437758244242360145664635589836903466228531595630123764594754934657855181279237500381583276093284475116764458069297395967472241775299542617525344682496982929330476460977673776142334101788415044291737609411591801749107564307811412950803376172597661637038892825284364960797434747587643707165479746492682688842168079952179108670452379382738568658036940924378549753801085121167439266903681527757373944488367627623483592846033730004477298840850847476507362331462734348234825126315621058273383557057737643551365951242882562640955730870239720110786585434708893871387637862546813238476727368762735540291509833575415638162916119008007366470015586779257478409731603799852874595056409686577272614170489169330743618597579836576535861845210425598510822852579546553616967184470863610863058834901119338764642812318413659308816546190053430509477171894193937526518793722775639256579776216707062483332394733316561705531979776182438870431534067314221937140103272867889984974786916020991132985115120908079138234095718196630673170384173166501147536504131083813761575916569533448091082767633912247792980584015739552640226495727620179935499968597088308413489639166998704438726039376553130034199722656836814424910179659947864326294527029943723481246601597869358591843030782709265213497014578513544495940652665683257365049680143376504329100728719313944048685256491452403786408949122449511543363468144262933794370728036820475438611200405422955663042895571207722753687394928497747503192912965994358644272770276522512168460999375870026649071304056590950466670278017088868227264392796818535518352511972725368240860914912677399696454788421521566729911988597867629696094235417195207829757150041117498559591412599784435706399136986703508901812377097538796114427771975282262786215793)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [126620033829580236577445360421181958756695762886758999010174022700131389829172427344569188401527136129814472202,15456547099071766401982064538716084469293637613674506209659809113953744048538855147569611393556320050325032,3364904257040140995513326247940977859054957029447896966428067776666191797771019147374863914,6365708471872198712083315604265770892327188382721644045797825089473981595100715,85173503734404319591292764521586442885537887437873387155400240,10397135264759581254715535362493081885453934664895159772721,124841914317340513584213154242409689812259117856749049355470569953699383328028808546723380,265862476112593792714256332362770261558,228117763192773332149589623240781188045446160785268686818596675279609895784884574849253872815416891,27846406638407142319977849596898676060518998658558280923274550008788996047545218394648433763901,15608849740805424114015835754733907267955907703723135877765191971553745920425293138174186739722049594435134,15456548466170276034187437124989370710365224995794877259755399244038584421343226405586704604521947937744451,28392332280064384410923180218204155218474218587342142879220098199726942363781784735793817953865,124841914317340513584213162471941565851315587165579189158962972759594005401890010804889162,15456547098337300835122308327877873314079313634349986979592876539837620516587703132421532166434108490229326,423078719974523550434755984220117781380747998190485647084918252233464083001600190293583,24487546844556111999766572959256573417166906960,15456547098337431212884824428593918893523535611892742113238758570578143018147409560038953648946681970009682,265865153430275555696502343445772346964,66314163054051550021975399310933,10348721926234308461267340090510607944369055318,3465860874031296925161521022731204889620953289328183287898367496297767716911701483512243799,204986131681861242164076110350304443871907773326941,1886795680501236208858161582058975770693700658543170802497389008771435796277182904321747236472735508064,1037271317163285107605797924120103436299776855565982747727878298293274996656267226577857685658738409469430066161254,8098360459166099673911305832,1344011896296258296781063657258440197182714910965081705,501190356703801837002560781720239948941871815173803309157627209164158396376683,291121621620745518254949870534413461100,230321208713082517242084422602818979091430191141550755780110819055503409734885528654020511044576877,418950563421649935685254242491107413947206886342479932820094733087551797279676801590894,3465860874031296925161521022730200528772472548476655220253509983780224257749976580467304130,8497326630348435670085827965774865451605437924360925563643670534599966415550605453910142551926890626734989274817603317,1022704962087653487281874186530223699642832814693474443907980666878465016203879446321779812087,1022704962087653487281874213490170366621818129486337059908087835529876599988832121358202808056,1027355275016714295648582710390606009266016612033757737060871461949854979268850934870342631341077647751566984324864,2568452307701913885547851536258654742808846806201476548406410762523200596741812660703434772310015518104031902504546832414182701533212214142740,227086119396426811189947213577074963305775062481261277584475324424714086098710,1037271317161043995030734568829974899514831183985844521349195904125799191421491295477893220078285403708622232463235,124841914317340513584213162471941565812400182220777562142594470332218910686405526758205317,6277859095411388713211790814114715858101360429574834202592,4671454717448581308873904213701587818687586581537338766335559763045276160441715695292254746399765915350537759885222632924261754879]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 46603489978076780435572890327080379477787627685478602537671899008466883869238848281520583744889001688238079636149696797895834882681798983675617848756876547076765894526001549435793813651368760204188058117126527367030201230397876045901349496105587089297810758372742086602116631772296775569535418856341118067685129553495045617817828730070740257651192382834609062605702150217292183222865947188992417659562507881583738595214126840367554421351510306118372874824986172912733221677483746599251405440833383302072315421743833158982081495703841416866674688901279159642598334526911317100852326493475275214582434018104819629449538329133534022868294831020180170626328797146076339606007537940801553048068441566202074946046639757919368851400181229003742432981554285292488794350875986383824539208611370866281756915375173383532102485588151904058631303752985499843902615206488972847269716703708224155983066502543727841769281775721457576278494873511281830763139657102823983025650948317858873405763629671780809518761899495165803518195645577829594286411303392822544734151953216085093867813404873968526548910659517753288515352833912795588402295792153677908531657980584844785305852624489596756152645737532151913649255842341342918547369960291619086705766601837988418115966697109460222117332406381677433945508097318514374184244284844906498737618840999676052600191757779252819793717451719844800889643400520899528717905421779095198791552631407078649307583822670169588799558184917901029668013265795685527188438898245641378414264004921103587174621772304049449522495838447120125518457900194220262878078601977324371476998037396641736516605615594335447896743282831173492087666581428244307136438873305400256488475386387488193455828356215557625612898591511564098382803426273077943751404380685596526223756360205201084862525879914529549834228696173869306965746060334296170856808868224023486084161996225404032518136043579589931919650647988947021272681231139370691098307107047602339682366927625845568418819151999619619823069113720599245049860729047866051594515299012146876242207415553936155781478935632612606793175548905379781824017296524521336704423989240110500970431322938308757259527763925570889313506768346964649265192691440669700501213583695602708232062951172762657766267406274641390399865594004859275690925161596299762234946667994478361387098257338840014307926447088601923751144015809103969173761493405068747429369430859667120695321432579673542336200923741043674185905780434498968873955461637720440353682440623798041282917299291667963080508020793049899888394575229265814744770282413784442083171751138356024949146015317309429089519848415767929484747913139790192544088230550555685373385095587368192235345229886661030260152625967437793552073063276204792002102856853214400002775487518254890491964347948802157143660017160920369865980839624577685881986904532385939845370266932193553062362107202045694821534682386562184746370086287524887521765924780544911777)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [124841914569328525321327908244220482814167474962526822548177295009989239000683423123744794,4656586993363284384123908592522256388134805405733571821769735055685752790710534203787873826002361194934027162042176023338397313319,27292332852843939783701496722556111943980411885575145448556436633077918421705834334058996410763,68632568282126209304487619383872377910840493290795140847280109425664841612818511893673360603960420752,1886785534465018459089882930682402364626393043431442932243737752976862624751282582277411834914603641233,90289274455532121913627195119236052134320066265190722851120387469715858,89103036802177493762661846455407188384680031910598937661951828618750355,126620033835596077328669753449420491363309403013925204615193413382423119132447733796446966724423932057688844692,1272184572344690469675378224019603090964788792313424278,8497370820654138188271356046966076332152745372279285576589102425079052104046676607900402251001458518825533009010207127,126620033835595977204267496067156554003613265137699232273483520242148172277705178135840738457038699844516030896,1022704962087653487281874159566986023230428041401321828673572985882239923150344576953271560627,93546855011643839560087468471429487092376485865911,418950593064426326510294702104166305061468591478008060160886789041972545742339078990265,68632568306570641020501452419093726155296177673216506763752065981495967963878487919289825283797002688,126620033830127783553073574525697125133676540654966958564176971854938485556522238141153393750756778377631345119,4671987528670398310118462708955859511001178264371550882286153454453116896671632628094803336207850787240025713886659996754204797410,570245937189779136766693945463472753759139388707247131567887396851416288965211061647328905997979104241906458030766025479399935]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 9739565858412356789234040230380224439622616146482742096807603964808616523024053834837444575396447613817816428408836970512768338095402596935098774382080702291781962662110585088717576203908197251423268515953211581406000948732261606612843141447616189803176375428053225166388733851474051188940482113042096031743434798617513632519744659794844571980986599850342563471985145356705850738288838421503662839619534853442525855676780970549044780351922840497832592637827462001918755349597635542303856064712229632975769424569215850567623283744377584163857736038536941759238863987811096286624153563033958589912189083658823477498904360990603593459549534498611561826520194721532060380318181416511802754996161790427964689069517094371049812062542361150215568603461218777391647200767911445440448008081146027752560242271607865425104089034378751598834477790563277344826445874394693253553589736899873003391684199642499512791510308844027173897489450637537142628392478548003919650414816305651959097579408563504623632505954344708411975966456983881226158742657874292059067689977838804154984503293555283607134414304879543259057876243198270955292016594156691138130230213793128516736816313849960668926961156713165708344027772634871555127258762967918459621374289038074027616934581001376396239847848453081655153015925801935488951892144380583846183927438780855780963884955897722124544486693087756296261515020375658670830357122726707368292074419259030097009104711049473059088555952196403657339823372494058295831428739980026121279856253169889275234750190411191811981697812737314457034943232906936823631259083857361760857742311095927262224739126098839609351747085474283031526081170842438981580042262630004476964481352734879782259124458994846126730410313639669226932272156824814250330956919791332953593210330057264371081427224920316850707293027841087329893498695913303462178673837816799091047765033759997284906869159052039400867668446824124571698520161592021849651172132248479087027700529725556508315470699855259285979148088712269795520614342087894351969604362986285200866908983055510464679367914291185018277950200879422909437119498765781927658905526060178768722708996726853519588022278748661628402304922544315192549873741909897346797866625636030588872252705038755132001362116476602492913815869693177872490120105466320821856480468718298128160328724369012577053520511558433337672440350412583456558204819156252091895265594292256751213461527415788775381674472178763145472533145676010318796032716931148923501665472550404037079488864959780426980071751860705825471302585790902902155240164680649912558799491541413024354864078138778336373851378153991047062839325639322084254347809077984099602519583233927374924759026404532575684041052189765884696400661303459514918434604582514667606625191944085827738318855576535075276478865579465434165493145101)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [230320499812624323619370474936816694900682744559502310931066802217023423263007461506319235175000667,2967419107278430314271948193896984103463516,1886785534465018460243401884560835288173995221071913237237478402909471822300240413488575658980177718143,1886785734811598709968592935257312686538908673360173417823221482712724514726389135214681737401643150209,8377999060860673952697931203570055279859152397712762883846150753365649559939790905414566681881479,89162127075864260549386330313778622877701067877260,1022704962087653487281874226970143700221669940153927709924513032968025617340724155317110287246,2568458484461216552429503214536921067716904099164570517967398498385721595637900502166784326808190357808813363107677753916021437129901293546397,68632568306570641020501452419645892852606176442062942216536376537230003721615074982546901447563389856,15761152383974572962259790389744462908606018196053419348098230536520119056672856080240102344929411820792739,126620047274611176113052120662293669323883939121134243357044011195122149701456993190468238531751902154063981481,11681288705702812788281450250824288110974766519201878212910748194070014331499735863398938425829291438103005197946359353721309398768655902257233184351089437621,126620047274611176113052120662293669323883939121134243479655635124065278446796730068909164951304661435773201338,127867697076678835337156196844061070995584153422760542344804429622201429870340415566768357793656320608729934786,1037390854346991620661460070734461116274281280929977019875808367070800031462538474873712990289496345332660754820057,1047492174452153019081983564546548293595825384839257654299511572851220009185333613424349812291221752418887685745630,21040811904706286000210175470678025265833248720995079756000034719383538404578464730083925045753004775233273229497129101085650236505735528534092780,284199082297114593033161527433085439409008768530843790170404390994679745296942950651396512684017172362440570223867126354078545548705104603470206013100308211074767887198705896500223]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 639939182514354032655433940499431824269554582885875967255976149468960446768747116736572919595531648958340040646183703182473754337937247040300971888859080732294683230944169987337269654506180470299347624231742394655209577911159326550670383287673871133277815973845435357413495279057079747082025985140200270425134665519304088044907806314290067838234487240871058308490468290512237926238534557460593126472652538394215217621423227527986054371007787482055172439215602007127415891409617418911173573644480019217577405752489487965550074776304550123682366347463361683832081734795393390402899601350372018365044613414190741893880853475008881310876250391344883661203531899453609461179018950606576765205753025097323999514578321953896685375936772978781128618438054868172815303751219312749652602669594135800499121845048239006232376230986986533192728794226097352632201446851274796707594262467113420497467669631279431390349828787717715850240913710076967016812828272342657588601013691409747886933283492853056441100237436221048780999108670566407856835854671361994036764869289438401791727654808210488683016911640964405438978331391139799603819748057964347615792453037843898163333669909091080386099050899393834649251444746124967975031861483186749938922193563221120347114066499679117849400001508582312067641547510302436469222085219183592956258336729683089523228367891701734278021489324684407277031162997770383915562665019522650522149478193122302440816305316868162792753059143814775849034612603224310482154585121386125624831821057220313049078230963561607974500853645391508826098395027814787933071692418518379196296321391393520898921022734500958276292053246641532110764340149411638667286398593264484122285180379179341810107887004441058487698319817687803818698160620395743322384240250650138786377168529496823982650795067878490167764304120049671204595484588600678075008009499667286451841092110497592654479434088256511493894787507415215432729148842281823952369495204553836024897832643144878980799574556401014604165800896101763039144736246202280373129118478207477248950018509855791369460435169267903288483949635901077005191151483339971918588982965193188717567716920105745506815308148115518496503234522652642167667085704887306172195152191970064895333383803559599771401834661482856673617299639330462588615924111098707152798661149841633050770248576020545277478027057638198194138612153662102576481005969852794562214058932922327474369839845987539059573307302325794912369830047518322211373088620454312960741137795334117721730112316227003929266478032735227898768785900953581281956258259515046768608768697683616108057713504726720651685394137843292220015826267753046735291955747110114264311047662699414496353424915401644669940393443153495611130966406010377340629295514768054400991199187252964923196692446018135916163941616931701380343968962154459116896802)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1886785734811602191231247803763807774214645701106054121016277064146746597974227387331160825135271881974,28115295387283383411689818686606800284679626611027169854103980024774769644426543232015325572345,1886785734811591746107609406514599516092219254410756090807224306648111215416909295861708788572241374461,1886785734811591746107520470951403220353781269805589730267209714861278930157474346231271301705084546336,570311439361954689269169152756864653421689180272365439005758192926105188149215508546588593656923934631763136219876615696526650,570249054058392227009399658539031689706683031558183964709675458379293417849822080358174025009318616327295860045829268859628931,1037271317131921298009057594139169079666327974964801039068683715734872545137914609630065072766064605898899529510356,69610099754611766075059267921712273217672401081247863140516604441579633646686095590515644423657328463872387856038923185639,1022704962087653487281874186530223699471178341761990022548165320418326127106597750475042434536,124841914317340513584213154244016848550843231935560819018079174888921285802367816875224553,313496984211916776702505275673270192452886163763254672917914146639123453088113112621839908374817017141268746013074712256674403972718636530,90988825716566302899356279462981420495062837603827,94759393985264142536930577994244683514642239805292158600216259237033435666324296820728397541570454002709490160919794026215005508751147486973062454551833665973759]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1262683032177977400203186868376921042890806006215667458174701627671052796108669423804100414646749153917423795780366721042506477081155251420792904734735259124585219938114568884415018508298930806832274352535976068252463994315331024067042754934567689419691880167905175432236111980252507748366876748437747818763735262329271441114948128579972663010901186493592298114990668430189894657218774665855437722341300989827192353015502622463318744548427771439626911411685954571996245296665238000907553297218037747166583660575908516817102641724630946278117667845201513399675828729758780096848007478295292302674588768389684825740231848384909465988073112141132723405159215284032502575087690477207201220388128133215496947745472457296410303746742619536244262966360567940157422263633262433929801741894882678094116958511857671260481423512573365292072082634379101931917604086946772599420929401038948997030075516803157508202846164411301767090247841711365410966510623401157631295788306681582985698749122170992301385069957701825706828325025011558803108493394671995228140230952200417381542184182085466807544388360572143548921367961079580956164171931593602628110649508008123158624231105559769403541502800223001557219992602267083303212115026129819702062920147837598579269937839415910399235612410317361841806946345183305609952804396237103713297797108959308656013915879492580432700099890253186586149528750529176218772510779292446467750289501839621846034126072117665225588040114335205843043031347441230054751693248465116326459131534742733188452264385007463478355083953449424705281012330935680664173679734935632094145421614609029998835822163273580582233667839482122375371244155059441774740737825895257655729686752465477407598268936114373152169562695579677646749862461835511310493479238565830969841752980955220424830574144868015677702837636036900577392310326799018115563105969950468608284408539557920147029759417982354284933852477632483969928996709064252885526790724785336845911618970790016561700408998493877148259098043015773594066929076926011499469756694221200891715125720164987674633869901652240559498870856499718925895163286404052435262239240926784739948000570183783005993792892688713511152447091434975103111550697072946213045062097264375502201028362604650132523684310349023605921287343414176204027595516099256548762956277225385622669864576633362656802447128109367162157232807382615455573550425309661195306857900437998672723012540337205613475799882271455947282361979930245161002756806729114242059622108072390069890679754420145211355939849776393352529470247797018074783312295791681639901022464194285918003054022950285554373060314944087403667661170465563806414081431425384994862126588209283281614616024698518902198255888435574160537871049540450288749005122000828203137649001046760813798732536070610093036)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [8497326629944699273290199811188073100626558771353469750942615457031578988803798124865391763594468989235457112194264781,69610099753258913758154039387030010589398331351050656321521340524064072397594096991899161942063678129747132630560728526581,93547211823567016050057723370925050792959122976505,69610099753258913758157047123836084763087876460768342218631166570066858722031378699890945891522984788188469641091353784129,27292332852844013912349956661217092822250333827553227006125360335046011816558234850334764805955,1256565432930229942726665090145104360246129613987535525000620280633787808107637722169275018751610552692551,74707140120279651255237781347014329052227445686957017360245061570421554722863483776605647650577798415087443226450,1886785534554658985831178580827342441207075778158215519530128947285603757333175996731132076580367609685,230321208713082517242084422602657219411427287302782753689588701271461586868350285219133889383083862,69610099754611766079542858501258341172574388230525179243616493728714823865205891925393568851079694678701688249279162986331,8497326630330056318715542694768513294013281541695678390458133959195013815218661373476117194015098117044814557273501569,69610099753258913758157320530184832773444521273538298444550917461805449589305586823425374083912155684166719605455318003653,38272952312605559015893584723017636102810742673777460162615249424668396192152951760194912082093627659684088425001787959087697533972436,570245937172537151070485562011477595196693850407024664877333370622000043000596434901493362493103265055340701461890025373413367,4671470996062768818194920458588442093457879116455447114792591342066223957394028786296707377717866766671942858828689086652644175871]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 606208025401807217139541935146118851420712985806098234906347198993591445467315107588763194825766548414303480744604322183250460567433505037777496685469017443119222812646122477333742334558130452150770577462502799525745263256711699048425597041899979884330646196986964433844920000521914377215143816176216179167471110620800881267413183908323657570323476172228802835176597840866820631177807961075370173293591088838967124929351946119005347334704970249329776394524635761723801210047127440862914912343731477923711287954893363733721451142875610680555334488307615358369547821914223884231638977128092609131292120131793701021734490398540266361104796939671778401957152767824994223820669324584924351601521228908226176523318369538382669282324282704052744716570114761474280313946647911002534382868553466840069389580123820378380266654507812616146840557200438407192287281807587624652659757811469883112716528798514820442405341667081939354597019364031033646602310379923832153429604756722001499179240714931673018771643121850627718577307119607586357941780800654175882021985151904741863135604474295074986339000729959444624177296165438209799355759413882937009873620736225433351968657800872131228407516400286528679645438588382296898532162761084558788409532906543079282956549624435033880380802147180773172084324963169835096131415507782610585817403765686686553152080745641748277420728314469576327668632451757927447139569886168864390523558766741630999348978312789511749027804786151197086673121283852964020083576850341223381041519873596143092699396176141847942725102511486431993492088539824286912311869481582676527820408975685542268342913989111812633434804453548864358404004783251492831456224669988252472515022431876817564869027078656985884888142470497273303329394891044654300171663637946575633538674583368647180518204119461006086800868174206018578986922868878654485550392238746540351682440704065002744156810317319269353616703971461266623366630566286860746094954917488692311163769982055592293585469507134278692133338040680296272972282096468840075955023554626321640998691337509991015174755340879482761564994220575604464295986716318734958790614256386511071624254800148202158032992106104060322489477270888695161865999464742063610048400682168446592099479850276849813896300533424728615839490187743395276766932881303487146406232128474831642084081646913406399667071429265153209825996726712050669995384948262415809850195873857092430121364367706612624740567049646812912317967852679724355742677595478516935734105228884558662946121448965248454310853412009992306557562891730586425274061246805571483199295820529824752510890894066415203212286661806703081948407474816146696604402062784023582845384806824224421772812384896481914029940763731362394848085469126705937973909664485897310765223599430952026385108802545635609849773735176260)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2967432401262328450003216431404924345888784,51141424389459707588246833062993162340996115420977149949058742118289692512978317475,38483127561230406174446399731499696432519849275049146025325111854450821250086897330224810516832449090854771077332,3465860874031296925161521022729999416308672708499453648789852847582608326040709529363132653,1886785534465018459818443064387671801712258800987365777217430795981535605307941937746846200008070508812,230321530567253515815727066775663767782310650032649434633706204511055683935421120764207804956389646,8497363455532809383943368597846998725336243353952345350441552073954414416601120058892223100090511663458687558858420500,8498302421645778864129669964490101569063584404361420397370629662369942117538656819372359309503958737268733497997111584,1037274509735758473964309901684357389916981235687259992590013458579840811606428473972329850836177193234439677784520,15456547098337508636167665138266838735152275165908033215107982889553288862885543501988814371008086448124396,8497352633448587962120488702061858170995905163338199491852381391734393394748924262857990172795862601054942993265570303]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 27287828718466854098514606267462928061610966908634331094941139992442464488372980365254055189197586396741705950791505800986460123227541819415582168499838392789610222404436611971441463130820286640636288330739180634346381238471002607125973498280789268705395201826489139764414136044417145314310885419402170532668245583795392749246989226094027596527492639807447063859287239290471840118613844711771921019422016467884768038422357222120294274277535911401339567448549633148916926547276793053907232419742836115424170113301475172500022723224461464608182164911963253293661750427788150189025900713395480472667532345944219789665446167417482086069690893034707676018463301754454719237821531802364253728735133902158887190737000460473307382611433706849323724431425673834610662446257087002990859814357776446314987837035613501933402719947881655605589892442112894277326358228099963364062172087993690010834361625376412243543580981402449222406840504780751759576974526411167309938429782599011728075376059649051026049871677522201293928041121805176170227065702451264183482270376005045236704684808538751559839954381198520099091829828687466708286016143205213103934382845611652010474976214220902699596140711218748970558582362804235330157180659977954166504957602504542520145155050099563384973342825001854475788522697261141104482309276480152991537086224875279557845488349494416120704406925749345464841324109212208938226231801238429237228564247044751297036462504726068684846149741846122005839615347799425558374113646021107503452050630200259278695188258325483312296549268289918751789197283546610271998578933506153238168068458724256762456783641340943100278450427907496197009487079780694010409023382789922101285168151893773673886969926396893501320044096193720411712968789652524794007692392595099351935120756977534759156435925530367273429960756034088766595711657940784691068690140384167752312097702941659637348732349587324084724879750166351716816630438520233917161981749474201072635616664547644524311687525774789142169374248812564762457647811522405415571567152225611657602890591424897483372709886704667803657500343722938498317878349846616760326744763829940556201454678949108813545866499483532430020355483405606987664466044086780282269719079776075835348017281141623349699636437907078638129055141691139711496042090162187990866255396887004014194771859623311421864975459494971319576728329100446694743610182632374375705654592783231556013869348234554938640760717288645358741621605048783346635988029178446481307528730842756659839300002042892589683514870390119330819407870068202660790650651775725024531507078994531865945437230001147897033764542527994357680689659103361373462113165235283095545353557840900592383013207262563056299336665535937372486223835109316861240612539938939998493403646065723295648545530774820920699210722305738969433463229760809739207246106149)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1924190739287079933423286633195964598261866034440099275039244869625203140078358308106645102260117418695,230320499812624323619370476151564496796554777656803119712782744083429137893782207977513665922446304,15458322326508018008906983250777309182362806913509911815250566945186823206240575068857038043304177237603307,1037271317131921297641902227277357310761870189270913327612486097947043606038523018763121272071909705348120334939135]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 999770618539760263880529108641705511390564382637010859157875937779262200976667060995960825725647099023507994975639899199090532671347878167100605394030877494941345966725905474278037550538095201269628529430554281882832734031058402369849086493388769705797692689703929403124043873543066891764065639560944855950408317521399586997871160286568037582549927240157213446330367643172532833042079874692016189254010248616259412075357353103227616022081704862690283843901402213718298084446137266459553392008050029620023048693888367317678248881162669727045109129547456616429059956977814602396665270839998359702434258949717400011428034720371899880042765705438488077025919434268503990268844653752930757299481583766560382679691131249546586276711592649659102822637566590538771489371840802565573243637212638708787114378266743668474777554334929110879354130527031657124098321769320552606384576805916964260164455947530594465162460093077786342296551973651665616250463269994292437924303758382592195078042415347725505039824677490944689230800822841381991740822720431310697866815669779882542049102959732902382954718930924732779164250913783991781457987401153170849708288914323077574303148952604209299247784887090123170011033224836856712003549783719400393573179760478193814412248988222743833762246044123491114220033991434355195344434283996351743440710010949654941968842591293365844723086806242669589144459712765699424010600399142750964059904440892350409098517436533412577415428089846578487967910760351131499852639884475256074696103191190981243587893955895460785872655920637802816289786589010568105964277469670450367352728344188676388344250774191751218255368058838682004449553559371586112805002074263744815487088927743775845727892684485282711329602135025177102918858121834957959811583753259656283229779717526063571792107993071985746111259619110303970425012178130122439873164935074172793841890688255510137384299843180124354165784556839204285581090293721132289562400208822521421529544380556355250574993938969938476153500424005908758514536973055571710538393646976443562194652691307561518145937474040912016403406989271912625170706796649568067786432817251998742234502956173869303627546529464599406600400504809694219398267145986469359772222761116524873496422149105686737394368532838220840016072923088674608573919881094769061046221813064861003693882950578454970747777261500021723935253737127265936872071402105949635626042065093831818216160537269063584770802526559001941160108434368631640891996100416453847520474700580045663459776429161438529386313003756572574698705706981299034574113861682028901961947774323437206390913617016566644768540294057450135275551200478744770052412428483912408579288618240570892596507139209936387399552651245343411952464797946948812736745499300399144087096958014575824667711762730524935536287478096576839715024815746448096065628003954020621770634)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [230320499823566770583113073983525938013260865863993516327619396990376689125227467074042090785715517,1886785534522066408995658745805635154820577815530502200206529273332386481065510580214402541318253426153,4718034935064782734864360685978454451694041053060666288334791300056388934288759134331367441069140233627758835025513586059353634303]
def s19 := Replay.carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1291146810670268617638310279440112542692397637580798290640464282970534745935344335208265904299238954342175374445311670410283835436747950111574258882904922378646362418779306680419514306245723091972724152042878725932125696140287403847211852168602104416723557319703218595373929329758296021596333615515454359341817833939149701178675124868556412375006434417746104849665421481881684416609558418340104045568860193645326501400314086269717727132473539048402250088366188403417060675945816213850616746943230241041581622759152806362612341622931022320186727560056480916132476493352239115478773921620877374854196653470249466167989563973208161552614102566702922061404272386131273151860435318500408023899106057729583796360687551176120869040255312139264964906558709770798321273228614984569569447680409888414139417145659981172297906533576498548796516792696408327446493559002245795441787327476993629761121088954663007721899367719265665997964507520700883635995485141972238970587067499183660253066353509233714460235439233862656485731405118250012679182385033163874737814792405325845967156356380226557451595729120501997607696676670163877811461782725412552035077543681017494207119573908870273378274376812737667867788719564027834866568230785560091874744059991449319609305578537002880842271279929254599661602230119737703905195749751111494644227392508702438843055535526015825854889736971880490969588277824203810589315412222115852872495062332458697597500258161248298311723410335933926731080473127176541532084654106094450370387331551841448196121798989903826662126734523820053717881099917405732351173887868308673002242829443797933646560984675450574892095090484732488697535277287136161313444421293712408260079996347005061785070821091766020000453050121995323099659294636201366144141938818348840765352189232300851062014002043622271810755513459313526311021762519486899913796025744831219921193333030498982955286230331109178960384214417656597856305180386807617593379770314024181441259811565386737158388651398847720953538402097611180558235737265694487612901112502215472724324042933662378432316776365813132960425334574672565488509151914847993519880372269167302808773013570082604861137546866056654279105740166984880490352308632884222476519869386662577263462811373905610679957307982917493021952209617388782875011092022909742767726788255951634111060725131179694110984077567968705584819517668644479499053459208990901317432048132024723578299712856952265414309935001844499013534634525564948756856150019202826741868045285812900124965440575315229527409437820402556808793076898382923544194115944010680248089291714188334992547028857222555540227333031087475949746654960584155598049040658548624299631148909179066717303711436642581650017511027748083190137817761976359160051383129973969059286693518223238747870682855591091458324077879636863336309407734652494973)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [124841914665666640597537384394322911132322358869770427214296754810660673065095944690841181]
def s20 := Replay.carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 94 s19 13824 (Replay.Compact.unpack 94 13824 123625433581607211800364691201234631824910646788649120415190115626824481728093421187051001551872592919002511763020611228121826608328086571955506523915157821124361443935292820513035679343353023633116519081441843706317592956289147403581906138485370312586663331957331425149109901365125163315254454348683402053835014025204620184430338341462922047715952398891797119688365085985252710791158310632243983820320351531470504905710198360464648714107908503686849289350749802929419388464686101856730965549139271818974700793388720488961)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345755866212204890666336280835143001119990586994390725269653553800 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 13917
  rw [show get s20 13917 = 3618503004345755866212204890666336280835143001119990586994390725269653553800 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345755866212204890666336280835143001119990586994390725269653553800)
    (b1 : f 1 = true)
    (b3 : f 3 = true)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b15 : f 15 = false)
    (b17 : f 17 = false)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b33 : f 33 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b79 : f 79 = false)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345755866212204890666336280835143001119990586994390725269653553800 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345755866212204890666336280835143001119990586994390725269653553800 : Nat).testBit z.val → z.val=3 ∨ z.val=7 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=30 ∨ z.val=34 ∨ z.val=45 ∨ z.val=53 ∨ z.val=66 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=158 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b15,b17,b22,b26,b33,b49,b51,b61,b65,b76,b77,b79,b86,b90,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have b15 : plus l z d 15 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
  have b17 : plus l z d 17 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 17 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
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
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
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
  have b76 : plus l z d 76 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j4.mp (eq.mp a))
  have b77 : plus l z d 77 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 12 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 12 1) (portPin (p:=z) (d:=d) (t:=l) hp 12 1 ins (by decide))
  have b79 : plus l z d 79 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b15 b17 b22 b26 b33 b49 b51 b61 b65 b76 b77 b79 b86 b90 b102 b113 b125
