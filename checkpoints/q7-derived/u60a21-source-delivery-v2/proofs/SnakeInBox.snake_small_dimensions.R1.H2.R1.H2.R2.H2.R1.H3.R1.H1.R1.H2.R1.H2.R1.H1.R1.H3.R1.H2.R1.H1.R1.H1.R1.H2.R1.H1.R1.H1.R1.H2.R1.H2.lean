import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 1267728283084220674327277469824)) (leaf 4210987)) (.fork (leaf 792339658304644129070137147440) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 26940249612303) (leaf 732911281978543932467369508872)) (leaf 74225826193411)) (.fork (leaf 4473335) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 53025075)) (leaf 4456879)) (.fork (leaf 55269957) (leaf 54548973))) (.fork (.fork (leaf 123708011454609) (leaf 472369652513)) (.fork (leaf 106114751783085) (leaf 478275953455))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 53331750395921)) (leaf 4587989)) (.fork (leaf 647) (leaf 44025258081))) (.fork (.fork (leaf 132505178579145) (leaf 41877512257)) (.fork (leaf 95111849844781) (leaf 102814740275227)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 120406926254107)) (leaf 129207851311203)) (.fork (leaf 132503030833297) (leaf 54628696190))) (.fork (.fork (leaf 131403384938639) (leaf 138001260044443)) (.fork (leaf 16516627844052246619) (leaf 40266702889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 7 (by decide)),(monoC true 10 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16084282273381965851) (leaf 625)) (leaf 57088803)) (.fork (leaf 4473321) (leaf 56498907))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 585)) (leaf 87421577486363)) (.fork (leaf 101716972740661) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 443912020691) (leaf 58039191)) (leaf 4399639)) (.fork (leaf 136905775308983) (leaf 12645390409731))) (.fork (.fork (leaf 4571585) (leaf 61029808365607)) (.fork (leaf 4424165) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 56875785)) (leaf 4325661)) (.fork (leaf 141300197695649) (leaf 451160662759))) (.fork (.fork (leaf 4456857) (leaf 124801348558915)) (.fork (leaf 871577492225609516479488393248) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 437468783299)) (leaf 18144022437905)) (.fork (leaf 52212482138) (leaf 47782756376))) (.fork (.fork (leaf 17043571204103) (leaf 4424141)) (.fork (leaf 645) (leaf 57990033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 8 16 7 (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 123709085556937)) (leaf 55253571)) (.fork (leaf 42334217707533) (leaf 4555183))) (.fork (.fork (.fork (leaf 4538837) (leaf 106115288703129)) (leaf 106113677910169)) (.fork (leaf 67623924883483) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 812149115899509319876720754696)) (leaf 124802288115811)) (.fork (leaf 57105189) (leaf 24740957921293))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 127008828055651)) (.fork (leaf 80814775779332) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 85221748859011)) (leaf 114912455172233)) (.fork (leaf 57662313) (leaf 134702322065461))) (.fork (.fork (leaf 110511187370119) (leaf 141304224751809)) (.fork (leaf 91818818592899) (leaf 132506252353741)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 58384705)) (leaf 4596271)) (.fork (leaf 464449839883) (leaf 123708011454621))) (.fork (.fork (leaf 44964896879) (leaf 4522493)) (.fork (leaf 99517413531813) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 4292891)) (leaf 69823350956063)) (.fork (leaf 4489679) (leaf 135804653068439))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 55089711)) (leaf 58384669)) (.fork (leaf 55073325) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4440525)) (leaf 134705544077493)) (.fork (leaf 641) (leaf 54319569))) (.fork (.fork (leaf 40132468775) (leaf 88521357615255)) (.fork (leaf 114912724033613) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 58384737)) (leaf 58384685)) (.fork (leaf 58384725) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 100616656707719) (leaf 15976151900248694787)) (.fork (leaf 455456154355) (leaf 124801482776643)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 1129071441495734758279226654792)) (leaf 132506789159081)) (.fork (leaf 76425118900227) (leaf 124808731320451))) (.fork (.fork (leaf 107211712913411) (leaf 56711925)) (.fork (leaf 68725718556749) (leaf 55630449))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩,(endC h 13 true (by decide))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(endC h 21 true (by decide))⟩,⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 87421577420827)) (leaf 4440531)) (.fork (leaf 51407077454) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 53332287348761)) (leaf 455590388467)) (.fork (leaf 85214097530891) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 53332287234073)) (leaf 138004616012003)) (.fork (leaf 53330676293663) (leaf 138004481400955))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 52228882915351)) (.fork (leaf 132507057627309) (leaf 16084238292916330507))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4342041)) (leaf 43432789811215)) (.fork (leaf 4587981) (leaf 56627600613383))) (.fork (.fork (leaf 4588005) (leaf 435857973953)) (.fork (leaf 4506001) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 125909316690019)) (leaf 250)) (.fork (leaf 136904298930329) (leaf 440556167885))) (.fork (.fork (leaf 15940131898786537499) (leaf 54172095)) (.fork (leaf 124801482793059) (leaf 911196409186092210183895384112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(monoC true 8 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 130306155323469)) (leaf 119307280490633)) (.fork (leaf 106115691372719) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 56924943)) (leaf 4522465)) (.fork (leaf 4424129) (leaf 48934106505287)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 119311441272983)) (leaf 55958169)) (.fork (leaf 127007083520135) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 4506083) (leaf 69825498701855)) (.fork (leaf 615) (leaf 4473337))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 55040553)) (leaf 4260161)) (.fork (leaf 54909465) (leaf 470624609051))) (.fork (.fork (leaf 54352341) (leaf 476799378221)) (.fork (leaf 1059748007188411278803332268172) (leaf 16223858129850556443)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 4571567)) (leaf 4227333)) (.fork (leaf 68727597867061) (leaf 128105521160329))) (.fork (.fork (leaf 88521357598865) (leaf 18144022454295)) (.fork (leaf 4506061) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 7 (by decide)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 43435608825863)) (leaf 52822711)) (.fork (leaf 21441483431939) (leaf 128107668906121))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 53975463)) (leaf 89620063739907)) (.fork (leaf 56628540153895) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4366867)) (leaf 931005867666333555936184696888)) (.fork (leaf 56187573) (leaf 53188935))) (.fork (.fork (leaf 122) (leaf 140204578398331)) (.fork (leaf 72019286728707) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 577)) (leaf 106114751766673)) (.fork (leaf 34636696870935) (leaf 4243813))) (.fork (.fork (leaf 4407727) (leaf 4506089)) (.fork (leaf 85214231748619) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 135805726941411)) (leaf 103915996749877)) (.fork (leaf 4358441) (leaf 99513654517813))) (.fork (.fork (leaf 4424109) (leaf 55777923)) (.fork (leaf 4407703) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 461630923525)) (leaf 4538785)) (.fork (leaf 4276505) (leaf 136904835899593))) (.fork (.fork (leaf 4227393) (leaf 56630151028807)) (.fork (leaf 58384761) (leaf 132504104607917)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4588033)) (leaf 56892171)) (.fork (leaf 69827109511271) (leaf 476665144109))) (.fork (.fork (leaf 4407791) (leaf 698225385127853240133640929290)) (.fork (leaf 141304358772929) (leaf 65427989127267))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 125908377215173)) (leaf 629)) (.fork (leaf 117111747322053) (leaf 734096635537178628))) (.fork (.fork (leaf 106115288719541) (leaf 43488321625)) (.fork (leaf 437603017411) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 4260113)) (leaf 671)) (.fork (leaf 1188499817268455153417153937504) (leaf 69825498701903))) (.fork (.fork (leaf 120407060602907) (leaf 54729219)) (.fork (leaf 132507192058031) (leaf 438945358537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 11 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 107212249784323)) (leaf 137997233119347)) (.fork (leaf 58384665) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 127005338427527)) (leaf 4473301)) (.fork (leaf 58399683) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 112707257475149)) (leaf 4342043)) (.fork (leaf 53332689936415) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 52228882915343) (leaf 38655893521)) (.fork (leaf 80823433846787) (leaf 70927023743041))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 58219437)) (leaf 693292364427837485998026178568)) (.fork (leaf 53795217) (leaf 112711552966797))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1178595087991454503742496538716)) (.fork (leaf 55530505150469) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 29139004465157)) (leaf 4456953)) (.fork (leaf 4522497) (leaf 4473271))) (.fork (.fork (leaf 70926889525313) (leaf 681)) (.fork (leaf 1010224360840251973481320841240) (leaf 52642485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 53221707)) (leaf 66526426865737)) (.fork (leaf 461496689413) (leaf 133))) (.fork (.fork (.fork (leaf 53598585) (leaf 109410601984131)) (leaf 46440415236)) (.fork (leaf 56908557) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 693292363247137775041065943048)) (leaf 85214231765019)) (.fork (leaf 58022805) (leaf 26941055115281))) (.fork (.fork (leaf 49796268086) (leaf 14844413698051)) (.fork (leaf 24740152582149) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 46734412161093)) (leaf 120407194820635)) (.fork (leaf 127008828317795) (leaf 4456873))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 62128917192781)) (.fork (leaf 141302345244833) (leaf 67627683438643)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 66528305913909)) (leaf 112707257376845)) (.fork (leaf 110511187435657) (leaf 132506252353681))) (.fork (.fork (leaf 53565813) (leaf 136903761928345)) (.fork (leaf 53778831) (leaf 4489645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 72019286745091)) (leaf 139103322218701)) (.fork (leaf 53205321) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 657)) (leaf 106114751766697)) (.fork (leaf 112711552868493) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320742936)) (leaf 985462536780692576485103419406)) (.fork (leaf 66526426865689) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4309291)) (.fork (leaf 54532587) (leaf 1238016210762704572061983604852))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 827006209981051255601953849414)) (leaf 4530727)) (.fork (leaf 99509896388629) (leaf 466194883345))) (.fork (.fork (leaf 114912723574861) (leaf 119311441764553)) (.fork (leaf 4432411) (leaf 4456871)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 70927023824991)) (leaf 4555235)) (.fork (leaf 4325697) (leaf 51132995575837))) (.fork (.fork (leaf 442301211343) (leaf 693292364427729395758477246472)) (.fork (leaf 62129453998121) (leaf 85216110796819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 7 14 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 53332287299657)) (leaf 1143928535060736335292688089166)) (.fork (leaf 100617059377319) (leaf 85216110813211))) (.fork (.fork (.fork (leaf 4292893) (leaf 841863304062557166928214392852)) (leaf 4309293)) (.fork (leaf 4497955) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 57629541)) (leaf 4596271)) (.fork (leaf 128106594902153) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 109411004637315) (leaf 66526963769417)) (.fork (leaf 1064700371365736244199323451438) (leaf 4358523))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 97318389293101)) (leaf 1158785629363639204299945443412)) (.fork (leaf 140204578660475) (leaf 463107498759))) (.fork (.fork (leaf 70927023808577) (leaf 55827081)) (.fork (leaf 123710025162959) (leaf 54368727)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 87421711769627)) (leaf 136901614280857)) (.fork (leaf 69826572574823) (leaf 116008879808643))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 47245819920)) (.fork (leaf 52229017165851) (leaf 66524279136309))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(monoC true 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 46574649350)) (leaf 57731273482279)) (.fork (leaf 4473237) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 4522401) (leaf 85218258296859)) (leaf 970605442699177659059233914888)) (.fork (leaf 132506789388457) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4473303)) (leaf 673482905652376172523805573128)) (.fork (leaf 112707257344069) (leaf 4440549))) (.fork (.fork (leaf 55530505183301) (leaf 1109271653573446052925511303232)) (.fork (leaf 56531679) (leaf 55974555))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 44535522664463)) (leaf 639)) (.fork (leaf 136905641205941) (leaf 57826173))) (.fork (.fork (leaf 42334217805837) (leaf 57269049)) (.fork (leaf 593) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 132506252353737)) (leaf 95115071070253)) (.fork (leaf 16228415060087103611) (leaf 4538829))) (.fork (.fork (leaf 136901614280873) (leaf 124805778268291)) (.fork (leaf 4407759) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(monoC true 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 851768033450251791294591041560)) (leaf 138001394393243)) (.fork (leaf 141302345474209) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 4489665)) (leaf 732911280207620468745741565960)) (.fork (leaf 46734143692805) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 66524279119897)) (leaf 653)) (.fork (leaf 53823291506) (leaf 56335047))) (.fork (.fork (leaf 55220799) (leaf 53002939)) (.fork (leaf 434515632827) (leaf 58384753))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 137996964618331)) (leaf 4276521)) (.fork (leaf 1247920940039705221736103870584) (leaf 136904298930389))) (.fork (.fork (leaf 62127843418129) (leaf 70927023808625)) (.fork (leaf 52883652708) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 141303419248833)) (leaf 85218258313243)) (.fork (leaf 4506031) (leaf 226))) (.fork (.fork (leaf 132503030849709) (leaf 16223910910703919227)) (.fork (leaf 827006209981051255601953816590) (leaf 53286355050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 454113813233)) (leaf 911196408632676376074215096368)) (.fork (leaf 62125695672361) (leaf 16512158879041675419))) (.fork (.fork (.fork (leaf 42817151055) (leaf 1030033818471898054197563752480)) (leaf 1129071441495734758279361364040)) (.fork (leaf 473577759523) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 443777786579)) (leaf 4407799)) (.fork (leaf 45636067449) (leaf 4334095))) (.fork (.fork (leaf 95111044505613) (leaf 18144022437911)) (.fork (leaf 940910596906454227163330347068) (leaf 51132727140421))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 34636696870927)) (leaf 136904298930377)) (.fork (leaf 464852542219) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 62125695672337) (leaf 56351433)) (.fork (leaf 136905372803273) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 633)) (leaf 123709890928845)) (.fork (leaf 137997098901619) (leaf 17044242358287))) (.fork (.fork (leaf 66527500754985) (leaf 66524279119913)) (.fork (leaf 668530540958600925356459376646) (leaf 62127843434573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 445120127705)) (leaf 107211175518211)) (.fork (leaf 457201197817) (leaf 106115288703145))) (.fork (.fork (leaf 54696447) (leaf 4522389)) (.fork (leaf 4555177) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 18144022454287)) (leaf 1109271653573455062324326301760)) (.fork (leaf 88521223381137) (leaf 4260121))) (.fork (.fork (leaf 57056031) (leaf 1208304440598833875863278518376)) (.fork (leaf 102814739554331) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4440501)) (leaf 436126442177)) (.fork (leaf 50601672770) (leaf 4456929))) (.fork (.fork (leaf 43756789853) (leaf 136905641074869)) (.fork (leaf 68727329169461) (leaf 4456951)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 1188490447982663666200514658400)) (leaf 53331750412365)) (.fork (leaf 931005867408065628105368862776) (leaf 432904823479))) (.fork (.fork (leaf 4374801) (leaf 58384695)) (.fork (leaf 46732801122309) (leaf 123705863954585))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 119311307448473)) (leaf 132505178546321)) (.fork (leaf 732911281978543932467369525284) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 673) (leaf 931005867666333557036501762104)) (leaf 4440493)) (.fork (leaf 100617059360903) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 35736342732825)) (leaf 141304224555201)) (.fork (leaf 1079557465668652625655670014100) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 4571523) (leaf 68725718491165)) (.fork (leaf 123709622493385) (leaf 131403384971407))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 1242968575382764907675556167798)) (leaf 69827243532351)) (.fork (leaf 4571529) (leaf 35738221977645))) (.fork (.fork (leaf 58384681) (leaf 767577834835439091427274276886)) (.fork (leaf 4555201) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 464584073995)) (leaf 55056939)) (.fork (leaf 53332555767837) (leaf 55810695))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 4342113)) (.fork (leaf 812149115899509316028228730888) (leaf 109411541508227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 92919001325703)) (leaf 4309253)) (.fork (leaf 1010214688548219814063071363096) (leaf 4227345))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 138003542139035)) (leaf 125909315919971)) (.fork (leaf 83022322917507) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 4268551)) (leaf 70927023743073)) (.fork (leaf 124805644050563) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 4391269) (leaf 117110136316053)) (.fork (leaf 55401045) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 1109271653573455062323789299776)) (leaf 136904835801289)) (.fork (leaf 48051224604) (leaf 139105066262651))) (.fork (.fork (leaf 56367819) (leaf 54335955)) (.fork (leaf 665) (leaf 713101823203226734181090525200)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 112713163448397)) (leaf 911196409186092209084383756336)) (.fork (leaf 631) (leaf 54893079))) (.fork (.fork (leaf 31339772813353) (leaf 68725987057741)) (.fork (leaf 4505993) (leaf 76424849481731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(monoC true 9 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 141303956299993)) (leaf 134702322458677)) (.fork (leaf 92918464454791) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 871577492225609516479219892256)) (leaf 470758843163)) (.fork (leaf 4522463) (leaf 138001528610971)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 1208304440598833875863278780520)) (leaf 1188499817268446144018875940960)) (.fork (leaf 4374789) (leaf 4555189))) (.fork (.fork (leaf 4374827) (leaf 990414902064898750246649135120)) (.fork (leaf 792339658304644129070137081888) (leaf 441898509007))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 131405666967751)) (leaf 439079592649)) (.fork (leaf 575) (leaf 91818415939715))) (.fork (.fork (leaf 435992208065) (leaf 35737416605713)) (.fork (leaf 1223161534459014884902752075886) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1158785629363652716749034913876)) (leaf 61029942616163)) (.fork (leaf 29138736029701) (leaf 472235418401))) (.fork (.fork (leaf 35738356211743) (leaf 4235779)) (.fork (leaf 58186665) (leaf 1163730740281207899548793618518))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 16084304263614980227)) (leaf 443509318355)) (.fork (leaf 44535388905489) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 140204577906811)) (leaf 72018749874179)) (.fork (leaf 935920755438411884356153589818) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 123705863938201)) (leaf 99513654485013)) (.fork (leaf 31339638497305) (leaf 62127843418185))) (.fork (.fork (leaf 138003407790235) (leaf 467805692693)) (.fork (leaf 122606352326811) (leaf 119311441764563))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 72018481422339)) (leaf 72022507970563)) (.fork (leaf 44) (leaf 102814874558491))) (.fork (.fork (leaf 476933612333) (leaf 4522391)) (.fork (leaf 35737953558581) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 132507057823917)) (leaf 56138415)) (.fork (leaf 18143888236565) (leaf 50467438656))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 46732801155093)) (.fork (leaf 99509627953173) (leaf 43431850270727))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 127008827564131)) (leaf 124808194449539)) (.fork (leaf 4473317) (leaf 53401953))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 70926889590881)) (leaf 31339772813337)) (.fork (leaf 16079734143533146123) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304358904033)) (leaf 4473241)) (.fork (leaf 911196409186092210184164016208) (leaf 4243757))) (.fork (.fork (leaf 48453926946) (leaf 132507191861423)) (.fork (leaf 86322065793051) (leaf 132506789388489))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 15971647750865510403)) (leaf 1084509830362490931464203714614)) (.fork (leaf 827006209980988204657079271438) (leaf 1030033819615609698666218192928))) (.fork (.fork (leaf 55450203) (leaf 35736342700049)) (.fork (leaf 101716973494325) (leaf 88520417992841)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 737863646672391243276268879882)) (leaf 139105067163771)) (.fork (leaf 4456905) (leaf 29140078338053))) (.fork (.fork (leaf 136905372803241) (leaf 62128917192783)) (.fork (leaf 5014110) (leaf 112705378295821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 67627817787491)) (leaf 56171187)) (.fork (leaf 70927023349823) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 470893077275) (leaf 47832447000599)) (leaf 54680061)) (.fork (leaf 48856629288) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 643)) (leaf 4210959)) (.fork (leaf 66527500738601) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 4538769) (leaf 5021748)) (.fork (leaf 767577834835439090877182820374) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4358443)) (leaf 4588001)) (.fork (leaf 137997233119323) (leaf 97318524526737))) (.fork (.fork (leaf 4587983) (leaf 122609976631447)) (.fork (leaf 66527500755017) (leaf 138004750229731)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 4276569)) (leaf 70926889394241)) (.fork (leaf 1228113899115946189564484649072) (leaf 58384719))) (.fork (.fork (leaf 57465681) (leaf 4473289)) (.fork (leaf 66528440279095) (leaf 66528037642341))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 4555237)) (leaf 35736342749201)) (.fork (leaf 1064685864255900868649226977326) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4473333)) (leaf 4227357)) (.fork (leaf 1030033819615609698666218127392) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 46173003905)) (leaf 62128917192777)) (.fork (leaf 138001260109979) (leaf 53328528777233))) (.fork (.fork (leaf 4571561) (leaf 742796666782183246296282071052)) (.fork (leaf 138004481663099) (leaf 78624276406403))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4563499)) (leaf 53332555767885)) (.fork (leaf 140203907735727) (leaf 55530236715013))) (.fork (.fork (leaf 141304224686273) (leaf 123709622067353)) (.fork (leaf 16079778123998781467) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 139105066770555) (leaf 118207768879239)) (leaf 599)) (.fork (leaf 123709085556881) (leaf 4505987))) (.fork (.fork (leaf 4440533) (leaf 43085619283)) (.fork (leaf 457066963705) (leaf 45099130993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 673482905652448238364382052364)) (leaf 58006419)) (.fork (leaf 4473239) (leaf 55990941))) (.fork (.fork (leaf 4563499) (leaf 4506085)) (.fork (leaf 130) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 99509896421429)) (leaf 30238650343447)) (.fork (leaf 4588017) (leaf 96218744414351))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 62129722466349)) (.fork (leaf 35737416605737) (leaf 4588003))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 65427854876743)) (leaf 110512261111943)) (.fork (leaf 61029808365639) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 70925010280529) (leaf 440690401997)) (.fork (leaf 121509793341517) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 1105924)) (leaf 69823350956087)) (.fork (leaf 132505178595533) (leaf 123709890863261))) (.fork (.fork (leaf 56548065) (leaf 132505178579089)) (.fork (leaf 464718308107) (leaf 4489713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4243741)) (leaf 98)) (.fork (leaf 72022507954179) (leaf 42414448713))) (.fork (.fork (.fork (leaf 54139323) (leaf 7129)) (leaf 57731273269289)) (.fork (leaf 70927023611969) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 88521357615247)) (leaf 16228362279233740827)) (.fork (leaf 53008689) (leaf 58384657))) (.fork (.fork (leaf 17044108140551) (leaf 4538755)) (.fork (leaf 1129071441495703231432567619656) (leaf 85214097530899))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 70927023808609)) (leaf 62129454227497)) (.fork (leaf 55528894341157) (leaf 442032743119))) (.fork (.fork (leaf 51809779796) (leaf 110510650499207)) (.fork (leaf 4473315) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 47380054034)) (leaf 1049843277800734667185996464168)) (.fork (leaf 99509359501333) (leaf 43354087511))) (.fork (.fork (leaf 85216110829595) (leaf 96217938927759)) (.fork (leaf 139100905971885) (leaf 35736342749209))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 53328528744465)) (leaf 123710025179351)) (.fork (leaf 673482905652448238364382035976) (leaf 131405532487823))) (.fork (.fork (.fork (leaf 4506097) (leaf 112705378295877)) (leaf 792339655980340863884071403552)) (.fork (leaf 30238247673863) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 66528037642313)) (leaf 136905372803301)) (.fork (leaf 4235779) (leaf 16512123694669062235))) (.fork (.fork (leaf 55531042021381) (leaf 4424117)) (.fork (leaf 4522421) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 990414902064898750246649167888)) (leaf 46843117578)) (.fork (leaf 990414902064898750246514917392) (leaf 58384765))) (.fork (.fork (leaf 106115691307167) (leaf 96218610196615)) (.fork (leaf 473846227747) (leaf 141303956250849)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 1228113899115955198962762645616)) (leaf 4456943)) (.fork (leaf 437334549187) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 4227361) (leaf 4440451)) (.fork (leaf 29140078370853) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 4358445)) (leaf 965653078595662189055595044870)) (.fork (leaf 53330676293661) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 33538661785629)) (leaf 136903762026697)) (.fork (leaf 53959077) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 106115557138605)) (leaf 445254361817)) (.fork (leaf 68727060930605) (leaf 84122371432583))) (.fork (.fork (leaf 58384741) (leaf 172)) (.fork (leaf 732911281978543928618877485064) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 123708011454617)) (leaf 123705863954577)) (.fork (leaf 4530727) (leaf 4456897))) (.fork (.fork (leaf 57285435) (leaf 812149115899509319876720771140)) (.fork (leaf 70926889525345) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 62129454243913)) (leaf 4571537)) (.fork (leaf 129207986053219) (leaf 38521659407))) (.fork (.fork (leaf 44535523156041) (leaf 1005262323854377006304043515926)) (.fork (leaf 54494462076) (leaf 136904835670185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 4424089)) (leaf 70926621139049)) (.fork (leaf 58203051) (leaf 57730333745223))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 4473257)) (leaf 4268551)) (.fork (leaf 4424105) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 53332555702301)) (leaf 52231030431771)) (.fork (leaf 439213826761) (leaf 125906229502117))) (.fork (.fork (leaf 112706183635021) (leaf 141304358969537)) (.fork (leaf 66526426767385) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4587987)) (leaf 51944013910)) (.fork (leaf 4522451) (leaf 4342033))) (.fork (.fork (leaf 128108608430249) (leaf 4555191)) (.fork (leaf 970605443289509498214958530568) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 56515293)) (leaf 871577492225609516479488393296)) (.fork (leaf 16516663028424859803) (leaf 134702322327605))) (.fork (.fork (leaf 130307497500845) (leaf 4358465)) (.fork (leaf 4587977) (leaf 970595771292620742025836265480))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4538849)) (leaf 134705812644067)) (.fork (leaf 453979579121) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4506029) (leaf 136904835899561)) (leaf 53582199)) (.fork (leaf 655) (leaf 1208304440340565946931072008296)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 86322064891931)) (leaf 140200686117039)) (.fork (leaf 4571549) (leaf 55417431))) (.fork (.fork (leaf 129207851573347) (leaf 48185458718)) (.fork (leaf 4309265) (leaf 101717107974297))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 649)) (leaf 35737953542169)) (.fork (leaf 106113677861009) (leaf 39192829977))) (.fork (.fork (leaf 42145980485) (leaf 1064700371882249584611865968782)) (.fork (leaf 138003407855771) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 137997098901595)) (leaf 4325755)) (.fork (leaf 120406926319643) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 475322802985)) (.fork (leaf 53331750395977) (leaf 4243717))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 62126769446957)) (leaf 45501833335)) (.fork (leaf 113811198697607) (leaf 478410187567))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4456849)) (leaf 4301323)) (.fork (leaf 123709085196433) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 53762445)) (leaf 53942691)) (.fork (leaf 1005271995260933923337441165334) (leaf 5014111))) (.fork (.fork (leaf 134702591025205) (leaf 18143888220177)) (.fork (leaf 35736342732817) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 1049843277800703140339202981928)) (leaf 114912724066449)) (.fork (leaf 1049843277800734667185862017064) (leaf 89619526868995))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4325657)) (.fork (leaf 131407143526567) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 89619258433539)) (leaf 15935627749403353115)) (.fork (leaf 141303956250817) (leaf 140204578791547))) (.fork (.fork (leaf 123709622493337) (leaf 102814740209691)) (.fork (leaf 57645927) (leaf 118209782145159))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 42334217674757)) (leaf 4522397)) (.fork (leaf 812149115309177476872504115208) (leaf 4276553))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 473711993635)) (leaf 139104127393965)) (.fork (leaf 583) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 124806046703747)) (leaf 58383297)) (.fork (leaf 443643552467) (leaf 57252663))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 125907840344261)) (.fork (leaf 56631493189671) (leaf 466060649233))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 112706183602251)) (leaf 955748349207967563039883952259)) (.fork (leaf 99515801968661) (leaf 4424081))) (.fork (.fork (leaf 16079800114231795843) (leaf 673482905652448238364382052360)) (.fork (leaf 101716973658265) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 110512261243017)) (leaf 91819355463811)) (.fork (leaf 58384693) (leaf 112705109844037))) (.fork (.fork (leaf 55614063) (leaf 53746059)) (.fork (leaf 4456887) (leaf 4489633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(monoC true 6 2 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 4538831)) (leaf 4555181)) (.fork (leaf 4522423) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 4260137) (leaf 55433817)) (.fork (leaf 140204713140347) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4506057)) (leaf 42336097181701)) (.fork (leaf 57613155) (leaf 66527500509225))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 1010224360840251973481186525208)) (.fork (leaf 68726792233005) (leaf 55237185))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 5021876)) (leaf 53330676293649)) (.fork (leaf 99516339658901) (leaf 4505999))) (.fork (.fork (leaf 4407775) (leaf 123705863905425)) (.fork (leaf 57449295) (leaf 127004935774343)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 54499815)) (leaf 473980461859)) (.fork (leaf 62127843385361) (leaf 53328528793617))) (.fork (.fork (leaf 7194383321030331514884) (leaf 72022508003331)) (.fork (leaf 54876693) (leaf 97318390276241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f640a3878d10060f6c0384b1b95c2049258cc72b138209f258bc00f16270cd42454ac995922b14483803509fe0a94156823702e618bc5674ad98e162b5c4dc89b315b12bee18b8a0d1412280c51e86c9118e143c4a38aed0c162bec2334b15952e1fb42f884b91622144c1f78b15158a241c5648a8f046e05cc566862f05c22b3c1fd82ad064a13fc128812b02ae2c4a58ac2a506ce26fc1564b138b662c12588ca8f0a9a2c1a587c2410d8e29f454087d2961b2a44585c69f01ea2c12584c54d15222c1e3828b0593760db2581c93f128a25244a58678959b2b1448389ed13d208dc0b9862f15992c0657a8647042a2bfe4578afd8a1e238257dc825075928f65758317016e1b24323850f0b1e238451e8af9842a2bd257bc8590b0a099a57ac88115ea24e449d880d08ce01f420c4af595861f1407586fd00fa20344a0846695e7098c518858e95e3177c575c1e515df1d8410a888115da2bbc49d894115d52bbe57782870d321d841738215118e01f4502846695df03ac20c87c5158624e440689fd13fe119c46385ad05ce1a62576c93d12862bae47d8ac3101a2ba637e87c495cf0a941b383ee95cb24fc4a2867903152b8e51b8a3f15bd2b861f287bf09860ffc51b8a3f027a01842b18719123200bc2bd8adf8b1e25941314add927e251447d8ac3101a01643e286fd15b70eb42334ad9842e016a56ac87f15a92b5e2d58ad58d5e0f2a569cad312ca25bc1318a33118d2b4e2c78a311476098c4b388c695a30f5c4f286c0959f279c4f58acd87ae2ac43604acb855a279c3f68ab307ad2b264508ac7908a2b164838304958718942924ac189921a240cc4abf89920e6c0cc4abd899216640cc4abb899209d40cc4ab989921bbc0cc4ab78992036c0cc4ab589921ec40cc4ab38992132c0cc4ab189920cfc0cc4aaf8a3e165a556c1f70b2d2aae1c48596955323cc2cb4aa78dda1dac2644aa58dda12242644aa386de1bb2550c03d0dd92a7e46c86ec953b103c3764a9b8cba1bb254cc6ed0982101a54bc6ed031e101a54ac6ed0b22101a549c6ed04ca101a548c6ed019a101a547c6ed1192101a546c6ed05ae101a545c6ed0e92101a544c4c90366035a543c4c9069e035a542c4c9002a035a541c4c91246035a540c6ed0de20cea53fc6ed08160cea53ec6ed01c20cea53dc6ed0f6e0cea53cc8970b2d29de06b85c1099129d606b829b099129ce06b8713099129c606b842d099129be160859694db1ce42cb4a6b88b2165a534c12d0b2d299e3ff859694cb14542cb4a6383da165a530c66b0b2d297e1c0859694bb012c2cb4a5b86d2165a52cc33b01461bb252bc33b113e1bb252ac33b0b9a1bb2529c33b05461bb2528c3b301ad293e44380d6949b16c406b4a4b81ae03143d74a4981ae23043d74a4781ae17bc3d74a4581ae0b3c3d74a4381ae1d043d74a4181ae11943d74a3f81ae04dc3d74a3d81ae20243d74a3b81ae14843d74a3981ae07e43d74a3781ae19cc3d74a3581ae0e2c3d74a3381ae014c3d74a3181ae23d43d74a2f81ae1bd419d4a2d81ae038c19d4a2b81ae1ef419d4a298c8a165a513c3150b2d289619d885101ad288e074833a94431f0c19d4a1f89be0cea50ec1b50675286e1a8833a9433005c19d4a17924a0cea50ac6530675284e191833a94231e6c19d4a0f867604cc0004a0d867620140004a0b867614640004a09867607c40004a07867619bc0004a0586760e140004a03867601340004a01867623bc00049ff8676185c00049fd86760bc400049fb888606624fcc113033127de46a819893eb066449984c893e7066433184c893e30ccc0cc49ef833221b426449ed833209ac26449eb8332101426449e98332233c26449e783320b7426449e583321d4c26449e383321d9420349e1833220ac20349df877e09ca4eec09104e5276e2dd827293b30a5c13949d78e1a09ca4eac39f080d274e037840693a321ec20349cf8b42101a4e6c27b080d272e206840693931ee420349c789a6101a4e2c40710161bb24e1c4070a461bb24e0c4070ee21bb24dfc40709221bb24dec4070ac21bb24ddc40707921bb24dcc91704e526de3d78311033126d60ae8272936720bc13949b18aa609ca4d7c21d04e526b6352827293570eec13949a984e601ac2cb49a784e621d42cb49a58b3609ca4d1c273099a165a4d0c273033a165a4cfc2730682165a4cec273000a165a4cdc27301a2165a4ccc3e704e5265e25b87ae932b06143d7499390ba1eba4c8c5890f5d263e12c87ae931b1b743d7498b87ea1eba4c4c0c10f5d261e45e87ae930b17a43d7498385e61eba4c0c7af077a035a4bfc7af011e035a4bec7af111e035a4bdc5b90f5d25e63d780fd01ad25de3d787d501ad25d63d784ed01ad25ce3d781c701ad25c63d7835901ad25be3d7801f01ad25b63d7890d01ad25ae3d7863501ad25a63d7830901ad259e3d7878701ad25963d784a501ad258e0a6827292c3207c139495f842209ca4aec69104e5256e1d2827292b300042d287ae92af086400049558d4200024a9c01900012546000843d0675253e00087e30675253600085010675252e00080370675252600085ff0675251e00087570675251600084730675250e0008815067525060008533067524fe0008207067524f60008399067524ee0008069067524e600088730675) (ReplayFast.packedGroup 6 0x324622a8002991f281c5008af5042a282c0d68869019e28fc2958aff11fe1ac408349f7979618fc4fb81ce991b0ab43f6836718d1322e1fb8c2f10dd32261eb82ad0fda15a4334843b123e22d2631c38d18c5321e33487ec990b1e341ed4c838d821e0435c4c81818604ec19e4c7f85a213cc3108096977f236c517cbbf145d2a1e3df84c307fe2a1a63ec3350bd531b64f58ab515762afc1eb86c118da1fb2567c49f07a615a43c08ace98f7095c2e84c2d96ee30b2638c87918e131e619a888c97bb2f741564c7797ba0ab263ac6d30e4d31ce14f8646988b31141564c7196ee2e843c58c2c982f1c7c33e4c558c76315260fc7bf09860ffc09e8061183e2bbc60b86e098df095c45f4c6d97b2144c2b483ef08761932635c6690d3d31a61f7851295c71efc26183ff027a01844b2883d020e28f43238ae2982f2b6c60b832a95b72dd456d4c67827a018441e4ad797622b5a56ac8c311ed2b5e1d5869515ae04bc56a4c6592520a44565c15715962b241284c5f88220cc4371874d072a05a444e891918bd3146056878d18a21f62631c55d023610ac630c63b0d85317e1f2857b005e2b8a62ec63b071a316e2ae842a98b330ac2f54c57960e1e7c01d4c55847a01c2563c367158e02a2629c85b0e6931462ae88390856051c31d8c4f047a09e40384c4f91a62e143004c4d8dc61d32625c8af08220cc4371874d072a125c14f83170c8e1b245714c4987fe04f40304c4786aa0562622cab5157e0f5c573c7ed158a2b9c2894a87827a018460b4a2f945e2a04543819e988703d44304c418d62033c29588fe987f1c1425c4acb83d604ac56583ee987b056461dc355065130e60ec8a5a985b01cc4788c2d0d192a9e5538352986f25940d68869019e28fc295858f11fe2bc43588432986b2f4420e4c3391f62032618c7d90f1930be25a819a939724044e5852c985b1c7c1654c2b866a1fea614c455024d302e5138c0a94772dd40ca4a31956e2af41eb86c117b215a24b9c693027604425f4cc23127a307c2878a43148e2fa24bbc97712e625ac5184b0193e60e7251ac7c913460a2a519c4110cc20692518ca3d04c628c45198a350b1e2c044634a3d95d628f432388c71476163a613c4c7142a09ba612c95b174a0bfc4c3c165130e089a611cc1f0a1e2b8409287bf09860ffc09e80610ac60a7c569882511f6290c5238aed17d130865f388c6983f1efc26183ff027a01842b1829f062e22bc364864715c530764fe84669837143c3648262983312bc5788aeb15c5305e41e8433095e2bc45758ae297e32fc449b4c15980a1fea609c85b0d9930461a1813b101d2b6e5c987aa95db251c56d8aec981f2d6c144870b07252b4e18b860b06f2143c45786c90c8e2b4a606c5670f55302e2fd81909813280c5048af4980f289c557841505b61cca4cecb27133a258c4dc897d0a62019c08081f30e062c7a602c335126d300e38f88b09803197c5ffc35507992ff642d834297f712d426b4bf98c5a089a5fbc5fb0e652fd638f81da97e717ac5f8c335001d2fbe1a4845500112bee5068a09118e251c4b78aed08ce2bec1d68ad3104a191c5f6860a95ff25944b3858f118e191c57f4bed915e143a5f5c107062e2bac36484af0c8e143c219858f031625bc5008be9918e2bd45f3c8e104292f965008a0715e92c1e2a68b0695971fb45598ab915962f6436089e513d62f8a565c64d087608dc2b482a506ce2b2a5f1c3d7055a2b145f0c2a506cd2f7e5ec86c097bb08dc152836707de0dfc28988b50fda247c5598bdb887615a41eb4bd9920e18ba562cac502e52b1e56380a495e31e4c5784aeb816e2baa577c7f915dd2f5e04e889a97ab171414e4bd38e2a10ba5e8c1030fb52f3e27c81d0979b0d8c0154bcb922a19025e4c30f0f212f1e256817c978b213c2bc4bc384821b1a5e0c3e101652efe45585da977b0ac43974bbb889a04725dcc8dd0c0d2ede171875a976b11e40a74bb3904215025d8c3a900f12ebe07387c0975b136c0d84bab869a004a5d4c9210c9d2e9e18f8796974b21642c24ba384a61b5a5d0c4b115a92e7e2be8ad4973b093456a4b9b95aa0f1c2cb4b9995aa02642cb4a7994f22b525cbc4f515a92e560e68ad497270d7c56a4b91804e2b525c7c91115a92e3631e8ad497171e3c56a4b8982f22b525c3c28315a92e1656a86f715ad2e0e56a841315ad2e0656a80e515ad2dfe56a84d915ad2df656a81af15ad2dee56a834b15ad2de656a801115ad2dde56a86b70b2d2dd656a83d10b2d2dce312807496e3168c56a4b6f84fe2b525b6c6250fed2dae312850c96d318941bb4b678c4a117c19d4b6586fa2b5a5b1c8e515ad2d863078ad696bf0ba456b4b5d95ae00b413949b993722b5a5adcad70c8609ca5acc8ad15ad2d5e2ee8ad696ab0acc56b4b538e622b5a5a8c44f15ad2d3e08f8ad6969b1fd456b4b4b8a162b5a5a4c1e315ad2d1e1b98ad6968b2b543288ad696872b541908ad696831e6456b4b3f95ae12cc56a4b3d95ae095456a4b3b95ae1b6456a4b3995aa0fcc56b4b3795ae02f456a4b3595ae22ec56a4b3395ae0b1c56a4b3195ae091c1394b2f95ae1b2c139499993322b5a596cad704be2b52595c3fd15ad2ca60648ad6964f231456b4b258be62b5a591c2d315ad2c863a28ad6963f18940df4b1d8bb212a427986ad044a)) (q (ReplayFast.packedGroup 6 0x62c1b885d9095213cc04b862105a20b844b68975184530de500818b186e33a251ec02f0d91252e4a4894b147a2b72572c94912962b92586cac114962c3451f8a37141e2c0c13e8a911416281c4b6897512f23224131858f118e2c2c67688610ac61d0c03088f7027a1ab41ff87d909861e343df80ad192d2c3664787ed05c20e8c5868669116a247c4df82ac95bf2f34164873b0e1d2bc65ea826c95db302410a8a0d1412182c470882515da231a5f5cbcd1125343614489b10726265c6864a45976616325fbca7f14f62fda686c6ff108200a25eecbc1150229ec0988b9f0eb12b4e5008a0715ea085450588c711c229545708ad308a60cac56d86e093df27bc4f689e917b92bae57582629847308c6868a3704c52be65d482229a03270c5978b3b1a01307e5ea8499139218aa543ca0311f624fc13e85090d1e2ea4500818b150e307c411832a9493041c18b83e5024a292457c8a01031629245228a41147210cc5f58af115bd2be657f8af8993b07542c74b05941e2c0c13e8b05023627a44f686c3193a2c2466986c117b226fc63b4c9d993a18ea67bca5514a6072c5ca84c699eb283c581827d140e280457a8a0b0a1233d434786f315c229ac0928cf70be9343e5ea8b3f1672240a686c93d0f7e130c1ff813d00c2158c51f8a43148e163c67688c69a17289c5558a6f0bf606441758c53035534264be81f2991b279c4f28c8c9a0f2a0c544873299c7235c6714d058d562dec44a4b1193822c42681c8e10a9134063d18b3903462c7c250829299ff228c34589a499fb020463fc52f08d9312e5d88542947b28f441249bd808214244de85d904fa12a4625886118fd334e58489bf19a533ee35687d8990f26641014ac7958e0ab2618c0ad0d5a30c257dc44516721752672cbaf19c92fde5558bf6937b01042ec84a909e6025c31082d110c2270c4de8afb0972230c47b86ad0fb21e34056850904fa2a5c6438b0a99f31efc26183ff027a01842b1896912e228dc51f826319da163a67bc04308fa054c5768a3d86f2231a609ca5b0e66304c21f4b118a9a108419280c703f6058c14c80250aea1fc439586c304fa18ec5888c9d885612e42ae85f107192c1e07584190f8a203449c8ac297bb2f746698bde960b283c5488b03160a09f4192811b0d8618ec215855d071a17c41fd84b905c22afc5834acf959e3272571c69d071d2b4e3df84c307fe04f40308ae1024a281c41e810715a620945768a370f7e130c1ff813d00c228045038af5042a282c46388e10a1e22bc571883d147a098a67ac1df103a2fa4570818b024a283c647827d19e714241074cf193862ebc5978901027e228c3e78659163e2cfc3d14c499892158a50bcbb911e2285c28e4af3862e22bc364864715e5272e5d78999139533be5d7899903ba2d5c1014ced95d6191c38c829f005e1b2428788e1042a2bd4500818a991327bc4f689e9157a2f7c6444be194f22ecc3d04acd93de2b345f082ac95fb280c5f4818a961b283c5818b0d04fa21841b882d10bb21884254809709e5323e6478ce895ff29245228a4114720c5c5698aff104a098c57686c915fa231a675c06516761de2674c1ad10d2033c51b852b04c623fc3588a3c97f326d437f8bf899cf11541a44a3d95d612bc083843315a6062c4128a01140e282c5768beb12fe28f2672c75f15b5336e5d98b5b19b5338e359841c99c31c842ce811499bf002412b812717a22aac12d808b11cd33765e88aab04b6222c4734cdb8f8e2d442934bf196ea1eac5f88af6987730ec1e64bf3955e2fcc57b4c17982e076a66cc81d0de5335e11b85ce99ab05dc3bf886e955f29ec53e81f497372e6c20a8aaf0fcd31760b4889c962b2ecc53c87a106ca12f258cc3350f5131961708c6503f6058c14c80250aea1fc458c86c3162a3172669cab115722b9e1eb8ae7055930ae61587a89983297c0b38cc0995f215c5d98a7911da32bc6584cd1976629e4247808b04b612f44738ccf98520022666c43315e2163a4b9c973170d31b6011859f11e132960bb8ca4957f2afc3f6851318da0fba633c3ff18ce0caa665c83719870d540574c6d957631b44f289e70d820ab45ec8c4586ce08dc1524c6d98da3112644cab715823222568c43b07a615a43c08ad0991b2af46618c8c99931ab407f4cc7854e001c4f84cc58f9a12e2518ca310875330e15286c117b208da655cab719563232660ca79176614443d04cbf94f629f43384c1580c63052616c59f18592c165488acb160932f65e089349977247c05d4cb9896a0682653cbd1194d305652e8b750b1613c460a8046996f2c4425c4ca78c06329a631cc6304f932d65e986b499671574388820898d331a43f64cb191da215c2494caf98221632562c0a907ae2b142e74cad80ba0d9447e4cab87ae2b141524c2d973a18e46164ca98d262e1a653c56d14693296154804e9947141419a80b899432c2425c4c9f88761b043c083d2993b127c11b82a506ce0ab2564cac90b013196632825c95972b2c2d94c15982a09ba641cc830fc1326e45a891f05592bee3e68b070d3e2a346434c4b951e2a5c1b687ed055a03d448f869f116a19a2543c1df0a7e104419886e30e9a0e5424b8a8718960a7c347850f0a1209f46048be715f5322e64588f0993309f464bc5090d1d32365608c8c992b0cd42824c938eda) (q (ReplayFast.packedGroup 6 0x41c3234be9805e163a64ecbe91939320e64183d699af335c0544c8580e2321464b4ac98fda1c9c564851298d731ac3f64e038fda01240424e018076108432a4dff80761f343cf49a58d3a14d44d24b1f8d3a108c58f4dfd8d3a1d3a6fdc52f01ee2c7a6fcc52f11d537de297861e9beb14bc11c4ca9827632a252dc13b087e296a6f9c13b0aed37c609d8610953711540d48a9a9bdf11540878a5a96cf115436d8b669bdb11540784deb88aa15626f4c45505d9379e22a867e9bcb11541f14de388aa0fa26f0c335068e2a6a5c3c33500ee2e1a6efc335017e2d9a6eec3350601376e19a82209bb30cd411d4dd7819607f24f8c8990f6a27c26eac899102e26926e9c8990bed374644c82d89b9f134438e8a5a9b9b13440c18b669b9713441214dc989a223a26e3c355093937161aa81b89b870d540bf4dc186aa03726dfc35507b136f62e984aa9a1314dc4038d089b7714dc3e78b1e9b731b8412282b69b6f1b841f284529b6b1b844578aee960f231c2fa837902a5340e46385f51a062c1a6d9c71f001a2a6a6d8c71f10fa2e1a6d7c71f0a06296a6d6c71f0bce2d9a6d5c71f0eb936a638f84089603199c5804da781be27c26d2c4cf13e12d0616f8b409b4711c44d24da1826a34226cfc4611a11367639f8d089b37146c6844d998a6234224bdc83112f5365e242897a9b2b1c1c58f4d9389d22c7a6c8c067163d363e3dd8a9a9b1b169c5c34d8b874e2e1a6c4c7e514b5253603d894c9b0f161c5b34d85837a21826c1c78d0159360620883309aff1efc2614d7d820e0c5a678c3e502492ba623e8ae892e72094574c3ad15d12f065e0897302892fce5dc8bf29a0334046784c15975e3052658cbcb196131b65dc8c6c985b2ee44e18aad185933865d48ce0930f2e944c34cad979632b26bdcbd111cd35e65e5805c9aef2f2c17c4bbb977610d26bacbbb0e3535ce5d488a49ae32eac32549b7936e232a6b7cba510cd35b65d285929ad72e943d24d69979a16f26b3cbab0ec535965e2882c9ac72e943b74d61975600ca6afcba90e4135765ea84989ab72f0423a4b99973206ea6accbd50dcd355e5e087589aab2f040a24d5397961dca6a8cba90789353e5d480949a9b2f2c2494d4b979623f25e1cbc3038535265dc83869a8f2ee40fa4d459772013a6a1cba90b7d35065dc851c929b253420b4d3f97aa240a69ecbd501a534ee5d5891c9a732eac18d4d379796244a69acba9022934ce5e581ce9a632f2c27b4d2f97960d82696cbd505f934ae5dc80929a532ee41e14d2797722242692cbb9043d2d165a287949a472eec1f64d2197a203ba68fcbd109c534765eb88009a372f2c31f4d19979600a268bcba5044d34565dc85569a272ee43544d1197a21c0263bc9c30f452f665d2883a99a72e942464b09974a157a57fcba502c933b65dd885499132eec125497997761b3a56ecb7700e533a65dc867098472f440234b5d974a06424a7cb5b129d291653c8a44937326b44e54d0993723422643cbaf190d32fe5dc8cbe955f2ee45574ca785ea329a56dcbaf15b52b665d98ad8989f2f046274d05975234125b9ca2b16e52c7e5978b1e96032d745804ceb97aa33aa57dcba915f528d65e88a34984b26d46124ce594ce3392660cb8f198132ae6468caa986f30dc1c84c5f98be308c06b82f70991308e611819907821322611c7af06b6035a62fcc5f18461ebc01080d69847066435384c898bf035c30e84c8947b29e45c78a4498f72f441754b9b828e20e43ec49f393e629fc53d8c07173631ec1f4494f9766016c115852692932f343874bdd96e22f72579caed0a1e283c579829f031525de5078a0312ee0a7c0c54bb197621cb24feca6f0bf6289c57b4cf99762112a606cb75175e084c6064c8f866a1b1260ec4770fb219d43564c3396ce0d5439e494197760422583c5ad050e10645838941127630ca583cc1d160d3176371874d072a317260ccc19035a21a4067852b11fe1ac4083831707ca323a60cc18b035a21a4067852b11fe1ac42198c1895870c941fd4be997d202842e48169072a1d343718331082214fc582818a98cb1884588c09715c313cc4a2c4a90bb2325e64b83a3128a01043478ae1191f04946474be98eea1a042fc826912620a040a58be9162227bc6324be9957e2c424a2c18b192e0e8c0d68869019e14ac47f86b10866306264bc0410d1e0dc464b4ae595ca1a3c2848a0d128a09f2572cae513fe2fa2572ca0b0315325e64b8ae5127e23ec5f44c9795fa09f2567c64d159e10ea504ca09192e2b0a504ca0919f209f2561cac313fa2fa2561ca0703152ba65748ac29297252c4a2c93f128a25241c84cf9927e251402c49bd937a253c67c4be7937a2f9c4a7893b12a126f64a38c37118d254647d8af495fb283c57e4c37986e254406b8833067525464a887af0f12035a4a8c00110960cea61bcc3712a200042b8833a92a31ebc18580d6986f035c0af833a96171fb4156891f116a19a432683ef0a26292c51f8a37161621843a188f70d5a1f643c680ad03be14fc20883310dc61d341ca8169186e25445078afd15da1a3c28789bd05c225b44ba818b04c6163c44e8a3c986f1d0c47b86ad0fb21e340568a4b148e290c61b81df0a7e2b8462f868f0a122b9413e4c37824a252c13e8509161a1a3c54d84d510b6161c5b38c370746) (ReplayFast.packedGroup 6 0x29ec77080d91d8e313c3f48de3144e178c5fb8bdb18ea3b8c5ef4ee797d23b9c60d4be39dee2f8a77fcaed17da283c77d4efd98be292c56a4efb98e6259474c4ef9958a335c77bc9e517bd3bd648c8e0b1b6e3bce4b28be89de334747174eef99fe2f347608e6514fe29ec513846f17ee2abc3998c750c1226a46268eed935e347a775caed1b6e306c5908ee992c622dc6cc4ee79dca38f472089a1167222dc6cc4ee59dbe21c44688963116e366468c8b3f167227ec71f8bdf13463adc5ed4ee38862303a770cedf10e2234468c85a9132e2f7c71e8e4117b6268c59d8b009dbf13ac1838edd97be2f6a76dca7f14f62aac3994cff94fa29ec6a484511a812cde53e8a7b0c121f5c6a44d0d92be261a6ebc97112be26c45ad8dd712e225bc4af89b116b6264c4ca81e11c7a07fc09c82d51ba62cbc72a89a50b863b626ebcbd90c4619dc47c8dd71ba6026c71f8d0d166e221467f4ed9910a3462640cc811c453b5e3eb8c8a9dab2b54618cc3103bd3b4e4af89869da329fc53d8aab0ea21cca767ca0d1812280c574cb07127a250c4a38ae89d9b002c7394ecb92be25c44b7868719a607840ff8b231d7d3b266378de514fa29ec5018aaf16db350415a8b6c9d8f2b84762cc5f15a92b0e2a68ec1151e2b0a761c9af07aa347a760cc5f18c93afe25f8d90964b1f1c5a88b251a69399654b8a8f1cc93af64dd8c3e9d772ab40368e1a9d732d544cc4d5f964a357a61bc8fb00b230dc6e64eb78bc613ac5804eb59d3236dc4598b98985734f46158c7a9d67296c0d54eb18be226ec5658c3f157e1532642cc8519f6292c56a4eaf95823a3c7534ead92b6249c4c34eab9c1a29cc53a8d590c0a2ec2728cb6f0df628a457c8b131ca13aa651b8a3f163b31cc5754c97963a325a649ca5d0ace2e4c4118e2719262be2753cc9b18d53a9667d8945022e3212571cae31ac53a8e39d81ef1d432e6c6424e9f96a234d274ecb4f1c7133fe72a808319fd3a6e6028d889d33384460d4e9793b6368a74aca3f146e39b620d83af1d21323655e8ab7191a39b46554e93947e28dc4b3896f1d232fa460d4e8f957a2adc5684e7f9c2239fa746ca3f1d1728dc65acccd1c1e25945754d599afe31247088a3f146e39fe5778e7f1b69288655e8a7514e62e5c2f28d450552288c3918a211a9e2ec45c28cb51ab13a2651f8a3712963174743ccf112322fa44b28e089d0b24f44a188fb1c3d3a0e73d8d03127a23ea740cd7f1892384451f8a3717da306c73fc96518e539ee5238af514862c6c73d893d160d39ee5238af5148626f458d8ae912862c1a73ecabd156e2b0473e8abd158227944f38bdf18d6311463a4e7d9cfa2f6c5ef89eb17c639ea73ecac10c9a31d46354e7b98ea31aa632ca4b18c939e63f58c769cef28fc5f44e759afe2fb46338d7d146e28fc60d89651c0939ce4b08b2b1b2139c604f8d6e9cdf0d5c5804ad1893e2b42736cbdb13d62f7a72fca0117ce397c49e89431c3d39ae548854d158726ec5614e6995322a44732cc6b1cc9399e4dd8c3e9ccb26ec6214e63974201b426e8d549cc32bb472f8db295632ac45f14a05945628b457c49ff99ae2b14558cab117bd397e5058e5e9a07340c4ff85f50c16054a4ffc9ff140a2bd272fcc2117c939765c68e269cb722a47264af392ea25b457949b7944e18a457b4c8b97722dd46454d0d97662f2c6864bf194ce2ebc5f84caf94da2f2c6574c7193862aa4638497380b2119c40688c706f225ca574c05908ce20342fa804315d1338e5e889db19c533465e88a6319a1329623d8bb91949266e4cd869d0b2a26da5a2c33512362d1272cc99b0196064c4db4e579336226443589b6973325f4268828f173139564cd85d3080226da63bcb31032e31da729c031168939464be80f31731393e4be841f17312c2e5608b0a99bb1d445318cdc99ab2dd45d7847b19a92e9e5168ba7055d39365168ba70231392e5168ba70bad2f4e5e9816e933326645d783969c9326645d786829c8f26645d78900981f26cc5d98c0e97932f2454280b49c8b25645d183dc9c872f1c54185449c832d6c5d9867a9c7f2d6c5d9805a9c7b2d6c5d983929c7726645d789009c7326645d7852c9c6f2d6c5d982009c6b2d6c5d985269c672f4c4214e3194aa2eb43424e2f976629e425e4e2d976629e44314e2b976629e40c44aa7979e2a9a714cba3144a1252713cb75175e1eaa51dcbaf147538965ba8baf10dd309e5d78b75184d388e5d78b7504dd38865d78b75098d302e5378ba518152dce5968335041a2dca70fc05908ce203430589729c3b2cb429e8b7299ef2ebc5348cf695bb270c09d881b15b9386e4e184550a762b7270cc9c3066a082c56e4e1793861c7c3468adc9c2b270c1d08adc9c27270c0a48adc989b0cac6268395092d31ce0c58c730b1d3336666818a98bb31740c54e1183160a7c18b4e0f831610cc2574e0d834a1efc3d34e0b84c61b842bd845295df098c37086c915dd3826131857b024932ee1568cbb0e4d311662282ac9c0f0ab418e82be95870db401d87050f3d2b2e1b682e115962b0a679c36d00762b2c32a4c3f987e0db2621cc4306d92c4617084771622230c02a4cc985c210845614ad595aa0b82632cc6505a20b82570cae1044a051a4a2c2091992251260cc27d0de633cc60c4c6184fa318408d4e058b1e)))) (q (q (ReplayFast.packedGroup 6 0x1a1c4b68a4b15aa042c4a28bbd03be14fc53b8a731362360453e8a7f14f6298c2c58f1f177605ac1188dc918fa153c6a38bad11be3a746264f1f92ba2e8c6b14dcb94fa29fc53d8a0314a2293c6e54c179e36259c78b8a0d181208cc5834f039e123c0a628c5f1071a3b047328c9b12ca259c4b68bc51e1228346048d8319f62b545208a83150a2ad455d8be915a233c458382331af22b0c0bd80b11dc535e64ae8bbd150206dc7718d9917ae2ca46bc8c1718a13c866558cb69dc723444d8895d1dc638fa73bce7718993c6e78b8a371e1224647048f1b137e3c8478f8f13146e3c2448c8e091e3626fc78f8cb703023c12789cac315fa3c4c78f8cb71df93c4e67d8d8303be33645398a771dd629ac7608e65177a29f453f856509fa31d44a2809f0b163c4a78fc9bf19553c8662f8a4b195632dc5768a0f146e3a647608e6519363a3c4688bb31e1224647048f1b1e2e2ef456a8cfb1b06077c29f8d811e0a2b0c41a817b190a3c8478b8f09123228dc7048f1b177a2f140918aaf07ee2fec51384fd14c23c7c4a24f219c162d4471f89a71356313453b8a71147e3c2c5138b751ae201146f7810c9e3f027c5ae4f059e12246451b8e091e363c5c5de857f08ae3c447854ca3980619f278acf151946313a784c9bf1e113c6e4df8aed141e3c6c51b8e9918362bf46558cb71e0a32ac65b8d831dfa33ea782c1df1496317c29f8cd915aa360465b8ec11cca326c7478f091d9e3c5c5de8bc5150229ec0b6823310823214561873710ae0d945f48ec900121fa45398eeb18ea29b47178b7b16fa2e346ab8c4d15c226b47824f1b937e3c2448c8f1b146e382278dcaed146e306c51f8ec11cca326c7678f091e362fa278ec8df18293c6e4ac8e8e96db071476e4dcb8ffa35d40b582311b9631f45b68d469cef2d3c71d495991a21a1c4d8895f1ac6264c4ac8e351d5a2afe59c8d909e0b1a1c4af8d6312b23ab47394f179e2e26fc7828f09157e259478c8e7719e13c667608e65137e326c76789b113221a1c7474abf946e3c5c4df8f0912323c147608e651936382476789b11d1e1a1c4af8d1693df27bc55f8ad49e13283c62f8c5d1b0214fc5258cab03be32dc67fcd8315aa33ea782cec11cca28dc78b89bf1936283c74786871e0a077c29f8d8118ba3c0c7678cab196e3bf467f8991136a29cc53b8eeb18ea2c244d3896912ce29f45068a7f14062e8c4ce89730fe63c244a24cff946e2bb460d8f0503be14fc78b89bf195632dc77e8a0f1b0231747818ecf15fa33647608e6519363a3c3438a7d14fe2c245d18a7314ee28fc7758be91a1a112452f89b5128a31d4784c58b05f63c4e5dd80871be337c441f4f03923233c470489651ced3c166c18cfb1dfa26fc6558cb692b325645068a0312de07844b949a18b162eea6a4ca7d14f632046a44b0996122684669499192ba345a78bcf17152e31a4646864c992b02e47638c95189d2cde2c18f0e9dc315fc22b8ef49dcf2bb45078e111dfe07a46db4f17946e32dc4df8f17196e3b0473289bf193628dc5e28afd15da283c7738a83178e28fc62f8eff15aa33ec6c181df0a7e360462e8a73156e2af474788711dc23364535824f1dea03e444480891d8e32147728c1b17d22cdc5358ec11cca26fc64d8e8f157a2adc5388a7714e62f1c5408a7b16aa01145138f0113222f5c7178b7916f62df46e78f04932321c41028d190b5226445ef8d7317b62cfc7814b37989a2e343048b3714fa29ec0048c6f08de351a59bce2f17ae34642d48bdf19ae2cdc3eb8c809e2f2b0c197857f0302115c7888f0a96cb0fc45b28b009e173bfc62f8ec11cca326c57e8aed141e292c53b8a71156e2af47478ad511a233ec6c181df0a7e33646c08c5d1dea2d447858eeb1e2e2d445e28a8114f61c247638c4f0fd2378c78a8f131e113c5e6428f1715aa33ec6c181df0a7e360467f89ab1e2a31341248a2715562dd46e74cff96a22f1471f894f17ae2f7c5ed801d19ae0d7467f80c318a62aac63d4f179e1226cc63a4f159d8239944d98c751e27289c76d4eeb957a2adc7754f099d8239947848c9a9e23115c77f8c5f030215fc1978ec11cca326c5e28afd15da283c541822d15aa33ec6c181df0a7e33646c08c5d1dea2d4453b8a71156e2af474788d11e1a321438484dd1d8d3c3e59089631b313c367858d811d82399464d8f0d16ea18245578f0707ed3c3662689ab1c7e253c5ef8c4517b6071400e8c7519ae0d7467f80c318a62aac63d4f0b9d82399464d89a714de3c2671f894f17be31145ed81c518e93c1e0228a271b9d3c162208d569e07277c5804f01950229ec00486571bde2fd45c08b831aad3b965908ee89dc3234476f8ee117d2306c7728e3d1c822684771cb391b313b9e77381df1b0633ec65b8c5f14962b52777cabb156a3bae5f18c449dcf26fc7738c45156e2af45f14ee7941e14fc6c08c5d1d8239944df8c9b196e28dc5e28aed150229ec5258c5f1dce29ac094824f1dea03e40448ec7189e110465c8a73156e2af47478eeb17ae38bc5c88ef89dd7283c6c08c5d12322f145768a8114f61eb47758e1117d2259470580f911123b1c6428c4f0fd2378c6378eee9dcf292c507853f1b0231747608e65137e326c51b8afd15da336451f8ab7157a3a3c4688edf1dce3b0473289bf1936234465b8bc51502) (ReplayFast.packedGroup 6 0x3ba456181811d3e2bf2773c955164a25f477e8ee7181e2bf47608e65137e326c7708cab15863b7c747887111a225b476a8f1b1dd222dc59c8d1b1c7e2ef41e784fd135632146268a270c123004640ca4b1d89303e7848aed0252093c77a4b25996e26fc65549559dfa3c6c7848ec11cca2bb44aa8a37183626fc64d8cab1d1e21c45928ac3181e2bf40948be919022adc55e8eeb18ea35c42b289969ae3128c1ab8edc932f34dc68d85a90bc63b72640cf1b15da283c51b8e991d8239944df8c9b1d1e08147848c1b1dfa25546078afd02522fa448c824f1c163c0c62f8ed5189a32044bf8c84956b022c0ad82ef1df13b566c0853f14963b52781c97112de3c0c57d8b23156932062018a6b171a32024bfc97112de08147908ee503fd303e5768a37137e32ac5928ac318363c6c6078aed146e306c784897f147e2fa2607ca3f1d8239944df8c9b1d1e21c44688f0917d23bac76f8c75181e265c2b28d3699031824640497f97662bb451b89bf19562c945618ec11cca326c747887111a23bf478d8f09123225fc6b88955137e32ac5928ac31d82399464d8e8f10e23bf478d8123149e289c5258edf18022c3c7624d719c1635c45a8810d1bc6289c2fd8edb178e3b7c78c4b0f850a13f469b4a4f8bf63bf2592c9bf12aa3bf47608e6503022bf45928a4f13663bac63a4a4f946e255477e84571e362bb47608e65137e326c74782051dc2060457e8f0918362fa44688cdb131e2bea771c97112de3c840ff8b231d3d2c965768a0f146e3a647608e65137e326c7478efd1dc225540c08afd1e12306c22b8be9155629bc5138c5f065e081478d8a7f14f6292c53b8a7115aa33ec6c181df0a7e36045ed89ab189a2dd460984dd164a3b1a5edcec11cca26fc64d8e8f11a2081466d898f15f53b167628944934329f453f809f13413c6669789971c8130065378a7d14fe027c2c58b5d18022eea4aaccb7137e32aa69dcb151a753b7e55b8abd1dbd3bf651f8efc9e232ca436a8d989dfb3bf44be89651e223c247608e6515da2fa46788ecf137e326c6558e8f12aa3bf44b28a0f15da2fb46398ec11cca26fc64d8e8f040a3c245f48cf11d9e25f47888f1b1e322f6c4b68233190a26fc6558841158605b47608e6519363a3c2ad8d791e3e3bac63a4bdb9dea2c8474f495595fa25544208ac310ae3bd40db8f0e92ab2bb47608e65137e326c74782050d0e3c244b1897d12d2259c78d8991134e25547608e65137e326c747887119563c6c42b8b8f15863ba445b8b291a3627dc5eb8a4b1d8e29cc55b8abd1c5e2f7c32b8bdb17ea242c77149559dea2c84787870315f62c246c8895503fd3b8e5ee8cd69af325b42f8838d1b0633ec56a8a83150a35e277eca3f1df9294622d8cbc9dfb3c445268ecf12be3c6c7848ec11cca2bb477e884114a229347678f091d82399457689bf19363a3c51b8c1b12b22fa2528cafd146e306c5f489bf12de25c464d8cab1d1e2b0c10288571dea2bec0c381ff164630564938d909dfb3c445268ecf12be3c6c7848ec11cca2bb477e8c151496317c56a89bf19363a3c3438871146e306c5f48a731dd629445c78ee31de929467678a5f1d82399453e8a7f17f22c2463a8ba3132a112469b894517ae0bec2c58e2f18762eea60acf1b1e123b047328aed182a26fc5618c9b10ae1b4477a8c1b17d23a3c771c687040a3b8a60aca9718d232343264efd9e222bf45268ecf12be293476789b11d8239944df8c9b1d1e1a1c68b4afd95fa33640ef8d831dfa33ea526cf09123228dc7044f0396aa34d2764cb211dd130c60a08c809e2332dc4df8caa990313c465fcc81197d3c5e5ab8e3a9dcb2c8c520c9611d7d3c860c38afa9dc72c244c68afa956b061c0ff4f1b95fa3c6c4b68ab51dc63c8452089bf1dca3c847718f1b12fa3c5c5de857f0302115c7888f0a9dcb3b047328c9b1dc62ad478d897d1e122bf45768e8f1dca3c846c18efd19f53b960ef8cd91956093c5618ee51de92906520812918613c8665b89bf19553b8e4df8f1b1e2e3b8c51f896512ce3c245068c0917d233c45838cab10822b0a771cee31d82399464d8ab51e3625f44b2896712da3c5c5de8bc51e122bf45768a0d150229ec6048f2117d233c47478b0712ba3b246c18efd19f53b260ef8a4b19b22b5442b8ef5164236645e38233190a3b243f48c4f0daa2b82790ca410e6e30c656a8c3119b13b8e6558cb6956b26fc55a81df0a7e360478d896d1dc6292c56a8f171e4232ac5618835190a02c40bd8f031d82399464d897d177a3c24576856509fa25145268e8f11a23ba47878a3f1dd62ce477a8c751c7e048c4d58c4d15562e4c60a4a4d978a29f453f8eff1dce29345288a4f121235d4588823118f22c3a55acf1b12da3b8c78b8f2119562b0c0bd85f1071a3c0c7608e6519362ef45e28d8319f62b545418ab515763bbc56888d11dd22a0453d8b39165238fc78a8b9a9e433b8c7818bb31e3625f478b8bbd0afe115c7888f0a9dc732ac65b4ee19e123b845764f039d82399464d8f1b12fa259c78b8a0d181232ac7818b071dc63c6c4b68f211d82399464d8cab1e2e31445258ad512fa3c0c60b8c8512ce30245068b0717662ef45e2816d021625146e58eff1dd631d478f8ec9021a3582771cac302f602c47718e8e9e272f1c26e8d9916522b8278fce8f0286)) (q (ReplayFast.packedGroup 6 0x1a1c767896712d22ac4584899d0fe607fa762caab177a3bcc767810b1496265c7718a6d12aa3b145398e2d001230a42c58d7a97331cec6574d0d935a3432789c99705f63c4a514c6871d82399464d8a291de63b3c7758c75136a257c68b4f139d8a11245844a299d1e265c5148c5f1daa3bfc55587511dc629b47798ecf12aa3c24576868712be3c4c4cb8ef31d9e1d44514868712be317c76a8eff15563b8c53689551d9631445cc8009148a2e3462689ad1da53c4e5f48c1b15623c4c4d68c4d171a29146688009065232e46148dc308d635ec6a68d770b162b625cccaab0ea23b8c5368c2918f6345c27889ad18993b2e4b28687132e3b8c5368ef31d9e2554784891915da3b2c7058b09147a11240048c291af6162c5258ec494533b8c536895514521bec5cc82491da13bce7848cf11de62932531ca83150a35da771c9bf1dc6298c4cb8afd13f221c4468868714c63b047328c9b146e265c57e8f0915da375c4b689651dd222dc76a8b3f16722c847758edf147e31d471f8e411dfe2fa477a89a3134e26ac6788eb7189a293c5188b930ebe27ec6188d19079e3142771cec11cca3a3c64d4a4f949e3b8a6ebca371e1224647608e6515da306c7048eeb18ea28fc531899712aa3c245f48dd7177a210427e8ecf144e26846404dd7932e2bf47608e651936298c76f887112aa375c7678a270bf626845258c9497ef289c4d04c95944e265c5408a7b1d8a0a1468c8d37178e116c5e28c9517ed298e7608e6519363a3c5318ec11cca326c4cb8afd11a23c7c4ed89b3036e1f2c71e8d9918a62f6a71eca3715da306c51f899715fa26cc4688f0917d2314c71f8e3d167610c45808a3097b72ce471f4f1f94c62ef451b899715fa25547848ec11cca2bb40db8f1f19563bac5618c7517b625947878a3f1dea2fa467889591e223b047328c9b132e17c41c682331af231424accecf144e303c4d08c5103ae32025edcec11cca265c7758c75155623441028bbd193628dc57e8f0912322bb460d8e0917b628fc7848919146e38245768c1b132e2bf44ac8be897b73b3c51f8a6f18be2fa476a8bdb17ae1d9c4458dcb135631345258c129e3f28dc51f8efe9af33a8c6bc8f1e94c73b047328c9b1d1e298c7608e6519361eb44cb8afd1366276c6298d21138e347a629c1c50f0a28c2531cec11cca326c7478a3f11a208143438ec11cca326c51b899715fa25547848aed18be3bfc76a8cab1dd62b0c63a875114c6314c4cb8a3718be3b5477f8ec11cca326c5318aab0ea22bb478488d1040a1a1c57e8955123229ec4b28e091ac23b3c5138bdb17ae1d9c4458dcb135631346098a83150a341c1248c0317f619f457b8d4b0ebe18245e28e0b12fe3142629cbe919e2306c4b18f131dc6289c4d08ed104921b345fd8c53156e2bdc66e8ca317ae1d9c59b896316722d4c6cc858315892cde71f89ab189a1d7c3048ef518a22c8459b8e9f076e2b12651ca271da2300c33e85e11b861d446518d4d15b3109c5e44ee39d9e26c45584c1396ea289c4b28a37132e2bf44aa8f0912322bb453f8a7b14ee29c46098a5b09ba06ac7638af70ebe18247058ee318a1372e71e8e3f0862372a5edc95517b62a0c5428ca297b7265c51b8c5f1daa3bfc53188d115fa25547838c4d13562d3c71f8a371dfe2bb4784899718be2b5467d8d8303be14fc55e8ab714e229dc48c89650ea223441028ec11cca326c57e8bdb18922af44aa8751144e26844cb8ed511a2050c53e8a8115b238d44a781d314622f7c519801d19ae0b2473b808d062614a46a98bc9007e3c125edce0b16a22f6c5e28f0b1e1a13746288ee31d8d3c1e55b8a7514e229dc5138aab0ea229fc53d8a8f16ea304c7838def1b12296c26e82bb035631ec57b81cb0ebe1ba47298e1d170d3c161508bc295b331245a18b47169e2b645194d61932e2bf44d88d0c9a932e4c6a44dcb96a62f7c66b4f1395062b547894efd9dfa314265fc46f197d27e62b2870b1366276c7608e65193623443d68e3f1c7a348459d89f91d6e28c260bc60917e5314662f8c849dc71c247714d4991be352278ac9ab169e253a5f1cc4502b6022c5f14abb84522f8278ccc450b6e15445f1499195da33c44c88c1a961f38247674c3b977630ec5224c5994fa29ec5318aab18b1293e4208ece9803178c4ef890b1801265e65b89bf195530065af8b0093233b3c4da816d1321328e513875117ee328c6bb4f1192c63c42558c9911d9d2b66626875f046a2fc273bcaab14de30a463d8bcd039639da697cb6313b60fc43198b009dcf21946934c0f8dca29bc78dc73b1dfb0b945f949a194de268404f816b17f635ba592cb25188931661ae8c7b18b235025ccccb917322dec5224b258772120c5f14eb592be08cc68b4e4f94521bec7688de31c9d38465c68a449a9313c439d8d489d332bb45078e991c2236dc5b78a290df63ad41248eda92ab25545928ec11cca26fc64d8cab1dfa3c6c57e818115863a3c4be8c0f16423ba2770c4a306ae28c278dcec11cca25544df8c9b1d1e081478d8ee116423a7a770c955137e32ac4be8efd1dc22b0c4aa8ec11cca26fc64d8edf1d1e21c44688ee71e363ba445b8b3f167234bc56c8e411c7e31d44fd89a3188a3adc5584b25996e26fc6554ee79e3625547738b211d8239944df8c9b1d1e08145928cab1dfa) (q (ReplayFast.packedGroup 6 0x2fdc6284b6f97d231cc6db89bf19363a3c0a18b6f18be306c76a896712d2260c1d78afd14f223b45368a3d00120ca465c8c291b8611ac63d8d7b179a29dc55b8abd1aee35247608e65137e326c747868712be08cc57f8ebf03fe1fcc5fc4d4998a235241ae8c4d1e2e3be25b7ced317562dba6bbc751155630a46bd89ad189a162c5ba8d7706f637ba727ccb7137e32aa5b7cb6f1c9d30c67608e65137e326c747814319563b4c5d58a7d14f625d437f841b146e3b545618afd1dfe3524476873b189a28f40048c6f1a822adc55e8bcd06ba3c5c77c4bf792be08cc4c34ee396ae2b1a4f9c72512ab277463b4ed3937e3b4a5f7c2c31b31330653585c719822fbc6b74ed3947e3b4a4cbc75f1c453b4e7698ec11cca265c4aa89f3177a32ac7758ee31586159427e8c7517ee3202771cec11cca326c51b8eff1d1e050c4cb8eeb18be3b544f98bbd1dc63b4c53589551e122bb46188c750d661f746288c8117f63bd45e5899713e63bac7608e65186231d43ee8c810d6631445de8ee31da629ac4aa86091a6e00246738cec9a6f3b8c7698a6b171a25545398be0979731345aa89af13952fee172873b155e0fdc5fd8ced813e35b2618cec11cca326c51b8c311d1d27ce4f98ec11cca3a3c64d49f39dc63b4c5358ec11cca326c4cb89551e122bb40a187ad13e628dc62f8eff1daa3bac6768bcb18ea276c7708a271a6e3b4c4cb8ec11cca326c4f98aed1e1228dc62f8eff1dd62f2c63a8a271daa3b844ed8ced0f5a21c47718a6b12aa22dc7748e6f1e1e346c5968c811dea2f1404f8b8f1632350c58b8d6e9a6f306c5f48d370012339c57b8b191dea25fc77e8c509a6f3b4c4cb8ec11cca326c4f98aed1e1228dc62f8eff1dd62f2c63a8a271dc233b476a887102863b8c53589551a6e3b4c7718a6b12aa2e3c5398be09a6f3bd44bf8c511dfa2fcc5e28d1b1a6e178c2d48a309dfb182462689af16aa272a5e5cced146e27cc5e588711dc63b4c5358ec11cca326c53c89551406289c5558efd0012195c66f8ce71bc630a46f28bf51b5627f476d8bc714ee2adc6f78e4316ea3c045e289f71a3628c45eb8c0118f63be430c8bdd16d13bf67698a2719da28dc4f988711dc629ac7608e651936265c4aa8f0915da3bf47698a2719da27cc4388ee314d625544d08d5d1da62f5c5258c949abb29cc7164efd97d2306c45b8f0f1dea28f45eb8ab51a362f142da8efc99db265c51b8eeb15da3c244f987ad10e21bac7698ec11cca326c2fd862908de31d46408c511dc239bc60d8be9050a34dc68c85e310be28c40288a350c6e33b2737cee113b621c445b8ee91a322cfc37c8e6f14612b665aa89af07aa38ea55dcb89157525fe444897e93e7265c51b8eff19562b0c7758c5f1daa1eb40a18ee31da629ac7608e65193625547848aed14fe29ec51382db186231d44ed89f30012195c1948cb919ce378c6f48ded1b8611ac6b78af7180e027c56c8bd70c260ee458c8ef91dea357462886091dd92b6616d8a27132e317c76a8eff1dc629ac53c89551e122bb45498a7314ee2af455386a3175a2b64172875f18a231341ea89af1c912b6677a8d77008a36bc5ba8c4d135e2b624f9c9971dfe3bac7608e6518ea3b4c62f8ed50f5a3b8c5358c9b12aa27cc5eb86130772120c77c8a7317c22e3477649f3932e3b547718ed314d63b047328c9b12aa38b4522848f16fa2e345c889f3189a3be44d780a71a3e15b43198a309abb2d6419c8205114e0edc6ae8b3f1a692b665aa8e389aef353456c8d769ddb3bb46264ca3935e029c71d4b1985ca1d7c6288ec3189930c676982db144e265c62f8ed51dfe08147718a6b1d82399464d8a7912aa3c245768a7f14f6280c4768aab134230c4004892d065232e466f8ce71bc630a46f28deb16262c646e1846b194627f46b78c071a0e35ec63d84dd0f063b1c7838def1e2231345bc8b811706306c5f48f0305b6289c5498a8f181e2b7c4a48d511aa62bc43188bc89e073bd45b48f030c32316414a8ef89863255477188ed14d629cc7164eed814e3bb24c8cb570d7e38ea769ced313223bcc4208ece9de728fc7794a29811234d24c8ca3f13213b4659384bf1a1b2c7c6cf4bf98b1632024c8cec11cca326c74789971de63b3c4af8ed31d82399464d8ee31e122bb43438a3718be3bfc76a8eeb14be26447798ecf12be1a1c7608e6517f23b8c4cb8c5f1daa3bfc7798ecf0d0e34346268b8d12ca297c5768f0910e224647688bd7156a300451885a9145234dc62880891862237c7054ed195563b8c4cb8c5f1daa3bfc7798ecf0d0e34346268b8d14be2554522800918523b4455586871de63b3c7658a4b1e253b467688c5097f32fe463a499197d2306c4c88ab1116e31d466889ad1e1e31346db899d18a2237c618499d916e3b8c52f88710d0e3b3c4cb895514fa29fc4ce8b09174632042c582fb177605ac65c8a4517ae2ad4526c5b51a353b460a084f118f53b162da8d3699a33b8c5c68c4d135a345a514c5b5108e34da769ca3f1da62a5c7798ecf14522b0c6688a9714522b0c6348ed31dc62f8c7624cd182da2b22514ca291de63b3c7698ec11cca05b47758c7494533b4c77188ed1d892c9659288ed18e93b4e51f8ed31d82399464d8e8f1de63b3c4af8ee31d8239943438a29164a23b463a89b51a2d3b4e6558ac2933b) (ReplayFast.packedGroup 6 0x29742b38e4f19221db460287df10462e4c4b08edb1b762b845968e851a9e2be40f78d3899ab23e44bf8cd313622eac4fb4a9b94962b546328c8514122b947848951127e32646bf8e8d1582310451b8a7714e631245d4896115ea2a6c5048ae51e12254449f8c991afe3a345608a7514ee29cc4b08af5171e297c66a8a5f171e054453b8a731082042c61d894510ae1cec58a822f001224b46f48b130436287c6824cd59c86319c4c185671d0a335419b8ae10012311c76d8be1043623e47804a9b98322f4c4d88a9b18ce2e4c2b38a5d19aa393c11f83371d56311c5a381d3043638d45d18ae305a927de5f08c18953726c45ad8961165e24ec5a78a9b1c86358c2728993178e38d2780cbab1746334a721c961135a261c54dc9610cee23e46e88a9b0cee37444d68b3517ed2a6e6dd8b3913712cd659a89ca99ab324466a8c2700462a6a5e3c13905aa39544d24edb92c2002c5958dba98db106c71a4d9595ca282449d893f12c232646bf8d5918922c8c4ba8e891e12340c57a8de31d1a31046338ea909c2303460c8b5b13622fdc6ca8dfb1ba6015c66d89931ac52fde4b08b2f12760a3475686771cae3752606ca3714e629742b38b2312c22e346068cf91c1a30146bb8bf70ade321425f8b1e931b13846708d73178a26346368bbd19a536ae6aa8d5b0aaa28ba6f1cd7f18923aa44d68b55164625842708de316aa19dc6e889b89bc7358c69b898d163e15bc6b949759afe31244ba8ea899bf0a346dd4efd8d0e258c6cc879d1a2d25fe4af8233130d3c3e5c58f0e962f358c4c98e34997b2f142f28cbd16c63be258cc01d1db93c3e3028af89cdf2b046468bca99db2c8c4b085af1b221c0c6cc4d37935a3ab25e5c64d18d13c5e5c68c2696832e4c42b8b411489333e6678d7a97f31bfc34d8e909bc329cc656c73b162a30446564ccf999e38ba58ec21705122c725e9c41b075e2c724a0c58b1281308e55583f918452ec65258c5f15a936fe6df8cc317612d0654a8a551522002465c8c911bd611ac71089e314c53986076807f1d2132965f4888318352dae52a8c91174e2daa610cc610a7d3c267848947184131b623d8c6d194a3982509cd7f15ca28247468e8118ce3c246818a1315e92a7e5e28889076e39ac77c82db03022c543098cb908d63532744c1df0a7e36047408e89193133e63ef892d1a75284e5ba846f144e29845388ac114ee280438b856716ba24bc0078daf180a2ab451d81771b653b5e5c68a5518ca2eac0c08afb1cd6022477c8bc5111203e46428ae104f211bc3048ed6981b2e342b38b7514be29d451f8a3714e22b0453b8a73181a2e342b38a5f14ea29cc0868a130fbd30366068b8d0ace297c53a8a730012284c4964c0d9a76289c38b8c0d0cca0cdc6d78c4719862ab42a78cf9153e36ca69dcd3b17c1284e6488c8f1cba284c5a04dc797120c0c38b8a2714be2af453a8ac114ee29cc237854716ba197c00781ab188e330c6e38bfd0a9e2d0467c8e2f0fde2a7c5e98de1102630b25b5ca55140232446f28b6b1cb92e9e5c68ba69a93243c6138c2f1c252e9e5d38e5c97ef389c5d3c2b51c412fc65c6860917e12aee52c8a55140208a45c48abb125a37646478bb199f22ec40558ba6986335543d98d5a9aef2d2c25d8d729a83050c71d4c6f849e31bc6b54e0b97160c0c38b8697144e298455e8a7514ee29cc7058db6955f289c16d857f15ed271e513824f129a31be6738b8f00122f824a6c46f15ed382e6f9823f19ce37a46f68b5d1816153c3148aa1154d2b76556859f15b936e66dc8db5129632646bf8c490e32382c4b2897d18e63bd472f4e0b9ab2397c51b8e0a9c1f297c7348a5514ae345c707877b188e39ac1948b149be718141818db71be6253261dcdff137e3aba4c1cc670ace2a1a6dbc60516813a165b889bd1d0a297c5c78a7916ea159c72786651b622e844e28e609c1328dc7044b6f838a28c2760ca5d1046159c56d4e4f90462b6a767c32d1b212c3e5b881ef1a85383e6b18d171746213417f854f128a162c63a4b4186062ec24f1c8ed0c262faa4f0c9e113c62d026becaeb1afa383c60d8e5e99e336bc32b4f099d0a3082681ce851a053a6674c8a371da63c245768cf11da63c2448c896509c22c3a678cbe919e2306c2d78ece9dcf1c247734e999da63c245768ef31d9e3a647278ef31d9e257c7698f091d8239945768bed141e2dbc6db8e4f1de63b3c5b7895f1d8239944df8eeb193631d474789b502da1a1c4c34db797d231cc6db89bf1dd631d44ed816d146e317c60d8ed512ce25a44c183af15fa2e3c61d8c5110223b0473289bf19363a3c3d68687136a2bfc52f8c6f17ae34844e38d1e98df2e8c39d8b8f1d8239944df8c9b1d1e1eb40a18ed3175629f453d8a45001237a46378aaf1a82237c5e68c4d186a29cc53b8e49179e2eb42a74e999d323b4c54b86ff158631a4646864c9d332fa44df8cab15861a6c51b8c1a9ce7002c7394c3b9d8239944df8c9b1d1e1eb4343816d136a276c4af8ed3175629f453f88d715fe3afc61a8d1f174607fc5e78bd70fe6320452f877718752dbe7698bab1e123b047328aed17da283c555875116de1d447698bab1e123b047328aed12ea259420d8ed51d322bf453c88ed14da26fc51b8c9b1dea3a3c51e868700120ca465c8dc308d629dc55e8d771862))))) (q (q (q (ReplayFast.packedGroup 6 0x289c66d8e0b14c21c5c6378c671c1a30646b589ab16b62d245608961165e23445d5857f1e2a38d40e989e09ad735ac32f892f188e086c4828ed91b653a965388a77105205546d74993927e2ec467d8d83193235fc6248a4714863a247848af514ee29cc4b088d102861a1c4d68e731a1a345c6b18ae11d522ef4119810b124e2e8c4c98c85192e3a946c8815104f2351c59c83f71c6a38e46e48c19175a297c10d49e19d522c9c6cc8ee913c2160c5188dfe98c3291c5218bb119f6360c7448f0915ea24fc64c85f1071a316c62f8a7714e6318429f8d8118ba24644b0893b199a050c6dc8b231dca32146f18ba5144e151c2378a610e2e284c5ae865f001e36446238c7d176a086c5d68a231bfa3ae26f1c93f176233ec6c18c991afe3a342f8838d18b6318429f8d8118ba24646dc8b231892291c5218e891e122bd46208c5f12c224ec3438d0319da36447548de31d5a138463389b1181a30626fecbcd19d136164418ea896333be45a98e3f129e2c62608c2331a2d33364b58ccd137e30446c28697144e37f45398a7714e23a3c5514ccd948e290c5d88ccd15e925ae5238a43176233344a8496d9e122542666ccfb1e12360c7444dfd9b0a37f44b28ccd188225b46328b2712d6258449f8c111756093c2bf8a7314ee29c45d88c3b19f622dc6c18d091b36326460c84691c9e35fc7058cdb1c1a319c5a38e03935638fa6c2cbb11bfa25b46328d8512ca33342f8838d18b624fc630853f1b02317448c8c1119f6360c64c8db914e629dc5608a711d1e3abc6bf8e031c0e289c530871719b6319c6d2807f116e36826d2cc3b05b636946b78c190cbe24bc4d58c471352086c6d7890516ee2c2a703cac112da31946c28e031c0e24fc67d8d83193235fc7578e8f156e29c453b8a73164e25845d58cdb18ce368445b85830e0630ec6418dfb03021d1c78a8c189b432d544b68c65164e258449d8da11b3e36747688df51bf6266c6428d3500160d1459a854708de2f145708c43135e31c465d497596ba28746744dfd9bfa360c5d88cfa9283276c3598ec295132a2454289409a03274468949a992c226a45568aab188632ec1a284471a0137f66088a0915ca3a247848af5144e37f434b897514e629dc5388e8f137e2a8e53087171ad6197c4978c47010e086c5518b0b1db32ddc76c4975927e32644ba8c651afe31245d5824f057a15fc60c8d7d15d630ec6208c73130229cc53b8a711c16336c4df8e0d18ce2d1c0e989ab1c6a3a9c6e98cc7027137f649f8c9912ea35fc6248a0915ca3a247848af50be20e3462d8c610a7e360462e8919182236e45918a7314ee29c47548e8d137e31045308cdb18ce2d546fe8bab127e32644df89811646292c56a8961165e24ec5aa8ef116aa2eac38b8a6118ca2b0455b89bf1d5e36147018e8d18823a3c5388a7714e62c8c5138961174a060461d8dc70ade1af46e88b1f135e12fc1a28cbb190a310c2a38edb0f1609846854ef198322d6c77889ab1b4e37444ef8d73178e263a6fecdfd18ca2b044df8eaf1b0a380c7478a7114ee2c8c51389610ade374458f89af097e0d1465d8c8518862aac2a3894d16ee3aca6fecdfd0e2e3a3c6328da5187603b46e34dfd98321f1c4d58d731bfa263a6d2ca6114e229dc5398a2705b635bc32f892f0356311c5fe808704362c545518b7916163b665568dae99b71c5c5308a2716ea084c2b3821b0902311c6d7865f10522d724c7c98f19b5371e69a8d77111238346e38c849d4f2d6c4b08b2f12763a9a6e9cb5b12c22cbc49d894f0b520c1c6e98bc70b86139476c4ea793be13ac7534da792c22cbc49d8cc71b4e36946c98e59051a2692753cbc71c7d37fe7538dfe9de326ac5a88dfd1e2934864ed85651a4136ee38b8b5c9ba321246e88a9a9db7258476d8dbb15c22ed41a28c4316ee2ab45d08def1b12386400482c50f1618e47784dfd85aa37f44e54c11982236546c18bb119f536566ca8965199a24fc4b6897d14122b945258c9915aa29cc53b8ac114ea3a247418d7f1e12312457a8c9d127e32646bf8965199a31246398a0915ca3a247848af514ea29dc5398c41164e25b4632896312fa26b46868bab0b5e2f4c34d8db5183230ec5c78a5f17c200244968de91626323c6db8e0d1692287c6de8c85097e36ec66a4c9d98ce159c52e8c9d17262a1c19b8c05188e24b410d8ba3045e25140858e8517562f4c4fb4e8594122b947848af5127e32644b18d0d19a626c447c8c191db63a145704c9d94ba159c53b8a73127e259464e896d18ca258c4be8db90b5e34344d88c19171a391467c8c85180a3b4471388b7142230ec10d8c3d162930466088d83176233ea608ca0915ca25447448f0894c723b43a88a63182228f266ac13f139536f60a8873b1a09287e50f8a19043539165c68ba7180a33e2686cb2712c6343468b88f91b761c0c6844df3971637ca686cb2712c606dc4938d0c9b2b36546c18bb119f52cd66e88961165e0a3459a8dd49273258449c8d631a2e042c4938e451b7a364a727c30709d6331a721c4e116b626c44c38d6309ca264c5e38cda95372d544e54d9594122b945258e891e12254457a893b127e25846ca8d03193235fc4ba8c4915aa29cc53b8ac1146e29d47468ea9153608cc25f8e4318ce2e4c2b38a5d1c9e0cdc6028c47125a086c5d18a1919aa) (ReplayFast.packedGroup 6 0x3bd45308a2716aa21c43758143040a39a45298a5514ae272c4d78c75155630e46f78a5b188e0024061821b0d46027c5e78945164229847028c411cbe3bd455d8ba308de2eac0c0874b1cd613f41428d2312f22edc42f8d33178a02246a2835d1df12aee55d8e2d1c1a23b455a84bb1cd602247308afa96432fa460d8b2119162eac0c08ee91cd5322e71688ed1cd639847744d7d983226ac4e54965990a3b9456c8da918ea2aac61c8c4704361a8c5d1809f179e25140eb88190a0e281a702ce5f1c0a2fb2524ce93127e397c5818c671cea292467f8c989c0b38144b28d7c9c4b38943328a711d4a322c30688e31b5d2f664da8d7117b2265468c4e09947e3a4c624871912323a1c4be8e089cab317c51f8e54953726b454d4a0781aa1bac68986df191139567498c490e32395449f8c651cd2281c5008af51cbe2c145818a0b0be20e3451b89871d0e1a1c0a187ad15d2257c6d489bd16d632646c18cfb15aa26fc5248eef1cda33ec56a8c6513de26fc7778a8312be312438c8e691cbe295452b85f1071a2e6452f8a85136a31d473d8ba30fe632cc17d858b151237c41da4a8599f62b54524895f13de2a0c63289bf1dde2e6452f8a851cbe312438c8e690be20e3457f8d1712ae1fcc5d58bf9196639ac3bb8a6318ea276c5a08a5f171e37825a0cc8511ae392468f8c6717ae2d02736ccd9136239b46b18d1712ae1fcc119816d1d3a32cc6428c75192e319a5b5c9bd127e39547498c490e3228dc6d48a0714022bd45058e8715d2257c4c3887102861a1c6328e691cbe2c0c5d88cfb1b0626fc7758b6b18ca39bc4df8eeb18921c647438b0d156e29c45398bb11752250c5038a0115ea282c5748e691cbe29645298a5715222e3c70789a7135a26d473a8c751556334c7378c65177a21041198cae99a7334c5d58bf917c239ac0048657125a32e43a88c911bde11ac5698cf706f632c40f78429168a36c2669caab171e257c624871918ca397c66981e10fe62fa44a28c1b05f6162c78e8ccf190a2f5c4768ab51cd622dc5264e0f971e29cc52a8a571402297c7078bab17c200246f38de91a19383e5c78c651cde26fc7758a7312be345c7078bbd108205b46574b6b98323a544d88d631a2e255c3f9823302da3a744a28c8518ea325c73a4b99971e31947348bbd108208cc0b68e6b190a2e6463a4c9795563c72686c6a30436189c7144caf990a39ac42b8b8f14f239a45298a5714e639bc4df8e6b1dd61cec63a8a6d195e2aac5f0837b19e126f649f8e551d26312438c8a371b52281c5008af514163a1c57489871cbe2c145818ef5137a32646c18cfb15aa292468689ad18ce325c52f8b6b171a04340048a731a75325e4d88cd8937b24fc58189bd192e397c4de89a7135a39d45b58b8d021a00245398d3a992f26c460c8d83176233ea686c95f0d0e34345f48c97183536a672f8da917d2306c4b389690cf136a64b789710cf126f64af8687137a325e2d78b211b3206dc68b4e93927e2c0c6bf8c991b062ec467d49bd9afe312438c89bd1cbe306c7498be91a1a19e24c3c93f18ca39a44df8e8f1935343627081e11ac52c6e5cf8d8a9cab39546c18bb119f5395651f8e549dfb26c44b08b27075e3bf273dccd317562fe45318e6a9cab24fc5818c991caa280473d893f160632646bf8c490e3224646dc8a4b15aa397c5398a37163639bc58689bf1d1e3bac6868e7315c22dc443886871afe312438c896118ca397c5c78987164e364475f8bb50e06321464b8a5f1b322eac5fc8be11cd6195c49684dd102236a45fa8b13195a313c6a8856b145d261e5c78ae11afe312438c896118ca39a472f8a5518362fa44c389ad136a39d463a8b1704663b145fc896b1cd53b165558a5f14aa295c6698ba30892265410d8945188e0bec2c58329199e2c545eb8ab51d8a39aa4c3cb8f15c22584734897f130e325c5de884102da39147354d0d98323a544d88bf71a1a3a4258bcae1190a325c13c88df09e205046454bf791a21a1c4d88b5b12c22fdc55f89b108362c5a77ecefd1b213c765c98f1c9c8b31d426e8cae9cab39546c18bb119f5395651f893f160632645008e7b127e2c0c64c8d7f18921c645918ba912c2397c52a8e55183229cc51b8b1b161a3a3c3438ebf1b2233b46428c1b17d2297c69b8e451ce939565ad8b2312c22cbc49d89b11caa390c49c493f957a28fc49f4cdf82b631d272ac961165e24ec72a493996b62584597893b164624e472ac6230cee23e472a8cdf1ba924e6591854b127131863a88c7a999b2c8c6c8496b83de13743a88cae927f24fc4b54c1192c23042746c9dd1b4524fe49f8bb119f6360c64c8d7f1892291c5218e891e122bd462f8c651d1a31045388ac114ee29cc49d8ccd18c2382c49f8bb119f6360c64c8d7f1d1a333451b8c5f18c231245238a431d123c2457a8a7714e625843438d6b127e2ec467d8d83193235fc7468a4714863a247848af514ee29cc4b086871756264c633856714ba2a1c19b8c4704362e8c11789450216334a6b5cd6b127e2ec467d8d83193235fc6248a4714863a247848af5146e317c53b8a73132639cc5e98ae118322dc45c78a5f17c200244968de91626287c57c8a151422086a6b5cc671726159c52e8a87066e3014623892d04362f845d1822f183225145e989b102162f62705cd030d2e)) (q (ReplayFast.packedGroup 6 0x399455389af18d61a8a695cbc51a5531ae5d68e489497292c6354e6198ba3982743cc5d1d0d319662b8c649b733b546dc4ec794963b1a77acc5d1de92b2e5258aca9ccb31d47324be998ba2fa2626cc21189933265258cc89d2b317474a4c9b9936399275fc9611d7d27fe5a789ab1c752a5e7378e65152e268417289bf196e326c6f28afd18a22d3c4d585071c76050c7474a979cca2f5c4d082e5152e39bc4df8cb719363794628850713fe3c6456789f519be0ce415c8ceb0b6a2c945614acf9cca26fc4ff8f1919362f5c5678b570a0e26fc4bb8af317662ea45d28ed31756050c19c8999144e2b1c5af8cc703ce33044e98eff19d625f42da8d66959f2b3c64f808b18e9337e7328acf19be2b42563c33913a634fa78cce6519362ad463a8f19158d27fe5eb89ff13ca276466b87ad1281335e7328c65135e141c4df8c9b17ae2a3c24f8c9f077216dc62b8cd70936264467e8d1e93ff39944d789bf19362f5c4ff89f518fe39944df8c9b17ae154456887ad128131fe4a087ad0102127c63f899119ad27fe7328a311935328e5ab8ca2952f308454b8c4d137e27fc6348be31e323b8c56449ff9842399463289bf19363a3c19c8143189a2f5c5478cb718a23bac28389ff184239944df8c9b1d1e1eb46268bd7128127fe63a88ed156a315c5ab85b51332274c67549a1934227fc0a18de5135e272c5aa8a3f13cd27fe73289bf1d1e326a73cce65137e326c747814315fa2d3c73c49e798ba2bb451b8ef49dc73b8c3268acf0286328c56389e713d627fa73ccde5007239e24d0c9a11cde32da4d0ce6f134137966108c4d147e28dc77f49a1947e399462e89bf1dd631d45558a2714de3b4c5d58aed146e3bd47308ac314e629dc5388a75157a329457e88ed1c5a3b4c5d589a114de29f45498a8114060024496832917fa339c6148de51bde37746ec8c791b86203c6b78c7b1af62da45bc861906ba07046df8d531c66392c5e18bc89c132bf4652cc5d1da632945764a579362256c3438ccd124e345a54ac59f1c2d3aee5d08eba9a932e545ce8d4894a7256c17f8d1698c32aac6304a2996b2209c5144c7796c20aac1a28c76957f050c55f89b89cab39244e78ce298572e745548c2a97df1a6c5f7493f974224fa733c54d061a399a4eac9d513313a4e5918d90953315b4646c2b919d5317e46b8c5e941f196c4eb4e239726388a528cb2b00162d8c3e88a50928f26bc01c8d109b03151c6164e79935e38ea4ebc9d716c239e262fc5cb0c3628d2522cb910c262912681cbe71a0531ae6648c690a9939961bf854d137631947328bb118d62a3461f4c6b98ca39945d88c6b19893b5648c8c5d9796308462e4c6598ca3b5462f819903921eba62fcc5f01ae121c3d74c5f899217b40cc4ed59daa317c26482cd0331317e06b87690f5d3b560cc84ef0f5d3bce7798bb09843387c1c68c5b18423b547378cb69dab317c76a4c21938230846c04e1f9cde153462f8a4b1991250e4a1893d11f6251c70f4bcb979632345074bcb941e2a645e54ca1941e2a646344a0f941e32845d8496d94122b944b6498796ee2ab46f74bb198be2ec249fcb711b61258e4b18b271d7d2ec65d8893f157a29c4539898702863a4c72a8a53152a295452b8a271c1229245338ce50cca0cdc6d78c471b8a2aac67d4b6593be2d92704cb4f1356272a67dc21b0d46027c5534bb1927e2ec467d8d831c122c3453989870f5a050c7498e55174a2c0c52a8c1919ea093c5c78be10012195c65c8c9108d633945248ce718ca2af473789bf1dd62adc5388e6914a6295c5138ea51bde2bdc555804505ca31d464289af128226445eb8d711df239ac1648d4c9d2728fc7494d2b83ae20646954e939d26312438c8919127e397c51c893f1606259464c8d83176233ea4b2c93f146e397c7498c490e32261c37580d511a225946328e691c1239545818bb119f629cc5388ab7157a2c346c189bf1dd6289c52c8e55144e24fc51b8e051882397c7498c490e3231944df8eeb176233ec6c18e09161a29c44c388d1040a25945338e69160618245f88c1916a23a6c5484a59990a3b9452c8da918322d445488a2714ce294c52a8a57155630e46d78c470cca086c3518cf71746027c5e78ef9128a0edc0eb881919121b7c6924a399dea36e451c8cfe929f26cc4a78b6d1c7d2a4663a8b6f194b1f1c6524b6f9366253c5b78e3e9d37294c52a8a571d3529667728da9171a38146208e5f157a39bc55b8a7114e608145338a5914a62a5452a8a5714022a447908bab1cc22f847358009065232e416d8c911bd637bc6df846b1c422aac0228e0d13c62fac54f8b4b064e35346af866d15c13c867728da91c0a310472f8abd1cde2adc5388a73040a29645298a5514ae28047908e6b162a00241948def1b7e01147068a9f064e2bea790c20511123c845f48ec918352fc62378609157a39bc55b8a7114e6292c5d88a67175e29645298a5514ae28045c68bf1174e060476b8665066e30bc6028daf1b7e22e44968aab1c1a38bc4958d1d16221f5c30a8e249d3713c45558e9b1475259651f8e9318921c6449f8c651cd2382472a8e5f14a6295452b8a4914e629c451b8ab7157a2ec458689871dea39bc0a189bf1dd6289c53089651caa24fc6328e9318921c644c38e5f1dea2c0c67d8d8319322d540a18d7d1cbe) (q (ReplayFast.packedGroup 6 0x3bdc6224acd937e2b345658c9b1d7a27a44f68ab315723b72636cb4703a631b25dccc5b1b0631545cd88cd177127465c3892c9a5b34b44e88d289a37346c4c58d309d1315fc4598a0093ab27546944a7994f23a226dcca791b7130de53c8c36976333cc5d84dcd94f237326efca791bbd30ce53c8c329c0338045d84d8794f2361a61fcc3f17612d9e53c8b669b5b29e46d64cc59cfa331264cca791931306653c8c189aab2dc475d806d0fd2355256dc6391d79261e5138986991b02246464e1d9c3a362a54acaad173a2a5272fc90f1d793a2e5568ba11c252b9e6208e049d630c3475e4bed95d22bd24ffceaf13fd3ba659382171dd12f965008a9b1cfd282e4df8c9a959b2b344dd8aca9403340c77d8e871402282c5748be49d7b3af45d84ad195a2326a757ccc5028626fc7574b29828230b275ecc691d7931c65ab808919c1318e4f489ed1db936ee2a38dba9b571fa413b8daa92bb1e2c2cf8e1a9c4b2dd453b8e2493e72d840c689f297df25745f749979726299c4cb4c6998d215324e0ca791382387c6314a2182a22882755ca011d5530ae2538c2a927f2ddc49f4d8188de36026dbcb8b1b6d31be5358c6e97732ee46384bef96522fba54cc6031531294e4da8a5294af152c52b4cb596aa272a666c95b199939765328e5c9c0b381465a4efb9df62fb2664c9bf19923ac42a68a8d15cd39d66bf8e7518ce397c7454a25998a28945ba8b9314ba2b6c53c8ce514ba2e4c5ba8a2514aa286c11a86bb1ca228b45b38dad1b0e15cc3b6852900be396c7268e291a860dd43bb8b7f1a960dec0228a5a9ca329e45d88cc5144a286c57a8a5519ca29745c98e511d0e388c53c8a1b14aa28945218c329c470cdc41b8e23161e2be46828a2b05923c2455b8ae9157a39bc70f8e891cce26fc1c68d831cfa3abc64d8b9b02da1eb477c8d2f194e28c256dcadb0cca0cdc6488c2f188e37143b68aaf05922e145128a2d14322f2a5c2caf9170a2dfc5158bcb156e29cc53b8ac1157a39bc70f8a0111f608bc4df838d1dd63abc64d8ef91b1e2a2c5568daf141e2ec45568e6711c6385a507caa70d45363e53c8bb10a9a0aec52e8d8f187e283c7328e670ea2308a507ca0f13ae069c7514aaf944a34145168a191795339653c8a5d1726289438b8ce514aa2abc32f800f18662c4c5024ce5972633943328c910eda28145e5ca79179636b2662ccc517632ec453cca7914fa2aac5988e99144e39e45338b751da62eac5768a7714e228dc51f8e6f1b5e32dc4978afd15ee32943af8ef494f329f45558e99144e39e45338b751da62eac53c8a3713fa1d7c51f8e6118ca23b4708800914ee37ba4feca7914fa2aac74c8a271cf2299c5ba8ed3175627f44978a771b5d29f653e8e65137e3baa598ce990bf62cc2632c9bf151e319274cca3f1d3131966558c64966326fc53e8eeb1cc929f64df8e6f196e29f45988ac312ce39e452e875f155e06ac5fe8ed317562f4453f800f1bb62a3c5498c051c462fac5228afd1366314446b89db177a326c6298e8f0f5a347a4b3ce6f196e29fc62888d716622b0c53e82db144e2ef473c8a5d146e259c7798c9b12e23b4c5d58aed141a2a0453d8a03147e3bd46528e8f15fa03547728b8d1dce25cc76384dd14e62f84004865719ce2fd47388c4f1a56320253fce6f16622b0c53e82db144e39e452e8a37196e3b4c5d58a7f14f62a3c3048f1b182e25341c1845d125e003c0d58ce716e6300c6038e53147e39e45ba8aed1dea29c453a8ca519522e3457e4a7d947e3a625decbbd1cf229747378b31158628dc65b8ef31da62eac5768a7d141a29fc6048a0302da1acc3ee8ae918a2320404f8a2717f618244db8c170cbe06ac5ff8bfd1aea04840828ef51c2238224b3caed12ce25bc60d8a3f17d12cc65988a3f1d312cc651b8b31144e39e45338e6f196e326c3af8cbf138e15944ed89b30e16347c3d68e8e938f2bf453989c718de314404f8c8119363b8474787ad18bd2cc651f8e60997f39e43af8b9314ce32dc5e688d7197e3142730ced315da398477a4e8d96623a324b8c97115d9305e73c8a671da62eac60b497192e225a451b8a3f1c5939e673c8a3f1d3137960b68d1e9cf339e44df8cab196d39e673c8de517e6141c2378c5097e726fc2fd8bf313ba2ef472449dd937e3a3c64d4bf39dd6399273cca271cf22fcc4ee8de513562d3c54b8d411da62eac5378af7001e31f453e8a7b19d22f344d58b4f137e326c74781431c8d350662889bf1936141c6a08e8e9cf339e473289bf1dd539e65f989dd1bca2ecc73c4e2d97d2306a4eeccb7137e32aa5f9cbf313ba2a5c7698bab14de29cc51b8a3f1cde38b40048ce713f9277657e8e6f196d31de4ee8c769c5b3b4c5d58aed151e2f847168b8f11da3bd47308c6497e72fcc4d08de497e739944df8eea934329844d08a971da62eac53e8a9314f62a3c513894d17e6003c63e8ddb19d2118c6b449a1934239bc65b8c51186a1acc7244c35937e3a3c64d4e49935e050c72487ad13b6273c61a4a9794c22a5a4d0c8d718a239bc65b4a979bca2a5c7378cb6952f2a5c4d082e51da62eac6288a7314ee2af44df850719363bac747814313fe2bf451e800919ce26fc64d8e8f1da62eac5138d6f013e2e8c0a18507152630a46f48ded18d632040eb8aab1af62f3c29c8a0698d7) (ReplayFast.packedGroup 6 0x3a5c72b8d971d1e2fdc47d4e979d1e2b047758c691d2e3a346628b29187d250e6c38add1d79345e62a82331a2e3a541d7847f0836250c5f38f0912f6365c4a884bf14822cfc59c89f11b063a3c4af82331c3e0e347678b9b097e2b047758c691c022f541648df7173e2f3472b84dd1d1a355461f49f19df227c41b58d011a7d345e6fc823312be345a77ecefd1d1d2f4e6508e8f1aca257c4d88a37147e2b047758c69138214fc55b8abd18c6290c523898117563a545e983af08fe106c4a18be71e1231247008d9715ea254439d88111cae05445978c2d1b4636dc77c89df14662d4c4f88a3109f638da6dbca7514e618146db8ccb1a0930b65238a431e122bd40a88ac11dd630b475e4ba39942290c5238d7f1d023c2457a8ba3135a311c73a49639bf232844b189ec988f360c7478c191496208c62489ed1c3e0e3462d8ac11dd631a451f8abd156e29dc5398a5d0ace3b0433283371922311c3b6821b143e28945578c931c022cb45b88b9b1d9e002c22d8cbd18a926b67478d83183237e46508d7f189227b470f838d18b626b47398b9b12fe32846938b711d02291c5218f0915ea28dc7878e0d169226e24bfcc5512c7258c4bf8ea89e1f29d45398db719963c3a5d1cd83194237e45d58a4714863a047848af51c3e0e3453b8a73174637e47478d7f189227b44ad89ad1a2e249c55f4ba39cea29742b38ec1066e311c10d8ba3045e32cc0858b089b07360c60c4edf9942359451b8a3f1dbe2c7471f4e979d1e2d6c4d98e969ccb00e47324c199942359460c8db915ca28245398a7714e228dc51f8a791d0e3c244b6894b15ea32646bf8c491dd23b7c58e8cdb1cea2d3c7014ee9994228dc6bf8c491dd23aa47578d590d2e3bac5608c69157a29d45388a7714e62e947008e891be638346b28d131a4e074c5a3871714c2336c5ae8e750cbe26ac6238e35043626145d68ad71392321a774cca11d1e349c7578d590d2e35fc62487171dd62b046348abd156e29c453b8a7314c22e9466d8ee91cea38045a789ab1d122d7432f800f188e2c4c10d8a1f175a341464382c903ba3be26f9c6970e2e29841818db71be608fc6738de91bda35b42a786e515413abe5388a7714e6336c7578e749b0b32843e38d84983332846938db915ca28245398a7714e228dc51f8a791d0e3c244b6894b15ea326460c87171afe312463785fb19423a3c6fd8a3f1afe312451b8d6f049e39fc5918eeb158231a40c08e0117562f4455e8ab714e229dc5398a6119b625847648e751d263aa45aa834519c235dc6388c3f178a38344df8ef9171230aa637ccc519b6289c73a89af18de32d473f4c6f8d2e31ba6b7c71714e229dc5398a61144e17ec5558d6f125e06ac6d78bfd16f22f82550caa110a62a9a5d8cbb11cca23b463d4db99942349c6dc8ae5141229cc51b8a3f14ea29e47028e871e12340c4a58af5193235fc6248a9b17562f4c60c8a5f171e2f84004892d1922323c4c18db71c1a2d244dc4a9b994235945258ac11dd631a454d8c3f16ee271451b8a3f1d0e252c64c8d7f189228245728a791e122bd47028c411a0625b470f838d157a2adc53a8a7114ee29cc6dc8ba9155a36647548d371cea2e4c52e8ec10ace208c3328337192230bc752893f1b5e330c6238dc500120fdc4718eab04361a8c6a48c6d143a08bc77c8c19154e0fac58a8e2f061a38045eb8ce919d629447504d999d1e256c5938d990e06364254dcac11dd6270c75e4db99d1e328451f8a791b7225b46818ccd068a349c6508a37147e3a1c4a58c9914122b9453c8f0915ea25b46818db915823bac6348abd156e29dc5398c3f153639d452e85671cba3a3c6508a3f14f225b46818db9199a2ed45048ae51e122bd45568d489cbb3be45148bb1163630645c68cf9162a30140048e5d1bd2284410d4b1b9aca26c42a58b189e3329cc55b8abd1e3238aa675cef70b6a0dac6754a239476288c6744a299bf62c8c5144d379bf23a3c4b08d031a6e2afa6adcba11ab5258e4b18e8e95bb2e7431c8adc972b3a3c5ca8b75148239cc5968b1b17352ace62689ed9942291c51b8a3f1486254477d8f089ceb28fc73a49e99942291c5218dac959732847478e811ab233346814b5d944e1c5c16d8b5c9def0ce47474c458f5a3a3a664c8711d1d292e1388e8e955303547474d6591a23a3a689c5fd1d1d349e0a18e8e9bf708147474df98d0e3a3a6ddc46f1b7537de6fb8df91bf6349c6898b2b16461ca46b24dbb944e36ea566cb4f1356272a6a3cb5d143a351a78cc6131df131b64d88c6c9d9f2cac4ad8ece9bcb276c6f24c9b86d60ce406a886516c610946964a8d86d62d5c32489989d131ff47444bb19c022ec45468c6898c7318c64d4b6f96de326a5eccc9b0dfe18b45ec49bf937e3c624a7c94f19352c6658c8c9a997b32f464d4ef99df2326a518ca3119353b7e76f8c9a9ae335c464d4ab5956a326a775c9bf1dd53a3e7478c9a9d9301fc7644ca1937e3bac6504e2d946e28fc71649f1937e00740ba89f0993726fc64d4ad192c22b447398e9317360d14566838c95a326fc5684eaf9d5e26ac65a4f0f82a23c3a573c1611a09356e0368d5a931338fc4c48e369c1b383451f8ae6954b2a945548ebc94171e2c63d4e55935e141c3d681431ca928d624d84a314692b365668a0b151a26fc6318a4b1992)))) (q (q (ReplayFast.packedGroup 6 0x29c452389c316ee2e8449f8dc11b16195c62a8b6711f612fc5208abf167e2cf459c8c6317c2269c5328c4d12c52f866fc8ef715823bac6348a73162a2f847178e0117562f5c52989bf0b6a307a4e1cac11dd63af26c6ceeb158236344e18ebc9b1b360c6508a3f146e363477d8b2b189a2e4c5ba8e1f071a276c5cd8b7115823bac6348a75148629c45238c3f174224fc65486651d82361a595cca11b06306470f838d13b62e6c51f8a371b1a3bec6248e8118b62b047758c69138214fc55e8ab716562e7c62a8b8b1dd62b044e18ebc971730fc5d08dc116862e3c5c58b9719b228cc77c89ab07d638da5cfcac11dd62e7c4e18ebc973f3a3c5cf8ca11b062aa46938e1f071a276c5cd8ac11dd631a461f8ba116ee2cac5b88d8d1d02270455e8ab714ea29c455289ff17422ddc5b88a7514e22e5c2538ebb1b1527fe77c8b5700da36b425f89ff13aa33645e285b5171e2f0426e8e00973f39546624b2b9832387c1c68c5b1656360c70f838d13b62e6c55b8abd03ba3be45cf8b9715823bac6e08ebc9657141c62a49db9d1e2b047758c69137630fc5bb8aad13b639cc6d6cca1146e28fc7438a4314e2291c53b88fb12a2377c5748a6f17db289c6c449d19d1e2d5c64d4b63921628c24edcca11d1e311477b8c1915823bac63489bb187e28fc51b8d8d1df6312470f838d18b6270429f8abd156e33144ed8b63194230647478cc513a22b047758c69137630fc51f8a371b1a3bec70f838d18b62e5c5f68ca11d1e30645ce8b771c3e0e3462d8a75148629c45238dad1b6223ec5968ebf165631525f6c1610cca0f7c165877d098a2fb46508a43148e2b745108d8697db31544328bed121e39546264bed99422e5c51f8a371b1a3bec7438a43148e2fb46228aa9198a1acc5608eeb18d226ec61f8b9d13b639944d78ec319c62f5c4e68d3d178a34525f6cc4d1d822fb25b1cef916c634bc3018a3105ea329c15c8a990ada1acc5e289471a2234fc62a8c4d134e2d0c5a6802311be389411a8a3297db265c5f64b2b8c722a524e8cca1147e28dc7438a43148e274460c8e8f15823bac6348e1f071a316c5958d4719422cac49e8a3f146e363477d8e871486291c7028e8f1832311455b8abd1656387c1c68c5b1ae230647478e1f071a316c2018ebf18a935c66628d7116ca11bc5188c5505ea235c51a4e05960e2bd47028a4b1d1e311455b8abd14a23be45608eeb18d226ec61f89db1ae22d9455683b114620bd46908947134e35246264e05998a30647478e1f071a316c0a08ebf18a9351e70088111d7e31524e8c8fb12a2377c5748ac11dd631a44dd8c3f16ee29c453b8aad02aa29846c44d8d9b06387c1c68a43148e3c244a88d8d13a22e6a4c3ccd91ce9288631c8a2093a339cc7474d8d98322b047758c691b1a30fc5bb8d03148e290c7848af50d2e387c1c68c5b157a2adc5b88ba113a2261c5a18b9317162e5c77c8d471a4e28dc4e0836b14c238144ff899919b20c647064e0596ee28dc51f89c10a7e38145388a7718ce39d45198cd907d638dc4d98cc5155a289c38b8eb31815351e62a880310f229846a349879a062b047758c691b1a30fc5bb8b71174227445238a431e1225444c389a712c1261e5b88a7514e22e845bb8d8b14ee261a6a3cb7714e229dc556846f144e373c6d783f7125e351a4e8ca7514e229cc535824f171e27445f04d8d95823bac4e18ebc9b8332845b88a75148629c45238b771b8230cc6c64e379c6e00740ba8a309c6f359477b8e371a7e13ec5af8a3092c3360c6938c191dee311474789611c3e0e3462d8a37147e2b047758c69138214fc7028abd156e39cc5cd8b0f18aa200c4f98b4f02a2353c5a18b8b172e3be44e58e8f194235946898ab7157a3be44b08a37147e270429f8e05068a31dc5b08d911cea319c626895516662c9c66c8a331d522c640e98989130a10dc62549cb987e272c73a8c67189a33645198edf07d638045dc8cc513b6180c07d8d0f182a347a6a7cd831d1e387c1c68e7317362b047758d4f17423af26a7cd8318323a3c70f838d18b62c3c62a8e73173627cc5a78ac11dd63af46e0c15110062dc453a8a7116ee21e449f8d8d195205846e081111a9e2efc6ab4b4f9942349c51b8a3f1382290c5238af51e123bec7408c4d19b22d3c4e549f399422dc47758a75148629c45608a4716ea2e4c4f98ac11dd632445d08ebc99232e4c5ba8b7114ea29c46c58c911d8127ce6198d8d17423af2587ce8f1b06328470f838d1ce62e6c55e8ab714ea290c5388a47097e290459c8b0f1d1e349c5548ef71b06328459c8b3f16e22b047758c691c3e29d45218a3f146e29c452389f3132230fc1b58b77174234b45e285b50036380460e8b9516e229d453888db13023a245c9893f02c2353a744cc4d1d122b9c5b88bf51cc52e566198af51b1a3c245c98c4d1df52c3e77c8b0f1a4e272a587cb0f172a32447608b66961f32845cb8a37147e2b047758c69138229d45218a71148e39d46268cd91df63b7c7848e0115ea3a244c08b0f02c224fc75e4981947e28dc34b8823189a2802631cc191d1e3bdc5548e1f071a316c55b8abd18c627045218a4713022e8c66c89b11a2e32846b289b1156e2af45e98b1915823bac5218a47128635944d88ab7157a2f4c58c85e512be318c4c088fb02a224ec49e8b2f1dfa) (q (ReplayFast.packedGroup 6 0x2fa45774dfb9a4e27046fd8e7519b2297c7478df9194228dc51f8d8d1a4e37ec6268e7f156626ec66289b5194230647478a3f146e349c6fd8c4d1b1a39fc5598e1f071a316c6668ca114ee2b047758ebd155a2ddc5388a271b5e24bc5238a43147e28dc6938dfb189a3bec7848dbb15e933367728c54936b28044da8ccd19da3ab47544dfb94ba30646fc8ca11bf62b047758ebd14ca23ec5f689bb198a363470f838d18b631a44e08abd156e35fc60c8e8f15823bac75e88fb16ea363470f838d18b629d451f8a3714e229cc5c68cf9180a3c5c54e8023170e31545968a409aff33646bf8e811ab22b2c6248d0316462ed44a98aad1a923be45ac8a291c02309462a80231022288c3328c2f07ee285c5e2896f13192f165e28ea90b5e34d2511c0231446309c1658b7d1c2d30966fc8ca1184a30fc5294a6599422fb46c689c1148628fc51b8a4714e6377c57a8f091d0233645c68a6519f12fb66508b7515823bac5218a4714ce2fb45388a7714e6336a5f6cddf1d7a29c453b8aad17d926ee4dd8d27138229b45348986987f16bc75449bb99422b047758c69137630fc5bb8aa51a4e363451b8a3f1382290c5388a4714ee29cc7398ca11dd62a945608c69137630fc6938d8d146e28fc4e08a43148e29cc5d28a5b11c630cc60c8ca11b063a3c52d88e302aa2e945608eeb18d226ec61f8e1f071a316c5218a471dca31543c58dcd1d1e30645608eeb18d226ec61f8e1f071a316c7728c550f162a946938d8d146e28fc4e08a7317a20fdc1658c7d185e385c5be8cf91b592f467478c1915823bac63489bb187e387c1c68c5b1dca31543c58aa517a2349c51b8a3f13822e8470c8e130ff630bc5058a23189a39d45008cd9156a28a45d84dcd9b9a3a2c7668b9a986723ec4a88ab31bbe30cc7848eb11c2a3a045be8cf919b139ce6ac8e7f1dea33646268f09171a3ac457a8c270cca30146d78a2719f1288e23d8a229743360c7478e1f071a2b047758c69137630fc5d08e731735296e6508e8f18322e945608eeb18d226ec61f8b77154a349c6c68e1f071a316c51b8a3f1382290c5388a4714ee29cc52d8daf1b1210e46c386650cae23ec7728c550b3e1e2c70c8b7d1a7636b66138986974b3a3c6508c1915823bac63489bb187e2ddc5528e1f071a316c5218a71148e29dc5d28a270bf636b452d8ee50356030c6c38c550b3e1e2c2a389749a4f32846938e8f1b0630646c68e1f071a316c51b8a3f15823bac63489c1157a2adc5388a7715b226ec61f8b77155a27b46938acc93db33646bf8d59189227b45f28cb51dca2b445308a27135e31545d0806d1b9e33143c58e1295b32b047758ebd1832349c6c18ab7157a2b645c48b4316fa2de45d78d8d1c3e0e3462d8a37147e290c5388a4714ee2ab45bd8a8b1b063a3c70f838d16f62e6c55b8abd15b22e4477c8b4319352a2e62a8a8b13722b4477a8f091a06297c57a8a271d6636ea545cca10b3e2ab45458abd1486291c53b8a7311f627a461987550902139c70a8a5f1c62086c351878b0c4e2a9a5bdcc191a4e328455b8abd15b22e4477c8ac11dd62df45bd8e1f071a316c634806d1dee380426e8a8d1a4e328455b8abd15b22e4477c8ac11dd631a40368ef71c0213745568b8916fa2dec6c68a37147e270429f8dab12ba33144d78cb519de38bc73f4a8d98aa2a344cc8c3710ee11046188a2f1ab526667478ca11a4e2adc55e8ad917223be40ee8b891686363451b8a3f138214fc7728e7f133238be18c8e2e9def3a3c6508ef71a4e2adc55e8ad917223be40ee8b891686363451b8a3f138214fc5b18c011462323473f8c4914660c644cc4ad99832349c70f838d18b62b047758c69137630fc5568ad91726292c6508e8f1b06290c5238ddf11f62b047758c69137630fc5bb8e1f071a29d45388ebf13a22cb45cd8ba1170d292e62a859f14962e8470c878b19463312525cd271b0632845258ad916ae290c5238b931bbe23ec4dc8ac11dd631a44dd8c3f155a2ddc6c68a37147e387c1c68abd156e29c453b8a7315a22e6c77a8a511a06380452f8a2719e22c525c9cac11dd631a44dd8c3f155a2ddc5388a77172629ac5f64ad99832349c6c68e1f071a316c55e8ab7148628fc51b8a471df22b646508ac11dd631a44dd8c3f173a2ab45bb8a43148e2b6c2cf8add1c32386c70e8517172636046c34ad998aa2b647478ac11dd631a44dd8c3f156e2af477c8b9d16ee29d45388ebf165a39546d88657137d2b6647d895113d23c2432b8ef515b226fa5c9cd8d147e28dc5398a5f19f138766c68a75146e29c470e4e2f946631224dfca73198a26fc5368e2e9cbf3bac5608e5e96c7211c5b14adb9dd62b0456d4d8d9b063a3c70f838d1b1a2e4c5b88b9b188a39cc47d4c459b0632846228c631c3e0e346c68b9316e22e6c5608eeb18d2290c51f8a37148e29cc4f48af50cae3c2477d8f191d1e37e46648a43148e2bd478489e90cae257c55e8ab714e621045f7845b1c5a2f6452f8cc51c5e2f5c55a87d11a353c667008857162a3c6471589a714ca29b45eb8c4d198a07746f24c639d1e360c70f838d1b1a2e4c5b88b9b1382318c5ad8cd91afe312473989ec9727349c4e08abd156e2d0c5c98b8f172e318c77c899f16b6336473a81dd1c752dc660c8ca11d1e2dc46c6895f1c3e0e3462d8a751486) (ReplayFast.packedGroup 3 0x37ec6c68e1f071a316c51b8a3f1d0e3bac55e8ab714862b045238951194230646b28df91bf6349c6c68e1f071a316c51b8a3f138214fc55e8ab71486291c6248eeb15823af460c8e8f1a4e28dc51f8dfb14ae28046268a471d0e290c49e8b0715ea159c52e8e1f071a316c7728c5508f62ab42cf8023147619945d08e16989339fc77a8c49189a3c246818af5136239d46088b1918aa3bf45778be918da28cc0b88a5d1942349c51b8a3f1b1a39fc6268a4714863bd47848af508f6397c7758ac114763af454a866492a323ec4a88d871e122ba477a89b11d2a2c6c75a8c5515ba3af273acdfb1b1a28fc51b83af0836))) (q (ReplayFast.packedGroup 2 0x2dd45338ddf1bf229c453b8a7319b5377e6ef8af51b123c245558cc5129e1f1c4418e2c989b313476f8d851c022c645b78e3f198a2f5c5558a6f1b1a318415d8dcf16ee3af26c6ceeb1582129c75e4a3f9bf232845238a43147e363451b8ef51e122bd46938e7f189a29c453b8a7319b537e66508df91832) (q (ReplayFast.packedGroup 1 0x26cc5d28cc49acb35946fd8a3f16a237e45138d2715823bac6348abd156e29c453b8c4d194235946fd8a3f16a237e45138abd156e290c5388a4714ee) (ReplayFast.packedGroup 0 0x1bf637e451f8d65134e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000000002000080080000000000000000480000020000000400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000002000080080000000000000000480000020000000400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have c0 := RecoveredU60.link hp orient incl fit
  have b4 : plus l z d 4 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j1.mp) (eq.mp a))
  have b17 : plus l z d 17 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 17 = true ↔ _s 16 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b23 : plus l z d 23 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j4.mp) (eq.mp a))
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b53 : plus l z d 53 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 53 = true ↔ _s 52 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j2.mpr trivial)
  have b93 : plus l z d 93 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j5.mpr trivial)
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  exact peel_all [8,34,46,77,103,106,175,187,205,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b38,b51,b53,b87,b93,b102,b121]) rfl
