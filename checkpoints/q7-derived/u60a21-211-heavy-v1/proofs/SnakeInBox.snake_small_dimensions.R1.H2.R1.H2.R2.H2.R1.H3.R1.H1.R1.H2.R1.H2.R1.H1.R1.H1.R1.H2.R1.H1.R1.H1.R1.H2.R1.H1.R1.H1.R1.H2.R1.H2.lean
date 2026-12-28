import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4473337)) (leaf 52229017165851)) (.fork (leaf 1119166711812874212685653246020) (leaf 681))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 66528037642313)) (leaf 4571537)) (.fork (leaf 655) (leaf 1183547452611514839356069363806)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 92919001325703)) (leaf 16480616639220310139)) (.fork (leaf 4407767) (leaf 442032743119))) (.fork (.fork (.fork (leaf 53926305) (leaf 585)) (leaf 1064700371882249584611865968782)) (.fork (leaf 1267728283084202655529647472768) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 140204444672215)) (leaf 1208304440598833875861399470184)) (.fork (leaf 55528894341157) (leaf 4440517))) (.fork (.fork (.fork (leaf 4588005) (leaf 4571567)) (leaf 1138976170883411369896696709196)) (.fork (leaf 138003407855771) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 1247920940039705221737177874552)) (leaf 66526426882133)) (.fork (leaf 136905641238745) (leaf 4440549))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 56859399)) (.fork (leaf 16516627844052246619) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(monoC true 23 5 (by decide))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 52642485)) (leaf 44535388905541)) (.fork (leaf 4473321) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 47380054034)) (leaf 871577492225609516479488393296)) (.fork (leaf 48856629288) (leaf 133606166782051)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 70927023808609)) (leaf 822024830477183337389646970892)) (.fork (leaf 31339638497305) (leaf 4456873))) (.fork (.fork (leaf 95111044505613) (leaf 141304358985919)) (.fork (leaf 24740152582149) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 1267728283084220674327277469824)) (leaf 127008023060679)) (.fork (leaf 58384725) (leaf 54483429))) (.fork (.fork (.fork (leaf 56367819) (leaf 1262776220732490710621275799678)) (leaf 58384669)) (.fork (leaf 871577492225609516479488393248) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 62125695688749)) (leaf 4571547)) (.fork (leaf 76425118900227) (leaf 56335047))) (.fork (.fork (leaf 57465681) (leaf 139103053717709)) (.fork (leaf 136905372803303) (leaf 57809787))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 124807791796355)) (leaf 54876693)) (.fork (leaf 53330676293661) (leaf 55777923))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 123705863938201)) (leaf 4227333)) (.fork (leaf 583) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4292891)) (leaf 1158785629363639204299945443412)) (.fork (leaf 58022805) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 55531042086981)) (leaf 141302345441489)) (.fork (leaf 54532587) (leaf 16476112489837125755))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 118209782145159)) (leaf 70926621139049)) (.fork (leaf 140203907735727) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 56515293)) (leaf 139104127393965)) (.fork (leaf 4432411) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4440501)) (leaf 111610833232003)) (.fork (leaf 437334549187) (leaf 53328528777233))) (.fork (.fork (leaf 135805190037703) (leaf 140204578398331)) (.fork (leaf 135805189939383) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 67627415068771)) (leaf 35736342749201)) (.fork (leaf 100617059377319) (leaf 114909770817679))) (.fork (.fork (.fork (leaf 54696447) (leaf 118207768879239)) (leaf 4473301)) (.fork (leaf 140204713140347) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 34636696870927)) (leaf 673482905652376172523805573128)) (.fork (leaf 136904298930329) (leaf 463107498759))) (.fork (.fork (leaf 134702591025205) (leaf 440690401997)) (.fork (leaf 468879565591) (leaf 92919001391241))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 58384671)) (leaf 439079592649)) (.fork (leaf 53332689936415) (leaf 4407751))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 33538661785629)) (leaf 41877512257)) (.fork (leaf 52883652708) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 46173003905)) (leaf 1049843277800734667185996464168)) (.fork (leaf 58399683) (leaf 141304358985967))) (.fork (.fork (leaf 56548065) (leaf 26941189365777)) (.fork (leaf 4506061) (leaf 88521223397525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(incC true 25 50 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 841863304062557166928214507588)) (leaf 464718308107)) (.fork (leaf 623) (leaf 4522493))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 140202699514015)) (leaf 91819355463811)) (.fork (leaf 1030033819615609698666218127392) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 469148033815)) (leaf 46843117578)) (.fork (leaf 45636067449) (leaf 39192829977))) (.fork (.fork (.fork (leaf 4440523) (leaf 112705378295877)) (leaf 4243739)) (.fork (leaf 132507057627309) (leaf 123708011454623))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1257824460501553204927940493436)) (leaf 45501833335)) (.fork (leaf 575) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 51129505521691)) (leaf 136903762026697)) (.fork (leaf 121506572230797) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 138005018534011)) (leaf 136905372803301)) (.fork (leaf 52212482138) (leaf 69825364353055))) (.fork (.fork (leaf 35738356211743) (leaf 990414902064898750246649135120)) (.fork (leaf 96217938911367) (leaf 48934106603545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4243717)) (leaf 53332690001951)) (.fork (leaf 42686259806) (leaf 102814740209691))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 58384705)) (leaf 140204444672231)) (.fork (leaf 4424105) (leaf 137997233119339)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 139104664461493)) (leaf 4358529)) (.fork (leaf 57613155) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 55531042021381) (leaf 55827081)) (.fork (leaf 35736342732817) (leaf 130307497500869))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 87421577420827)) (leaf 639)) (.fork (leaf 117111747322053) (leaf 478410187567))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 458677773053)) (leaf 1119161876109595754168954421316)) (.fork (leaf 141302345244833) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 812149115899509319876720754696)) (leaf 42336097181701)) (.fork (leaf 138004481728715) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 88521357615255)) (.fork (leaf 4456887) (leaf 78624276406403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 114, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 55237185)) (leaf 98)) (.fork (leaf 62125695672361) (leaf 53746059))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4465183)) (leaf 132506789159081)) (.fork (leaf 4210975) (leaf 17044242358287)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 53331750395921)) (leaf 454248047345)) (.fork (leaf 66527500738601) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 58384741) (leaf 140204577906811)) (leaf 1242968575382764907674482425974)) (.fork (leaf 138004481663099) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 1138976170440675999679115264076)) (leaf 4555181)) (.fork (leaf 127008828317795) (leaf 4571545))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 54499815)) (leaf 46440415236)) (.fork (leaf 136905372803273) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 130306155323589)) (leaf 99513654485013)) (.fork (leaf 4407711) (leaf 141304224751857))) (.fork (.fork (leaf 53565813) (leaf 452771472107)) (.fork (leaf 4227353) (leaf 95118293082253))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 123710025179345)) (leaf 4309253)) (.fork (leaf 132506789404841) (leaf 58384695))) (.fork (.fork (.fork (leaf 58384681) (leaf 66528305913909)) (leaf 31339772813337)) (.fork (leaf 4473315) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 1109271653573455062323789299776)) (leaf 62128917192777)) (.fork (leaf 464449839883) (leaf 138004481400955))) (.fork (.fork (leaf 112706183635021) (leaf 38655893521)) (.fork (leaf 35737416605737) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 454113813233)) (leaf 123705863954577)) (.fork (leaf 911196409186092210184164016208) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 1030033818471898054197563752480)) (leaf 435857973953)) (.fork (leaf 68727329169461) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 1208304440598833874761887842408) (leaf 4555261)) (leaf 95115071070253)) (.fork (leaf 85214097530891) (leaf 132506789404873))) (.fork (.fork (leaf 136905775554777) (leaf 15935667331822084195)) (.fork (leaf 57645927) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 58384753)) (leaf 132507192058031)) (.fork (leaf 47834058006599) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 4522401) (leaf 643)) (leaf 599)) (.fork (leaf 53959077) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 130306155323469)) (leaf 45631544647683)) (.fork (leaf 56187573) (leaf 57826173))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 109410601984131)) (leaf 35737416605713)) (.fork (leaf 51129237069845) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 57990033)) (leaf 138001394393243)) (.fork (leaf 136905641205941) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 99517815234611)) (leaf 106113677910169)) (.fork (leaf 130305886871749) (leaf 4972590)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 58384737)) (leaf 70927023743073)) (.fork (leaf 4588027) (leaf 55417431))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 48185458718)) (.fork (leaf 139100905971885) (leaf 127004935774343))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 118] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4440477)) (leaf 98416693764227)) (.fork (leaf 461496689413) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 54843921)) (leaf 1143928535577245169356555534414)) (.fork (leaf 55073325) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 457335431929)) (leaf 4456879)) (.fork (leaf 4588017) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 4571585) (leaf 136904835915977)) (.fork (leaf 615) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 4243741)) (leaf 43432789811215)) (.fork (leaf 140204578660475) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 54352341) (leaf 85218258296859)) (leaf 4268551)) (.fork (leaf 4440461) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 86322064891931)) (leaf 30238650343447)) (.fork (leaf 16516663028424859803) (leaf 5014111))) (.fork (.fork (leaf 123709622493337) (leaf 53002939)) (.fork (leaf 457066963705) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4588003)) (leaf 1247920940039705215139034103928)) (.fork (leaf 469013799703) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 53332555702301)) (leaf 85218258313243)) (.fork (leaf 4522457) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 461630923525)) (leaf 131407277777123)) (.fork (leaf 693292364427837485998026178580) (leaf 4456897))) (.fork (.fork (.fork (leaf 450892194535) (leaf 4456849)) (leaf 57727649128487)) (.fork (leaf 114912858284177) (leaf 102814740275227))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 5218508)) (leaf 136905775440087)) (.fork (leaf 99515801968661) (leaf 16512158879041675419))) (.fork (.fork (.fork (leaf 4407727) (leaf 1105924)) (leaf 463241732871)) (.fork (leaf 85214231748619) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 121510330736797)) (leaf 134705544077493)) (.fork (leaf 68727597867061) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 55614063) (leaf 125907840344261)) (.fork (leaf 58186665) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 56154801)) (leaf 4522397)) (.fork (leaf 141304358985951) (leaf 137997098901611))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 110512261243017)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4555201) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4522395)) (leaf 445254361817)) (.fork (leaf 4456905) (leaf 58384657))) (.fork (.fork (leaf 138003407790235) (leaf 123705863905425)) (.fork (leaf 66526426767385) (leaf 53332555735117))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 114912724066501)) (leaf 1138976170883411369896697167948)) (.fork (leaf 4456839) (leaf 55990941))) (.fork (.fork (.fork (leaf 4374809) (leaf 53975463)) (leaf 1178595087991454503742496538716)) (.fork (leaf 635) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 443777786579)) (leaf 841863303177095435342177665044)) (.fork (leaf 53332287348809) (leaf 66527500509225))) (.fork (.fork (leaf 54663675) (leaf 698225385127853240133640929290)) (.fork (leaf 138005018599603) (leaf 47830836387863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 119311441764563)) (leaf 129208120270947)) (.fork (leaf 92918464454791) (leaf 4235779))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4440525)) (leaf 4424093)) (.fork (leaf 99517816021045) (leaf 123708011454621)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 62126769446957)) (leaf 114912724066449)) (.fork (leaf 443643552467) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 4538779) (leaf 47832447000599)) (leaf 56351433)) (.fork (leaf 56531679) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 127007486189767)) (leaf 443509318355)) (.fork (leaf 4530727) (leaf 4555183))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 132507057823917)) (leaf 16476099295160590435)) (.fork (leaf 105015105871919) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 125908377215173)) (leaf 101717107974313)) (.fork (leaf 95117218521101) (leaf 84122371432583))) (.fork (.fork (leaf 4587973) (leaf 1247920940039705221737177612408)) (.fork (leaf 4407759) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 1163730740281207899548793618518)) (leaf 139103322218701)) (.fork (leaf 444985893593) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4563499) (leaf 1158785629363652716749034913876)) (leaf 4440493)) (.fork (leaf 130) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 577)) (leaf 4473241)) (.fork (leaf 4522497) (leaf 139104127590573))) (.fork (.fork (leaf 4538769) (leaf 43488321625)) (.fork (leaf 822053845287203943693542785036) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 123709085556937)) (leaf 140202833862815)) (.fork (leaf 99516339658901) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 476933612333) (leaf 871577492225609516479219892256)) (leaf 55433817)) (.fork (leaf 1059748007188411278803332268172) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 106115557138605)) (leaf 55056939)) (.fork (leaf 132505178595533) (leaf 476665144109))) (.fork (.fork (leaf 130307497500845) (leaf 66526963769417)) (.fork (leaf 53778831) (leaf 4506059))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 40266702889)) (leaf 4440531)) (.fork (leaf 128107132035269) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 4506097) (leaf 464584073995)) (leaf 56138415)) (.fork (leaf 56908557) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 58219437)) (leaf 4210999)) (.fork (leaf 4473319) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 4571561) (leaf 4473257)) (leaf 476799378221)) (.fork (leaf 1119166712108040132263515553860) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 123705863954585)) (leaf 4587989)) (.fork (leaf 137997233119323) (leaf 124802288148579))) (.fork (.fork (.fork (leaf 4325659) (leaf 7129)) (leaf 54680061)) (.fork (leaf 458812007165) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 53332287234073)) (leaf 52231030431771)) (.fork (leaf 4506031) (leaf 16512123694669062235))) (.fork (.fork (leaf 4424177) (leaf 69825498701855)) (.fork (leaf 62129453998121) (leaf 1238016210762704572061983604852))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(limitC h true)⟩,(monoC true 11 4 (by decide))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 1143928535577249675704961974350)) (leaf 66526426865737)) (.fork (leaf 4522423) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1228113899115955198962762645616)) (leaf 53582199)) (.fork (leaf 101716973494325) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 55040553)) (leaf 58383297)) (.fork (leaf 129207986053219) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 114912858317003)) (.fork (leaf 950815326183454880137596502080) (leaf 70926620958809))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 625)) (leaf 4456961)) (.fork (leaf 57105189) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 43756789853) (leaf 103916265447477)) (leaf 822053845287149898848545570828)) (.fork (leaf 4538783) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 26940249612303) (leaf 693292363247137775041065943048)) (leaf 4596271)) (.fork (leaf 458543538941) (leaf 4473271))) (.fork (.fork (leaf 130303739125805) (leaf 1010224360840251973481186525208)) (.fork (leaf 99509627953173) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 1049828770395719859609753681960)) (leaf 4587977)) (.fork (leaf 51407077454) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 119311441272983)) (leaf 452368769771)) (.fork (leaf 112711552868493) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 53328528744465)) (leaf 120407194820635)) (.fork (leaf 15940171481205268579) (leaf 4440565))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 138003542139035)) (leaf 141304224751809)) (.fork (leaf 123709622493385) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4489633)) (leaf 56171187)) (.fork (leaf 4587981) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 55450203) (leaf 141303419248833)) (leaf 4456945)) (.fork (leaf 91818818592899) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 1049843277800703140339202981928)) (leaf 140204578889919)) (.fork (leaf 130303739076653) (leaf 4440469))) (.fork (.fork (leaf 136901614280873) (leaf 1109271653573446052925511303232)) (.fork (leaf 1010224360840251973481320841240) (leaf 140200686117023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 35736342749209)) (leaf 134705812644067)) (.fork (leaf 1010214688548219814063071363096) (leaf 4555265))) (.fork (.fork (.fork (leaf 4292893) (leaf 125909316690019)) (leaf 671)) (.fork (leaf 46734143692805) (leaf 114909770817673)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 136904835915945)) (leaf 469282267927)) (.fork (leaf 128106594902153) (leaf 58384765))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4325657)) (.fork (leaf 4522421) (leaf 141303956283609))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 119311307448473)) (leaf 4407783)) (.fork (leaf 44) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 70926889590881)) (leaf 4407803)) (.fork (leaf 665) (leaf 138001528610971)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4473303)) (leaf 56892171)) (.fork (leaf 18143888236565) (leaf 124801751228515))) (.fork (.fork (leaf 67626206978075) (leaf 4473223)) (.fork (leaf 4407703) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 50064736314)) (leaf 132505178546321)) (.fork (leaf 822053845287203943693542834188) (leaf 43085619283))) (.fork (.fork (.fork (leaf 455724622579) (leaf 57629541)) (leaf 53332287332425)) (.fork (leaf 101716972740661) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 128107668906181)) (leaf 51944013910)) (.fork (leaf 135804653084887) (leaf 466194883345))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4407779)) (leaf 54335955)) (.fork (leaf 732911281978543928618877485064) (leaf 4489709))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 1084509830141125496230477217846)) (leaf 53331750412361)) (.fork (leaf 4440475) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 57285435) (leaf 4260113)) (leaf 87421577486363)) (.fork (leaf 70926889525345) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 5021876)) (leaf 53942691)) (.fork (leaf 121509793800269) (leaf 4334095))) (.fork (.fork (leaf 118208171532423) (leaf 18144022437911)) (.fork (leaf 99517413531813) (leaf 4260111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 136904835670185)) (leaf 121509793849421)) (.fork (leaf 58203051) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 4260137) (leaf 633)) (leaf 455590388467)) (.fork (leaf 4587985) (leaf 140204578791547)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4407755)) (leaf 140200686117039)) (.fork (leaf 4432411) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 40132468775) (leaf 136905641074869)) (.fork (leaf 1064700371365736244199323451438) (leaf 67627683438643))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 4440571)) (leaf 4342049)) (.fork (leaf 139103322218653) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 980510172086854270676569718796)) (leaf 767577834835439091427274276886)) (.fork (leaf 455456154355) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 141302345474265)) (leaf 250)) (.fork (leaf 96218744217647) (leaf 4260121))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4456919)) (.fork (leaf 827006209981051255601953816590) (leaf 466060649233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 139105067032699)) (leaf 46732801122309)) (.fork (leaf 1178595087991454503741959667804) (leaf 122610110881943))) (.fork (.fork (.fork (leaf 4538837) (leaf 53762445)) (leaf 18144022437905)) (.fork (leaf 473577759523) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 141304224686305)) (leaf 4588001)) (.fork (leaf 113809185431687) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 86322065875085)) (leaf 812149115899509319876720771140)) (.fork (leaf 86322065793051) (leaf 4489729))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 4522453)) (leaf 87420906365063)) (.fork (leaf 1168683104938148213610415063128) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 1129071441495734758279226654792)) (leaf 1129071441495734758279361364040)) (.fork (leaf 57039645) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 48934106112023)) (leaf 55958169)) (.fork (leaf 128108608643271) (leaf 41743278143))) (.fork (.fork (leaf 4440533) (leaf 55024167)) (.fork (leaf 54303183) (leaf 140204578824415))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 66526963769429)) (leaf 40669405231)) (.fork (leaf 113811198697607) (leaf 56711925))) (.fork (.fork (.fork (leaf 129207850852451) (leaf 141304224768237)) (leaf 74225826193411)) (.fork (leaf 58384761) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 123708011454617)) (leaf 138004616012003)) (.fork (leaf 53332555767837) (leaf 62129856700463))) (.fork (.fork (leaf 4506083) (leaf 4555191)) (.fork (leaf 114912724033613) (leaf 135805324288227))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 14844950634499)) (leaf 35737953542169)) (.fork (leaf 50601672770) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 106115288703129)) (leaf 4506085)) (.fork (leaf 473846227747) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 1010224360840251973481320742936)) (leaf 990414901474535384244131266576)) (.fork (leaf 4538777) (leaf 125906229502117))) (.fork (.fork (leaf 16480603444543774819) (leaf 467805692693)) (.fork (leaf 645) (leaf 708149458509379421723259224078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 53, 113, 117] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 53332690001999)) (leaf 140204578857083)) (.fork (leaf 4210971) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4506057)) (leaf 119309428007063)) (.fork (leaf 88521223397517) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 127005338443943)) (leaf 629)) (.fork (leaf 53823291506) (leaf 4424081))) (.fork (.fork (.fork (leaf 122) (leaf 841863304062557166928214392852)) (leaf 96218610196615)) (.fork (leaf 940910596906454227163330347068) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4489713)) (leaf 4440573)) (.fork (leaf 990414902064898750246514917392) (leaf 56498907))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 127005338427527)) (leaf 4522465)) (.fork (leaf 101715094462601) (leaf 119311039013063)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 1064700371882249584611597336622)) (leaf 4596271)) (.fork (leaf 57416523) (leaf 26941055115281))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 14844413698051)) (.fork (leaf 127008023044231) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 443375084243)) (leaf 105015105675311)) (.fork (leaf 457201197817) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 4489723) (leaf 4292941)) (leaf 123710025162911)) (.fork (leaf 4506001) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 990414902064898750246649167888)) (leaf 4407799)) (.fork (leaf 29138736029701) (leaf 4260119))) (.fork (.fork (leaf 4407791) (leaf 1168690358751333830316596461656)) (.fork (leaf 4538839) (leaf 4489647))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 42334217674757)) (leaf 53332555767885)) (.fork (leaf 4571549) (leaf 44025258081))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 473711993635)) (leaf 121510062301261)) (.fork (leaf 1228113899115955198964373258352) (leaf 1005271996146404661023355322390)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 135804250415303)) (leaf 1153833264669796396540917596242)) (.fork (leaf 132506789388457) (leaf 55810695))) (.fork (.fork (leaf 58384665) (leaf 1208304440598833875863278518376)) (.fork (leaf 4407731) (leaf 990405230067978467210733617168))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 26)) (leaf 1015176725534081272640691126410)) (.fork (leaf 453979579121) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4506029) (leaf 66524279119897)) (leaf 123709890928845)) (.fork (leaf 4211023) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 67627817787491)) (leaf 4407743)) (.fork (leaf 138001260109979) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 4292895)) (leaf 119311441764553)) (.fork (leaf 1129071441495703231432567619656) (leaf 4555249))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 4489645)) (leaf 4260193)) (.fork (leaf 106113677861009) (leaf 42414448713))) (.fork (.fork (.fork (leaf 42145980485) (leaf 89619258433539)) (leaf 67626341195803)) (.fork (leaf 1223161534459014884902752075886) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 72018481422339)) (leaf 85214231765019)) (.fork (leaf 1158785629363652716749034520660) (leaf 4555189))) (.fork (.fork (leaf 44964896879) (leaf 127008828055651)) (.fork (leaf 5014110) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16084282273381965851) (leaf 57072417)) (leaf 55253571)) (.fork (leaf 106115691372719) (leaf 4473289))) (.fork (.fork (.fork (leaf 56679153) (leaf 137997098901595)) (leaf 53331750412365)) (.fork (leaf 4497955) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 649)) (leaf 141304224555201)) (.fork (leaf 88521223381137) (leaf 64328208916533))) (.fork (.fork (leaf 49796268086) (leaf 4522391)) (.fork (leaf 139103053652125) (leaf 96211495690287))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018271867) (leaf 1218209169838954549289179250796)) (leaf 1084509830362490931464203714614)) (.fork (leaf 4522451) (leaf 4522487))) (.fork (.fork (.fork (leaf 4587983) (leaf 136904835899561)) (leaf 4325655)) (.fork (leaf 4555253) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 128107668906183)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4260169) (leaf 54319569))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 18143888220177)) (.fork (leaf 668530540958600925356459376646) (leaf 4473305))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 31, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 85222151577731)) (leaf 58384717)) (.fork (leaf 1064685864255900868649226977326) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4588033)) (leaf 67627280851043)) (.fork (leaf 83022322917507) (leaf 1168690358751333830316596068440)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 445120127705)) (leaf 87421443301511)) (.fork (leaf 127007083520135) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4506065)) (leaf 62128917192781)) (.fork (leaf 72019286728707) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 438945358537)) (leaf 58006419)) (.fork (leaf 48051224604) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 1188490447982663666200514658400)) (leaf 125909315919971)) (.fork (leaf 16079778123998781467) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 139105066770555) (leaf 35736342732825)) (leaf 861672762837928402911926845468)) (.fork (leaf 1228113899115946189564484649072) (leaf 57252663))) (.fork (.fork (leaf 42682916941) (leaf 117110136316053)) (.fork (leaf 141304358985975) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 45099130993)) (leaf 57088803)) (.fork (leaf 4276505) (leaf 141303956185305))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 437468783299)) (leaf 5218380)) (.fork (leaf 55530505150469) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 56875785)) (leaf 114912858317001)) (.fork (leaf 120406926319643) (leaf 95119232573485))) (.fork (.fork (leaf 109411004637315) (leaf 4522419)) (.fork (leaf 141304358772929) (leaf 141303419314385))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4555237)) (leaf 4530727)) (.fork (leaf 53330676293663) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 926053502972490749277473914966)) (leaf 110510650499207)) (.fork (leaf 713101822022495500225963294736) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 4211031)) (leaf 139105067163771)) (.fork (leaf 140204578824383) (leaf 54628696190))) (.fork (.fork (leaf 123709085573265) (leaf 62129722466349)) (.fork (leaf 123705863938193) (leaf 1109252612881106658073752371264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 688339999733990172990103502854)) (leaf 114909770817677)) (.fork (leaf 53205321) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 138005287166179)) (leaf 467402990357)) (.fork (leaf 861672762837928402911926845516) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 136903762043093)) (leaf 4522491)) (.fork (leaf 136905775308983) (leaf 4587979))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4489665)) (leaf 5218911)) (.fork (leaf 4424161) (leaf 4424137))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 66528037642341)) (leaf 1143928535060736335292688089166)) (.fork (leaf 1134023806189555049689116655690) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 87421711769627)) (leaf 44535523156043)) (.fork (leaf 48934106505241) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 117110136348821)) (leaf 653)) (.fork (leaf 631) (leaf 53188935))) (.fork (.fork (leaf 53017886822) (leaf 172)) (.fork (leaf 53331750395977) (leaf 132506789388489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 70926621089889)) (leaf 965653078595662189055595044870)) (.fork (leaf 44535388905489) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 88520417992845) (leaf 135805726941411)) (leaf 139105067180253)) (.fork (leaf 4555177) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4563499)) (leaf 461765157637)) (.fork (leaf 99509359501333) (leaf 102814874558491))) (.fork (.fork (leaf 55220799) (leaf 85221614641283)) (.fork (leaf 122606352326811) (leaf 4440541))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 141303956299993)) (leaf 114912455172233)) (.fork (leaf 1079557465668652625655670014100) (leaf 135804653068439))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 657)) (leaf 24740957888517)) (.fork (leaf 4424149) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4366867)) (leaf 137996964552795)) (.fork (leaf 100617059360903) (leaf 96218744414351))) (.fork (.fork (leaf 120407060602907) (leaf 141304358969537)) (.fork (leaf 29140078370853) (leaf 140203773255855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 109411541508227)) (leaf 124808194449539)) (.fork (leaf 812149115309177476872504115208) (leaf 471966950177))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 29139004465157)) (leaf 136901614280857)) (.fork (leaf 4424129) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 53332287348821)) (leaf 110512261111943)) (.fork (leaf 641) (leaf 4522489))) (.fork (.fork (leaf 139105067229307) (leaf 96218744414255)) (.fork (leaf 55401045) (leaf 132506252353741))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 67626072694811)) (leaf 693292364427837485998026178568)) (.fork (leaf 1049843277800734667185862017064) (leaf 133))) (.fork (.fork (.fork (leaf 4456857) (leaf 53332287348761)) (leaf 4301323)) (.fork (leaf 101716973658265) (leaf 1208304440340565946931072008296)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 141304358904033)) (leaf 131407143362735)) (.fork (leaf 141303956250817) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 88521357598865) (leaf 5021748)) (.fork (leaf 54494462076) (leaf 1030033819615609698665949691936))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(incC true 27 55 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 62127843434573)) (leaf 4588031)) (.fork (leaf 647) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 51809779796) (leaf 57432909)) (leaf 4260129)) (.fork (leaf 593) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 137996964618331)) (leaf 105015105904687)) (.fork (leaf 123709085556881) (leaf 51272843340))) (.fork (.fork (leaf 57056031) (leaf 132507191861423)) (.fork (leaf 68726792233005) (leaf 138004750229731))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 1178586625400023222798062420060)) (leaf 4325661)) (.fork (leaf 35737416622125) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 4407775) (leaf 4243805)) (leaf 57269049)) (.fork (leaf 57449295) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 118211393151111)) (leaf 4555235)) (.fork (leaf 136901614297269) (leaf 43354087511))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 138001260044443)) (.fork (leaf 4497955) (leaf 1148880900271092483464258715728))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(monoC true 26 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cea5cfc64b16752e7616a8b3a97372cec01a826293f727ec59d4b99967619f41314b97920e2cea5cac61516752e4e1508b3a97231e0c59d4b8f88d62cea5c6c53916752e2e59e868b16752e2659e831316752e1e3f28b3a970b2cec26c8b3c97072cf41fe8b3a97032cec1578b3c96ff2cec4a28b3c96fb2cec120826296f72cec382826293bb277459d4b799676095459e4b7788162cea5bac0c516752dce48f8b3a96e30aec59d4b6f8f322cea5b6c65f03812dae4828613019d2da659e8b3b0c020ff426c82890e0e19925b3c611099614743708225106a04fc3e8886307ca01b25b2cb2f12ba08cc334816d1442289459a4b63864e12b25b0c87d167a2a8c2b888b894d32d545a984d30fb6242c058853d126e29a25a6c371169a073a5aec82715862d725afc82716bb22240e74b5b92162d6629e893696af22b42dc825a967f2d545a989c109a6242c29e87db016229a449b820f00f62cfc24489b714c6095a59fc61909a6242c29e80b10fb62cfa4e0cb5316aa1f6c26980b11376270412b8a5f0b892d5630c8b5383b22d465a78b51134225525a8ca311466122449085e505a21b3a5a7c9a312a92d362518750969729945368b4496930a6c58482c8968f209c2bf88890ea22d025a2c5c5136e095a5a1c153086e17ac2518b4186e22ad40e74b3f8b8a29a453589370912083c03d4b3d91a62ce259dc5df16731b941e34a6994d226dc4df825714c22482534c5c514be29a412b89b912412cde1ef8a1f0ded2cd61ef8af70ded2cce5998af914420f7a599ca0505352cc644e8b2f92ba0bc2596c65f0ab12cae33684f296530bdc2794b278f9613ca592c4c309e52c8e0b884f2964316842794b1f846a13ca58ec6f109e52c6e1eb84f2963314bc2794b17807613ca58ac92b09e52c4e31e84f2962307fc2794b0f89e61ae40cd4b0d89e60e640cd4b0b89e6019c0cd4b0989e623240cd4b0789e617440cd4b0589e609940cd4b0389e61ccc0cd4b0189e6106c0cd4aff89e6035c0cd4afd89e6202c0cd4afb89e613dc0cd4af989e6067c0cd4af789e60cc40cd4af589e60fd43984af389e602d43984af189e6243c3984aef89e6186c3984aed8aa2173a575c1ed0b9d2ba635685ce95cf0e242e74ae580a2173a571c94d0b9d2b86398865709e52b7e39882e909e52b7639887bf09e52b6e39884ab09e52b660e8873095af01043984ad5925e1cc2569c6430e612b461658730959f1eac3984acd892a1cc2565c73b0e612b262118730958f1a643984ac58e62171c20c4ac38e62096420c4ac18e621c8420c4abf8e62103420c4abd8e62032420c4abb8e62248c20c4ab98e6218bc20c4ab78e620af420c4ab58e621e6c20c4ab389e606d406a4ab189e60d0406a4aaf89e6006406a4aad89e6260c06a4aab8e621cdc1964aa98e62107c1964aa78e62036c1964aa58e6220441964aa391da173a550c0d50bfe13ca54fc0d5050e13ca54ec0d50ec613ca54dc0d5088a13ca54cc36d0b9d2a5e2e7803904c52a562e7863b04c52a4e2e782c304c52a462e781fd04c52a3e2e786b704c52a362e7806504c52a2e196809d0e612a261d780d4950f01fc06a4a858bd20352541c34901a92a064c580d494ff1a4406a4a7d8636035253dc7f101a929e620380d494ef0354060880694eb0354314880694e7035415b880694e303543ca880694df0354241880694db0354092880694d70354434880694d303542a9880694cf03540f7880694cb0354357880694c703541c5880694c30354029880694bf03544a7880694bb035439e832c94b70354212832c94b3035406e832c94af035440b832c94ab19fc2e74a538606173a528c7d90b9d293e19684d101a9293619685af01a9292e073832c9493207c1964a478a120cb2522c1b70659290e1a1832c9483006c1964a3f930a0cb251ec68d065928ee18b832c94731fa41964a37865a01340004a35865a251c0004a33865a19440004a31865a0b840004a2f833626642794a2d83361a742794a2b833613bc2794a29833622fc2794a27833609742794a2583361ca42794a238336249c2794a21833618d42794a1f83361e842794a1d83361ecc20c4a1b8336054420c4a198336221c20c4a17877e098a50ac08b04c5284e2fb826294231d741314a0f883203dc0cd4a0d883220c40cd4a0b8832145c0cd4a09883204ac3984a078832155c3984a05883219743984a0388321b8c3984a018336217c40349ff8336151c40349fd8336078c40349fb92e2098a4fcc15904c527de446826293eb161413149f38432098a4f8c6db04c527be1dc826293db238413149eb8be2098a4f4c27f04c5279e3ac826293cb098c03485ce93c7098c27c85ce93c3098c0d085ce93bf098c00385ce93bb0fbc13149db89ba201a4ecc187100d275e458880693ab1c6440349d38802201a4e8c385100d273e4a48806939b194c40349cb85c6201a4e4c807011203524e3c80711ca03524e2c5f5100d270e403851501a92706403835501a926fe403802501a926f6403896501a926ee40382f901a926e640387cd01a926de40384c701a926d64038485000126ce403886b000126c613182cd0b9d26be0a28262935b21ec13149ab8ade098a4d4c3a104c5269e00085db100d2696000852b0659268e00083970659268600080630659267e00088c70659) (q (ReplayFast.packedGroup 6 0x64c45d86cd016e061438f8c6904ad31ee3168bb30e7227a44f789f70e8a0c843bc8b390ed208342cd82fb1911326657f88130dc220d43e880a9186a30cc5a48a0918e228dc13585330d8a081c06f88bd019615744ac86e7045a11344e08c9915fe204c37088350fa202a451b826b0a661b1406f88bd019615744ac86e7089a2cfc0748821165a134c4858b5116a62704619822d186a081c20b806116b61844265851d044a03ec1f28b49141231ec57f8813146e09ac29986c501be22f4065855d12b21b9c2268c29186608b44db85c51376158457f881317b630d45a48a0914d6122451a8a370bca2b1c1358579132614cc15986c5040e1a6c18f80df117a032c2ae89590dce1134269890b16a231d43a289eb13ce27a431683210e7231b40b18bcd0fed31d659c885518ea27c44fc89f506421de439c815702c62f342734c7592aa2dcc5bd89af0ac20184316844b18da294c3fd857718e931ee12b8a63091228d42f28ac70af2264c159869b0a1a0ca418f81dd18f6134c5a98257167e03a44108b2d1852297c2e284d312162d440fd86b517e226b45ed89f113f227d419087790e722ec42cd8ae502ae2f3463288030b86127c4408bf70e1a01b438f84b1007e23745b889d50c1d31ee3168a5118f61c7c63980b70e7227a44f789f70e8a0c843bc8b390ed2083463e8854993314dc5188a351672122456387450bca264c2bc82b30652279c4f589e9064218b439c8bb1041a2f3463f4c9798022f6c4f689e706421de45e681570b85325608f80b7168931665298a33146206b40c68c8b117618cc62c4c5d97b62bfc62e85c514f226dc63d4c9396f62dc45b64c919766300c274806f00da00a43e7832113e61de2647c9ad16f615dc366806d0e3e13a45b88b6c991b294c5198a31035a063464588bb0ff6303415f848d0c660834366803f00da1de4190871f11ba0f7427488e89917047c05b8a78991321540cb8c8794a618cc642c32f18d6064a641cc6110b532065e9880298b7300408f8c5a98ff166c4014c7d8c66064a639cb7114a226b45bd8b5b0c22132c28e82250dc220d43e883e518e631dc5d6813f00162db2639c9ad141e282c3b488bb0ff630342378c730af931ee5288bdb17520a9c63b81bd182e01dc629813e98f3215459c4c7797b629541d381bc98eb2db4639c4e900d931c657f88130dc220d43e880a914d2113437389590aba032c45e80df0d8a14cc51b826a98df116c4244c6d83be11e438f8c6998d200fa635c8af035931a65b789af13f6271c48a807d03cd319e5078a0b0daa108410949df96e627ac3a28b3910aa277c4d789fb138e158403080fd03ce1d345b64c65981a040449e85bf0405318e61c84f098c30c9c4ce4c5f8ee2243262ec739179e316e0b187f698b327b43bc4c5784e21c2262ac3510799314e5078a0b001626b436a4c518fee12fc54c4c4f8a6e2ce261ec4a7187931364578334989724343b889949893136c2804c4795da076a622c7451671310e3b881ca9883189c61fc327001d30f62e18c3b867611dc0044c39933a0c9c4c74b5b986a0e7c1b98a3704d526e64db89b90b8a24843408b5a986f242c29e4c3598660f2c33081f5124a172c0d788bd019615744ac86e70a06204c5aa8b4b1852113451a818e96ab2d4c269844d146a063a619cc33107606045aa4c33946a063a5a4cb4918661cc40f58418986730cc2798481033530ce20c85f903352d265a48c3308320a0c0cd4c3389e61e440cd4b498e62153420c4b4396862d2459983f903c22d0c6188c2b18652d265028a2b169130ce0ea80a90fa220d437089510f2e22dc5018a2114560b2457e83df0b3a115c4bd891306fe2d1c271862b071a163422186750df6044c1358abb15860dc40e7888901dd30c65128a2b0dee2c141644b338d0a115c5028a2516ca0a441b58b33053616745808b4c985f0f7c14d8b2f05220daa5a6cc2b0ded2d0e0ea80a90fa220d43708951123a138c5018b43063a10241c6858d088619d437d811304d62aec5618b4c985b115c2ce83de985725743344b2f965e05b2598cb31013d30a63ed8b5496a702c45a94b5190ae2d4259cc2291671309e04b88f0984b18041444c238eca1122610c0ff106d307e29181c6983b0d8c0194c1b92de19ea60cc3010fad305e267817c982b229c2d64c13847e1bfa608c3eb015d303e4828612981b0a7c3c04c0b88d2045a604c3750085301e4998646980b0b3c3d64c038936051a600c87d0ae12ffe10486ca97fb0e9403a4bfb81c620725fcc50503652fde19f801497eb26043444bf386221f8a5f8c8ad0b712fbe1248714967b135459e4bed83062cf25f5c8a916792fa62d98b3c97cf091459e4be58e162cf25f1c65f0ad12f8632f820097bf197c35e4bdd8cbe0e725edcb3d078a173a5eccb3d0126173a551caa316792f5e28f8b3c97ab070c59e4bd386be2cf25e8c02f16792f3e4b58b3c979b19dc59e4bcb85fe2cf25e4c7d516792f1e2668b3c978b05ec59e4bc384de2cf259dcb3d0e822cea5e0cb3d01c22cea5dfcb3d03622cea5decb3d067a2cea5ddcb3d00222cea5dccb3d12fa2cea5dbcb3d0d0e2cea5dacb3d061a2cea5d9cb3d0dd6173a5d8cb3d07a6173a5d7c65f00e12eb64678b3c9757175c59e4ba984da2cf25d3c65f12e52e963538b3a97470de459d4ba19272) (ReplayFast.packedGroup 6 0x20d2669c6750df5330e661859299a30e34667c58d08852d7e5af87f3007d333611d806c96630dac59880a4999722bc3c34cc98b1a2254221813f0cea331411d826900d9331e26d8658998b24b459d863e9697242c269844d084e0c94392879d072212d414683050d02225c3818b4b1987017440981310e7e13b42084cc1882204c402e4cbf86a2055265ecc33103213b42cd841106423226098822d00ba3222555ca5d15562ac457981a2997703bc45b4cb9936e29bc53b85c5102630a406f844d196f22f465ac6e7019615744ac4cb38ea2138a599c1e116660fe2658c15506a20c7a657c9b714de29dc2e28ca1102531ce037894b18e61b02656c37f16661c3a655cadd068d32a60778ca786fe2222652c5cb194724940fa8661079630ca650cc29089a1b9c4ac855d019622f406f86c50a6628dc1354c9f827e01b444a83e5193b20d43e84c9b89b60672639c7710569312e5298ab3155a312a632c9f713de1de4638832098eb0c9c42d4c9388ee0472643c9e913ee27bc3a2877906422ce411c8bb110aa321c6494c7d94a631f2625c6330a82312c0c94a6b93da279c3bc8239064126ee5d881969927065c1904c8b95fe2c1c1ef86f718561672637c6c7025a042a62eca9d044e31de40981a70e7e1ff24e8ca2d07352ba629b898910a932462788a3d04bd318e190859b09e1325e5518b4914120ca44ce82b307fe158c4c78b1109661fda63dca530ff6064c123848d18f531665e689e7064131a640c84ed082204c402e8593051a0c14485870309a61a042268b4b14e31b9c409895901be157445e80ca98a33004551899506762464126852d00123142534c9a1103213b4208813100ba164c1468a69134626841828a6514da29c453a892109121794634857894d3204c06f88bd019615744ac86e7089a29a42bc85e5187b28c42444c69926e26e4646c53d0e06095a596c4d318522d4c5a54b3f845a322644b8959089a15742698c2901962d4c45e8b4b1383037c4094c718ed208342cd8a5317660bec3198c85032d31ee38f8c7b00d930fe61f899c9933254437088350fa202a461a8c33140a2d2414d8a2514422ccc489870f12f6115c1ea859d07be2bdc57f86f710261f1c64c8ac3158a09ac0c7853318e21b1410380df117a032c2ae89590dce08b422689c1146212242f2857919122b140c78aff10261b8441a87d101522b0c13585330d8a037c45e80cb0aba2564373844d167e03a44108b2d09a6242c5a88b53185230cc116841700c22d6c1f28c8d18d230045ed86e1106a2d6c30882fd0fa20f945078a0b187a2bfc4f5862d192a1da462c88af066a325a61ec6bf135a13a463d89eb0afa1c7c3168c0d079e2f3c64a8769191e172461e803e98d301b44f5862d192a15dc64b898f07fe26744f38c68991b2b140c78aff10261b8441a87d101522b0c13585330d8a037c45e80cb0aba2564373844d167e03a44108b2d16f6134c4858b5116a630a4619822d186a081c20b80d30ac207ec0308b5b0c22132c28e822507ca283c5058745167214dc42a89ad15da32346318ac5031e2bfc40986e1106a1f440548ac304d614cc36280df117a032c2ae89590dce113459f80e910422cb44d68b7b186608b40308b5b07ca2dc463d8b6d00da300c14b89f113f20c843bc8179026a127c64888af15d1318e38f8c6313a226b45bd814d18ee2fb409f800b16ee2db263bc9ad16f63244457810b13be04fc0058b7716d92746036822f09d212845b68b7913a2095c4f889f90c3a31dc1908779104a055c11c84051232150c1bd4c8d935a256c6008a3314622dec4cf8aff0c5a32543b48c8f14a632343fd88af0d362654007832f066a0acc48c83ff0e921c74412862718ba1c7c5b88c7b00da0a5c246842f17e631a45c98b6d0ee6300c60a81e899131ce44fa862d13d227bc4fb874506421de459c895b0ed22ec410682391911318e60b83a7085a095c01f89fb16e61b440f349df982209a44318bab02792ba605f86a899230cbc4f88c6986422ec45e6817904bd31ee5b889ad16f613a45b64c99900a105c069856100c22bfc4098b5b0c22132c28e8951044a1b8441a87d107ca02a461a8c33146a063c6388c99157609ac29986c5040e037c45e80cb0aba2564373822d089a134c4e08b3f1852242c5a980e916a220845968a31091217942bc8c7b18d2324459f80e910422cb42698b5315d22ecc4ef8c0d13e227e419087790b362f340ab82fb05ae320c27849df9442277c5fb8c0117662f6c4f889f906421de42cd8bcd02ae0bec63185c293bf26a45f88beb15d22ecc35a8bdb096227ac4f889f90e8a0c843bc8b390b362f340ab82fb0a6e13c44ef86a104ae24641d38c6e9923215459c89eb0e8931a64fa873898f718b463d8c69031e2bfc40987d101522aec13585330d8a037c45e80cb0aba2564373844d1852134c5a98c95167e03a44108b2d12162d44619822d17d62ba45ad861105fa0f945078a0b1406325c34a8009066a246412688af0d820cec3b48c590d7e26b464785c9181a32442be4c698e8a31e45298c01146628c45f58ae915fe280c3a28b390ed214dc4d68c8d115e0cd443b88f918d22fac5748bb317b628845068a0b140630341d586330af601bc3bc8849183a309c13c4c6998d21a6c4ca82b312321c744128c8b18ba1c7c6488c9298d3))) (q (ReplayFast.packedGroup 6 0x14cc3628ac5031e25545348c6916a2204c6508c89186a34f44db85c518b22b140c7895516f626ac5b98c89186a34f44fa89eb13e227e45b687390e8a0c843bc8b39179a14dc42a8d8916c131663168c5913d227bc65e8059031631aa62cc9b70b8a1ce464a87c3160a2bdc0c5895b18d631644f38a6b192e0c845d88c629933095c64c8a5f0b8a1da46478d71141a30ec6bf4c8f8ed2256c0c58bf10e8a2ce429b8855191e321c39c84b318f6362c46d4c998c5a27d439c8d87131e0ffc4ce89f113f20c843bc8bb1179a08e46484cb9994e299c65c8256994f34045ad861109961474048865b14562ccc3a882c9057222dc3f980ef1932329a6c3c62d13ea2f646c34d858012093419d8d849b1732fc34d4c6d88ee0cea635c44b0e8a236c59c864d18d631b26c4c4e9026a01b2504cc8b10262d6c30884cb0a3a024432d8b49186a28ac5128a0916661d4451b826b1a022544370883501f61f4417e80a907ca14cc362820701be22f4065855d12b21b9c6198d811b12297c5338bd905920ae445b87f301de22241bf8cad193212f461580610e5e1bdc51a818f158e32846348955132617145a88a6905661a6c18f8d850c5a27d46c387389b1328dc1358c8b10262d6c30884cb0a3a024432d8a2b144a2ccc3a884e304ae26dc65782c9123a0ae44a888b70fe61b84077883511121f4417e837f195a02a41f28c990a6612f461586c500c2158437b80df117a032c2ae89590dce30cc4aa8d8904d614cc3628c35040e362c51a8c3504d614cc10386c5169228240c78ac71a2629a44c982b30d360ca46368b390e8a35644f389e90d7e0c8465e8739191e2ec462c88029b172d245048a35031e2b1c534800d0c5a24644fa89eb13e227e4252873906421de43e183c90b36094446d4d898b8a30a42268a35031d361e4f889f906421de42598bcd010e139a6c2cbf10ed228343a28b390a6e21546478c7d18f61de44fb8738941b29445f88d7111761fec6068c8f0d7e283433180ab0405360e4fb89f30e7235a45e683209a0328145a4829b14562884599875109c61e5c48e88b7059230c40778afd185622241ef859d1a0136065a984d3089a28d40c74d7f93d21ce462c8d6898db112c5f8853710aa31b46478a530ff535f661f88029af71ec46404d79882a2efc4604caf940a2d2414d8a2514422bf458283df0dee30ac2ce845712f6244c1bf888901de22dc3cb89510dc220d43e880a9195d35de5fd87b1054e32a262bc7730ba60432506ca0f141a0afc331803f18ae080a6bacc2115ce0944043893c9ae73084573825111be24f26b8c0b713d21ce2654cbb1100630fc5ab4d598e8a279c4f589ed13d20c8431687790e722b9c3198bcd1ab12d865b0877898f31d1463c4b6195ce35626abc9e70e8a27c44f789f31672016431687390ef221546368ae7010e09443198d5716c1322e5ad861109961474048865b140a2d2414d8a2b144a288453b8c8b0592115c15c897b116e244c6544b4194062d026b7c8790e7135b611986069ad705e43e288c29ad32a8c2e181290fed359e1598993158d35965f9877a9ac7059447a4d6198022a8c3fb836909cd357e193880098eb31d44004d5d86a20b626adc1631a6535666008aa30966021c12884e71aaf24f46aacc930011354e2268c290b8931be6378bc29aa32d8c4c74d4f805217544a54d4d82c634cc4c783ff133a166c6404d1d82f2347266ec41119ba0c826a5c73f0cea15b437d81129a930d440564d479756218c2fe4d4586d608cc1484d4390c633225d1cba31335340622b8d0106fd2cde22b83d50b3a1f1c59b4d4190ba1e344754d3f8dc203ea69ec2070a6628dc1354b47968e138a69dc82709c534e664584569a6f14dc6224d33954634ca69acadd15c21602699cc010a8a1fda698c32117620bec6318c830091345602f8d1498e717546394d2f9822266a696c97b017134ae26d81a49a2b2ec42df85191a2a01225aecb5d09c534a661186e89a4f16343b082029a4b204c39f84ec965f02941ef8b2f0c0d348e02d836912ad31ce5f3867318e534863638bc29a3f16342218675047601b405489690d7e1f4441a8895199204fc298826907fe02cc68b4d1d852e013a68dc4570dee34663e383d49a2f11d454b811a994b140c6524ca3832a328a66bccd7003930ce1168c3299ab33542f54b339666128a5a1cb3316853456641825e9a272d4463486c50a6628dc1354cfd99fa2112688c91312f60a6a644cc890d8a14cc51b826a9a07340c4a54d0f84d614cc3624d0d95de2bcc1634d0b864e14c2684cbd3115617f44018d078f82341623b80029a07100c64d88c29a0325ec4894cff8fa20f9267ec6f70f8e1bb267dc0bf19f304b41974cf797562cf404782c7126233d66078aaa991330cc40c84ed08223222679c42b0b1e075a678c3270c4d2cd622b83d50b3a1f1c59a4cef927e08540e74c73976631ca526c32711c52e9e5268ba699db1c3c3bc4ceb850a1df401685a899d30a343404ce7827e01b4257823b088619d2666c67519992cfe619881909da1044098805d18d22d4459f871e99cb093448d4caf995e28d40c749c1938222f2671cbdb10912cfe6408b3f064132065d88c8099c320b41c78cdf86a20a0266ec13100ba225a66dcc130211336648e895099af09f466acb3302a5332605487d11992) (q (ReplayFast.packedGroup 6 0x1a4a535c5331a61363661582c90d2632dc31586c5071a3634562858d031e110c33a823b00da29ac61e8579146e26e41354a6b8aee2ba2675cc3d19d629ac5968c4f0e8a27a45b881fb18ae30544d1803f1b022ba42bc8ac5031e2d0c5398aad155e2ac464a8921126e14f4645828d0b260174098841109da28dc39f826b0ada126451f8a3b0226362c39c86fb00da19d41ae84430d7e163443685551a4633842494b4396e207ec62b8c15189e1d144f48d8115d22b144e182c9146e2d0c2b68c3d031e15e44d18a33124224dc29e8b4b14d21b14135853318560c74204838d0b1a110c33a823b00da127c4f38320937332544dc828d1856164c3498d4a94d329a451a818e9b0300fc6278745136e360469e89c314ce0b244db8d8f007e0fdc5288bf1057e28346b88771132a1da445d4d71989e00fc1fb82bf0e8e35c45288d7f0a821ea46018aa50c8215dc5ef4a0d989e0fdc15f87471ae230045288a6517b2298c5338bf102361a945548adf18122bb45068771104a062443981bd0e362ef404c88bb067611dc0048d6916922c426c7c6bf1b1e36241f28969088616341c6840918560c726c7c57700d934f639c8ca51a7a270c53382c90aee01b411d8675088616341c6840918560c726c0c2571b02363c5358d130e7206142bb806d16722ab45578ab31b1a31ec11d895706ba156c35f847714a60fc401e811b0a822a9460187a917bd2ce62bb806d13860b2459c823b0cea110c2c6838d081230ac18e4b398a662ce26c7c6c5103213b4208813100ba225c10689e7064136362998a3704d535664c78b61864e1bf2689cca5138634f4689823b0cea110c2c6838d1b1621e465b8b610591344e2bb806c9b17325c4528113167131ee535846f057e01b435f835d0475321e24988350d621b826bfcaa514a22f645318a6717e21d1456f8c09068a28343b88825031206f438d8bbd1782026462888ba941b302456f8aa9180229445ec8a6314ce2fc43a289950d2a22ec21d80990fee1c6c5de868f037a13f413d4d71980229445ec8bf10e8a2434121877109fa265434a827b117606f421d8bbd0fed323e5bd89ad00162db2631c0eb01e60432574c1fb16e218b428588fd13aa1ad40308b7b0c5a26a45b684b113d62ba261ec5e5187a26844aa4d638e4a1e741c88d62992f00b4535c28502c231ae0f88b2d818630ac18e4ca5946a063c0d788bd019615744ac86e7194a11345964b6198562d0618e8408996f325465b8b54992b29dc4094d5785b602046ab850f192a0ec45a04c598cb632660488d838a3a30c62658d858c22362651a8d88997b33ac0a14c958696355e2e081270cb6024428e84cb0c2228d46c4c18f1b120e7c0d788bd019615744ac86e7089a34c45968ca506e60e7a6c4c373146e09aa596cb2d102534c651b826a99d72ce4615831d018607c40b08cea96cb2d94148836b1692281414d4b39958609aa632cc010b852aee605852495872b0c55d8c34995b1da42cd8d7c985710dc66a8b33168135f65fd8bb117e235f43fd4ca78bb20c925a9cb5304ad2d165fa8222967f28dc13585330d8a2fd451a818f19122cfc44083209853360451a818f089a134c614890b0b8a2d444db871f0c3a095a5aaca35031e29bc533844d16aa30a45a24ca381be328a555cc0f101a2aaa657c9c703cd361e5568ab30f0931a636f8bbd11d5352e315805d071a04c42c684110886352c2764ca1926e15e255ecbfd0ae52b165628abd186b280c1b88c35039d28263cb895099731b8441a4b3196620a6a64ec0a90dc23272622c45f1706183a6bdcbfb1af52ba65748c449a0314cc1034c8b860a29bc533890b0e061a045a24cc19982164a5adcc07129628fc2a54b59954630043fb4b4f9546300408f88b8937329cc5378a67060a26e412b8b4f0e062d644904cb781be32da61acb330ea228945158c3516b61844265851d0122196c64588131a022544370883501f61f4417e80a907ca32e45048abb157a09ac0c785331a7a32243628ca101be31a44aa88bd16a229a4065855d12b21b9c6c08d871972282455e818f1916204c68089510dc220d43e880a9157609ac29986c501be22f4065855d12b21b9c6c0895514d231a45a88ca1191230d469e8bb316b60f9430884cb0a3a024432d8a2b144a2ccc3a889b7195e17141648ca7057212f461588b70fe601842b086f701de22246568c65157a063c4aa8b7b13562dcc6448c351a7a27d44f589f113f22db439c874506421de459c8bcd15c6094429b88551b1234c2632c62d18ca355c4f38d3698cb319464a8c01064208345e68d69131e0ffc4ce8cbd1005319663287389b0f095c53382c9194e0ae425e8c2b116e1fcc030872f0dee03bc4448cad1b0e297c2e28bd91b0a30c46008c951b061de42598087117130c639c8bf118c9361e31689f50e72361c4c783ff133a2ecc4f889f906421de45e682fb192131964f48c6518f132e668089510dc220d43e880a91916204c5618ac504d6063c29986c501be22f4065855d12b21b9c6c08cb9158a063c6458813158609ac68089510dc220d43e880a90a661b1406f88bd019615744ac86e71b0225545348c6916a232846448c351a7a2d6c1f2861105fa132c07d851d0122196c5128b330ea212f461580610ac21cbc61886f7057222dc3f980ef111232b464c8ac304d6) (ReplayFast.packedGroup 6 0x2e665cc8c010d65303e6078ab109f53a966008aa309cd3a8e6008aa3117132ae5ff8a9d03e5307e60f8caa9d432ec45fd880293772fec4dd4c9197f62ec46484b4397f62ec412f4bdf97f62ec42784c7d97e231f24dacc17155a082a604cc17155a052a554caa918122acc38d4ba795523024559824e94af2de43b886c314ad26c64d8877106ca2e9a5b5c9b516d52a966018aa517bd2f8e6018aa517c52f766018aa517b92f866018aa517c1281e503812d10ee2d0a74fca0708ee15ac5a14e9d940e1dc43608b42997b281c0a08b429947204c65181a6994f204c65e8ca698670c8461980cb0ab933a60c78ce90b89354e6a9818e9ac7358c0c74e9b831e0a341824e99831e11342694e97834e20643fe4e9584ae1c7c2d8847096a3095c38f870316a134b614d8d2d0ef1355e14d87791aae0c2c30f4d459a8a0a6a749c29b06160aa25a0c371007e1d443f94cd586e20b2466a8b40994b0dc401f8cd50d2532ce6598370997732ec1b84c998592124c64c891d00a9335e164803f19ae1022618c2c9086e2d0266cccd90591316662c82b90591360e6c18225027d34fe1018d3f1861325e135806d192e22940894d0184d61ce46808ca499a709ac669811299fb33f41ef4d19814a1bdc68c876c9adb35b40524e918d62124a747c6bf12d202a26c2cd8505fa1afa67fc06d19fe3622746c889039d2cce59981ce9d1700fc21b86929d1300fc41387f296db1b4c21c8b6c9d0f157c0788b6c9d0b157c11b4b11825a1e945884ac7825a13fc5634d21825a348254cc12d08b22a62741c12d0c453a0609685aa9cff11dc0d58ac69cfb11dc0838a989cf711dc4cb4e7988ee1fb273bc477007939d623b82dc9ce711dc1f84e71864e0a740884e6f864e0ce456349a5864e178c4d24e6d864e0882735c3270fcd39a619387349ccf031c0ba4e6591de12a2731c4fd0ede2a6253cc4fd09c229e2730c4fd128129ae1a8802114d5397e1a88563162139761a88463022137461a882d91ba1396e1a88749134939661a884ba9caf0d440dd4e5586a205fa729c35101b139461a888b29c9f0d443384e4d86a2121a725c35107c5322e306831919152716306821b1389392630680369c8f183447b4e458c1a0c1a721c60d0e553906306849c970f159400b8b869c7f15942c489c4995f15944328cae9c7b15944148b6c9c7715944bf4e398e3e0fb42384ca18e3e242c5a84c3d924218b46508c3c9c6f1dc44398b109c6b1dc40068ac697871dc44688bc29c671dc42968a989c631dc41298a789c5f1dc43d74e2d8ee21072715c771031138a63b8864093a31a8c4e84e27930e322a712c8711915388e0918cae9c4311fc6574e1f8ac232ba70ec8911389386e0ae89c49c3314445b64e1780c22db270ac43f14d5384e09d8b109c230b145884e0f891e2c42706c0a70221382e40a8ac69c130e8c5e14e07908e2a62702c37d1ba1380e0c68a789c0322d453c4dff80f226926fec275134937ee3f089129bf324fc36b4df7837e22da6fac7d1015137ce21383249be320642764c3392b230ca6f7cbf10f1e189c15983ff0e3a003c275847907ee29e2637cc1118de04f268acbfb1a29353e6038d4e9a832fd46a04c73980e281c5758c7298af2fd462b4d4797ea351a5d1cc11174537b660a87169bd7308449e4de998420dea605cc0b089d379e605876a9bcb302c41e4de397ea23f26f0cc150495377e60e84409bbb2fc42754ddb97e222ea6eccbf10b91375e5f887fa93cb27944334dd5983a17ea6e9cbf706ed37464e487b89b9f304c0114dcd97fa214a6e5cbfd0a6937265fa87729b8f30442484dc597b206f26e1cc250e593706608813c9b7f2fd41e14dbd97ea023a6ddcc1b12ad36e6609882c9b6f304c07a4db5980e0e1a6d9cc07129536c660381e89b5f301c0274dad97ea17f26d5cc070a9526964d2842e95172a2c05d4da997fa05226d3cc270779369661285cc9b4730940684da197ee25e26cfcbf70fbd36765fb83089b3730542dd4d99983625b26cbcbf5021936565fa82949b27306c0e24d919836148263dcc1b06c12ce6603808c9a27301c4744d7f980e087a6b8cb8b0fb9283660583f29b1f309c1c04d3d984e012a6a5cc2710c12d2e60d867899c3306c0184d23980e162a6c5ca070ff1322e4e487ea992b2fc42584a73981a1ffa5a1cbb300dd360660386a8965b308402449b997e2064a535ca2f12c135765568c1710fd356e4e48497179e0f240b185451ab61ee46ae831e98cb2a8c6324b9b955e30643804caf93f632ba699cbcf1a6535a66008d6899032fec6404d0d98223432662cc11198935e66128d78975f2fd46344a5794ae2eba5b6cb7b16d927465cd89d0988b2fd46224c2b982220245c284f498b72a8c62d4c89979e356a627cc4f1912035417284f2991332240cd83c109e53226403835701a9313e6278c89100e009c06a4c8983361b742794c4f81aa19542794a6995462f3c6324ae998420b5a6c6c13f112a20d2675cc1d0ebd323e5fe877e9a632ff42334cb7996e1b142998d3098ff2ec45fd820d18fd318e4e181fb00c22dc46318c8f18ae1f243aa8ceb1b1a2ba45348d89189e1d146448c2b0d25322648e89510dc220d43e880a907ca3224036864913ce0c82534cac5031d2ba65748a690d8a29ac05487d1106a1b844a8891d1856)))) (q (q (ReplayFast.packedGroup 6 0x3ec25feccdd0b362cfa787cbab179e2a8c5d8859b11023ecc3508329193631846828cbf1a92396448b898f0f823c3c6b08ea517fa2f0c59e8be9146e352c11c84050b0229045228dbd1cba056c5784fc3979e089c3228b591f8335445a24fbf8c3a29545d48bcf15462ec42cd8fb30d4231846828fa11b16263c57a83a71ad2383a7dec9eb1a6d3ae65bf8eb895eb2bbc57a8e089ef32b9c7bc4fbb821e08ac72d4dfb9bf63e5a7dccc371f6f37ec74c4fb59102166c6404fb3910232027d8ca711aa53ebe4e08c329f5b0c8c70b4fa195c22b6c7194f9d9f423e727d5c9351d8d35d66ba8cec9f532eac0f28dac9f4f33d46e34fa5864638f27d1ca0316813e864f58d369f3f0bbc6474d4d910235327b6c881092e166c7b68bae9f3b343c5368f93138232d47ce8d0f14da27046c28a531a6e077c7ca89e718653e766508a351d312d06744857f1d1a2ad45a04f9b852e396a7ccca351dad3e5e5a98a351d313e563668bd319593e4e5368d0f1dd230dc4e08cb5146a3a62774cee918793e465388ed49b0b18ac1c68ccf1b0a3a3c65c8cb719b23b5465a8f8f1a1e3b4453289c09f1f29b468789c09abb011459d8bab1aba3ada7c6c3a71b153b7e0058ede9f1716fc6934f898eee3e1e50a8b7c9f0b0aac70f4f838c06322461d8dda974b28545d24cc7998e351a7b4cbc51ed13e066368eb49eff02146cb4f7d96e613a4710cb6d1c413dee6c586a09ef304d428c8ae89eef17b44508d989d633ac45344f75840a35fa7b9c44716953dc661f8ea09edf3a146ca4f6d9a0e32027b5cbbd1b153da61138b589ecf35142f78583143d3d963a18b4c9e97333c7a58df49ec731b46eb4f6196c63b4a7afcdd1063d27466e2845c9d6331347584b9d84e2364a50bc621142e258c5ce89d09ebb31242454f51935e3d427accf591a893d6e6958dc5177a31927acc3b7094e287a7abcbcd18c93d564f38cdc9ea7021c0ab82df1ad932766f98ca70ada29dc64e4da19ac2368278bcae71e2d3d465ba87131c3d3d3e23d8d2e9e9b27fc4fe8d929e871ad40fd8f429e97349c2298ccc9e932dbc79a4cfb99f636026accd591b953d1e5b88f45935a3c9a7a1cf3b13aa31127a0c11f1da13cfe6de8b3b1b453cf62628353105e3b3279dc9e11929287e50f8c2e9e7333a44db8efa9adb2cbc6b68a1f943e2d3279bcd4b1d493cd64d789151c3d3cce5a68c2c9e63337c1b74c9d99b232740ea4f2f80163b7a796ce9b1a4a3302795cb3319653ca613886ab14193c9e2748e1695172dfc5454f259b1626546eb4d7797622f6452987b1054e362c6b28d77132a39f43778dd69d3f2bac0358e9e9e472e4c4ee4f2189663a9278fc89b17bd3c765158a0316662ad466a4f1b94de29b472f4c759b4631d45744f19946a3a646a98ca114be235c5a94f178b7e37aa78ac20d110238e461e4f1399fe32e43158cd9071a32dc788cccf19993c3e4e08e97153a2a7c7768645191d3c365328a6d1e1733a45a94c9f8a0e21b41348db1198a1dd467a4ce79d32354c52f8b5298d731ac0d4869719cd36266c4800b09d2327a5b3cb671b113c26567813711f63ab2783c59b17a622047508d0716893b5e74d8ed69e0b3bf46404f0399fa3a4a780ccb91a7e043c67f4c7b8bba31ea77fcb8f1b2d3bf672d83289df73a6c6464ef9999e37d47478ef71dbe363277bcccf1bea3a3c0058d8c9dc73a6c7714ef597aa3242779ca6d1de32994777cd531d3226dc5a94eed9be2330474d8a6d14ca3b8e5a88ee319413bae5ea8c7e9dd3268c4aa4ee7987a268c4aa4ee59be2330474d8a6d14ca30dc6468ee3936e33a262cca0918b232e46fa8cb69dc3213c5be4ba5974a2df276fc9ad16ee385a76ec713135e0eb259bc4bd166d3b6e5998e8a9bf7270465a4c0f98f2011c69b4af395e6303a514c7751b712cd659a8a29144e288c6fd8d1115f22c0467e4ed9967a01ac2838dc09daf32845a88a5f19d13b564e18ed5137a297c5a98a351d313b5651a8d529da72ea46d64a37946e28d471a4ecb9a8a3b2c6174ed1937a2d4c62789c3146e28d46698ce90ada330a764c9c3189e32846748a371982334c7644ecf944e288c766cd6d165e3b2e57b8b4c9d833b046744c3d946630f2764c56d1a4935de5d48a55190235dc350857b1b153b1e5e68ea09d8b2f3411882271d873a8461c8b589d833a6c52f8c8c966b289c51184bd166933de6088bf519ed340e6038bb11a0534265fd8bb11a1132a65fd8ca89d7f308468a4d4d97f62f346a64c7197e22fec6384d7797a635da68ec49f180e3472625cbf115ce312a671ca2d025a23e46714d7195de04b41b38d709b8b271c27e827b1b892a2e57a835107f62a2a75eca2d0ee2116c6714ebb95de1dc43418d709d732bd43b887111515362e4e38771104a37125becb7d0332362a75bca2d0142338a75aca2d0c12338a4f2cadb0f262792759caf50b6e2a2a758c9c70e9e3712757c9c701da37126b2c9c7086a3712634c1df17ea1b3424b8c689ae71e7c6b94c8597f62f545298bb117e219242468833190a097a6b5cbb117f6127c6b54a5994b23592578caf118461662694caf11a513ab65788c2302d12a9e6028aa702ed27764ee8bfb0725269e4d38bef07cd3aae4fe8c1709ad3aa64fe8c17061d286e50d8c2312ed3a9e60b8aad0ae926ce5f989b3101d) (q (ReplayFast.packedGroup 6 0x1bcc6f14e899d1233727f9cff31add27866c28f9d0c56286c6fa8cb91fc2278479b8bf714a60e346678cd30ada34dc5338a6f16aa2d4c6928cc119d2208c6b78fdf13ce337279bca2b19b12786315838d199e334c50d8df519723f844f08d6f13d234da703c76905de26962bb8a5310a226926dbc38d199e334c2b68d2516aa294c7ef8cdd13ce34da526ca4d19b2270c6928cc11d8129365338cc31df527865158d851f3a294c315838d199e334c2b68a1b1bea32e469b8cd914ce29bc5568ab316122c345aa8b531a4a33043b48ce913c21da41c68ccf19a615b46928b55161a2c245828afd15662ac45578aad1546294c6fa8cb91a6e305468f834f0eaa3a446c689e719ba2ec45e6859b041a3a845268c4b195a1a84194800f131e1e2c0c28c43159e337c4dc8cc507b623646db8e0708aa12fc79b49e193c21da46928a531a6e15dc24689b9132a003c62f8c610a822bac51b895b1d8e279c66e49e19e2627844f38d3693c333745e6859b041a3a846258cad0d420ca464d8c61030a352448b800f131e26e460686631a4e278469b80ab0fea01cc1028c4507b2391464581731419278674889e10156310c5aa8cb516122c1457e8ab1155a2dc465c8a0919de2ffc62e84e51fae07ec1ec85a3166e322c5b682710d2e2d041bf8a051a2133be7528d4b16e233bc2d186f316da3e946018d8d111e33125c3ca53057e2e1c34d8dda9b73166c7f24cef9fae311463b8bf3051e372a67eca2519f937de6fb8df919de2ad465d4e818ed22d5465a8b0515fa2ac45578c7718ba0bbc5e288511d022b3c1f486950be611f46e58d611d4a36e41478a3f1896352a567cb0d16122ac45568c431c6a01ac6624e8190a20f6c1e88db91b963a041dd4d1f982a1da45298df519720e346678ccd0aee12344dc8d1f0d36265400787c919be317c6788e910a821dd45758db71b5e2b3c51b4f9d8c560e346678cd30ada286c6fa8cb91a6e3e744de89b71a4a33646608a6f19d230dc4f58ee8949b31845268ec7147e28ec6dc4f9d8c560e346678cd30ada286c6fa8d3714563e726a7c49f1a9e347451b4fcd9f7a36325b7cbcd02c62d64004859b1a0a3f927ceccb919b2299c6928cc11df627ac7744ec19d8230da5c3c1d30a763742609c53b1ebf1e247af8d609fc33e4466c8a7116a939066f88ef31dca33747208ee8943725545628d3714363f846878ef31be234dc6098bcd13ce3372609cc13170e3f8468787691de632d46f889ab16f6361452989bd18b23e745b789fb160e2a6c5508a9d17ea3f344f38d369f9b33745d8820d1c82166c7f68c7f195a3c4c74b86a10652318467c8bf7171a38cc65f8e57001e2bac2c089b91f9e2fcc6f181fb0b461bcc5b68a190d2e3f3465d4a1b93d23402744c9e71a6d304e5628d0f1fc234dc77289eb1dd139266878ee49b43210c4c78da09e5318147944e41976212345298b0b15362c3c5508a350ed2166c4dc8995001e38cc6308aeb137605e471a4b87958a3f846878f9d196e34dc4aa8b871dca37c46608f0d14ca3e5c65a862b071a333c5368ed119b231645fa8d851a6e39044f38d369c8333745e68fed1d2e39045fb850b1dd2294c1068cac9c831d9c2728b8d17ea3fb45e6859b17622dc45858b0715fe29b454d8b0f15422a747eb81fb07b23a147208e4913d63ba45298769041a31fc65686a10652326c6308cf9030a38cc7258cbf1cae245c007898f15d62b9c2c089b91d4a38d46a584df1f9e309469f8a590156304c71382710d923a2450d8fcd143a2af25c3c9e91a013fb65e6859b17622c2c54f8a6d14ca2a6c5878aa1153a3fb45e6859b153e2a740828b8710853fb67f68bcd0b362a7c54e8009170e263a7f6cda114a61da463f86a1065238cc65f8d4915d616046988ad51c6936866d08b58970f34145b08ec714763e7a7e6ca251f99286650c8a1d170d3f3e39186330cc63f3c6ff4fe19fc22b147f64f7194a612343248f7113713f965e68fe49fdb361468789c1196a3a6461b8fed1dd2294c7ea83c91a6e3fd42cd820d1afa27a46804ff59a1e270469b89e718653fce4f48d369afb047c6be4ff1935621642a08c03182e38827cdc95b1f353fbe529848d0aee1dd46ed8c41988236c27f6c9eb1a6d3fae4b38c91193632f27f0cd0f158a3f827f4c74707ee3daa7f2cfe51d8d3f9e7508fe585462f7a7b5cb5719523dac4ca4fe395ce38ca7f0cfb91fc234dc7f189e91a6d3f8e6808fe3041a279c7d74fe39bf602dc3b48d8514aa375c0078c611fc6279c69b4fe39f5e166c7634fe19dd227ac69b4c9f8706327a7efc20d179a32b27eecae71a953f6e29d89b91eba36ea6becbcd1af93bf67898f01093e3bf47634fd9909637044068dc69faf2e342728de29f7b29545d688d51b1526962468775137226940074f9d9f3a3f247de8fd71a1e2b147ea8a9d1b0a34dc7728ee714a61b343b48fd313d234027ebcfc91f7a2b146878d851fae2f3c7ec8a9d1dca3b9c529824716b21b343b48f629fb332dc69b8dfb1f7e279c7d74fd79a6e27a46804fd3848e3f4c6eb4fd5946a3ec27e9cc6d179e00245ac4fd1891a2d5a7b1cf6300113f3e56b8c1e9f9b2c2c5838aff1bf23a4c5108cfc940f2bac2ea8a069f97146c5248dae9f93343c51a8fb799423bb47db4fc7975e29246d84fc5947636fa7d8c9b71a1e) (ReplayFast.packedGroup 6 0x3ec45a98e89143630dc4f88ee90d9a35f44f78d009afb0a9c5d48d7d1f013e765e48f9c9f032f3c6b44d7d94aa002434a8c6d1b1615ec5ab4db79b6e2bdc25e8a21185935de7408e931d1228ac5bd8cd9197237d468789c1196a3a6461b89551aee297c7cb8b671dd2294c0ef8d7d14562dec66c8cb91bea077c3668a530792375c0d68c4d191227bc6804d7d9f2a30ca6bbca2b16f6336465c8df51a1e270465a8e991f622d4c52a8e8917522f6450d8c371aee29545d48a2b16f633644aa8e9313e23ba43668769054e3c9446a8edf1b0535de7d78bb117a6166c7df8b3f1a021a846828fa115ea38dc57683a71aee27d47744b6796e6286c4d68a2b16f6336465c8df51dbe385c793874d1e262d9c70f814d17ee0ea46a88d00959f0a9c3668ba91aca362c636815f1bba35d65208b449a2f291c5a24f9d8c8a2d12749c37f144a346c7494e89943628ac5bd8cd9197237d47448b071a1e270465a8e99186e25546508f9d160636dc5808af706fe28845028c2d185e12f47a38f131a2e297c1e480591f2e38ec7748a530aee12344dc869b001e06b465f8c61199635d4619859b11b626ec0c5802918693fce52388da9aeb27bc4f98d751a01345e0fd8cb91bea3a6461b895516e2343c7d88d5316a6295468b8faf0b36127c7f98ee90ed212344dc8f71132a003c5c48bcd178e33c46808ca31a9e208c2728c151b293a267408a2b16f6336465c8df51a1e270465a8e99186e32847448acf14562dec66c8cb91bea32d452f8f970792286c4aa837f144a28145a48e67169a346c6a28f471e2635f45768cb91bea25544f789f313e23b7c6808ced1dd2360c319815714a615dc4dc85e117da3e026becc330b36127c71d8ee914a612344dc8d7d001e340463089f71d512b3e5158b7b19b232e46fa8d0f138232d474c8fb116a629546a98c3712aa0dfc50d8a25140a2d247338b4d1a362bb41d38d4512523d1c7898acf14562dec66c89c1196a3a6461b89551e8e3c4c0fd86b5074e29546a98b71135a2e4c76f8e1718ae360c6018989182a2fb45d68dc108ba37145fb8fd71896378c6518c9913aa381c79d8ee8959f3ebc2cd849f159e07ec35a8b71135a142c70b8fd71312328c64a89f9178e11946768d151a7d2b3e7748769091a3dc44dc8f6b177e2e245e68bc7132a2fdc6808ca31d7a07246138b989d133a4c1bf4e8195fe399c6db4aab9b8e2aac6e04ea9937614646764e3b96e226b42f38e170e9a387a7f9c49f1e8e07ec35a8b71135a142c70b8fd7180626246518f43192a2f1c60a84651d4234fc7808c9b096e100c6d84d1794aa32e46fa89551dbe360c46a8bad13e23ba43b485771e4a02dc4f78d009b6f3a4c1bf4d85979a3242749ca05169234427ceccf314372b1450d8df5197227ec7ce8d370c560e346678e9316aa334c2b68d251b0a2f4c4f38cdc9aab35546f54cbb854e077c7684d559aaa3a926c2ce93143637d465c89fb0c560e346678cd30ada3e747f08d851a6e32ec5298db70d9a34945aa8247195a3d526dbc9e91add32ee50d8df5197227ec315838d199e334c2b68a4d19763ba2785c43107523c2a65dc9eb1a6d37e6573840516593e965d58bf503ca342250ccb09160a2bf45018a21144a3c0e7818df696f72c245828afd06fe28146888e679442289479949fb8c560e346678a7714ca29b47688cd89f3b2b144aa862b071a333c7ce8e9319a6299c53789fa9e8302dc7a04c4b9b2e232c6f149fb8ada330c7714e93943637d465c8a2b19b13fc660a8cb9071a0bd42898e911b1a24c45d58dbc9ec329543a38f609a3f166c7504d51892e32246a88bae9ec32ea47b08eae93c3334c2b64f9d8c560e346678cd30ada286c6fa8cb91fc2361469b8f9d14a627844de8d2519b22d5468f8bf711ae35bc7ef89e719b9347e3158d85143637d465c8fe11f3a27844de8cd91a3e0e346678cd30ada34943b48b55196a2c345848b0515fa2acc5568a531fe23c4c7498c1b13f62e245c78b93171a35bc66e8c7718ba166c1068c7f18960ca464d8c61122e003c4c789b91d4a30343318c271a96349c67e8bf310a231147488e67103602546cc49fb96aa2acc5588aad135627ec5298b7116f632e45048d371b2e07ec2d186f316da32bc50c8fa518061a5c05e8d8d1bf232ec5758b3d03b6090c0598c9b1a16371c5de8c7f13ce3372749cccf19a634dc7498aad15662c2458689b7199e334c2b68d251fe21da45aa8cb5160a2bf44d58a5316e236dc5c48b93171a337463b8c5d0b3608347ef8c7f189606141948c9b18c2245c007898f13723a9460686631a96349c68b8b71133e0c8c7d282e70de61aec6bf8c45040a26ca68bcd8d1a2e223c7f94d179a2e2fcc62286f31c7632bc5108ea89b6f26ac5b88d970de638ec6578fa514423aa2749c9e91add293661b8a4d137a26dc6928cd9198229bc6744cfd9a92372c1478d169bf32bf45828b091bf233f47494d179c9e352472d8dcb15b22a9a7f8c7691356294c5b8848d0aee26e434d899518be3fc468b8aeb180628dc71e8f9b0de62fcc6224d1f871a333c6698b0d16122acc5588aaf155a37d465c8c151a3e0d3c3aa8e911b1a3fcc5fb88d71b6e35ba7f9c56d1fe634945aa89ab1d022e34744876915622ab45b88bcd0b36083463f86a119f2310c5678cc507b6300c6ff8e3d17e6))) (q (q (ReplayFast.packedGroup 6 0x368664c87751a39390e5608b5e9c8f3f246878df119823aac7238bf71c862a747868ef3104634044f38cdd179a2d640048d0518fd390e7e48e471a1e3aac7218dfb14a22fdc4f38fdf1f5d390e68088231e32270465a4b6b8ed2376266dc16b178e3f9a723cd0f1be233044e18cb71d56391c7868cdb1de632d462c8a05153e2a745b88df1143626b474489e719ba08345e68b6b179a31645878aff140a3bcc65a8b0b153e2a745b88a1b135a3a246b5823d001235847d18e431d2e3f5c2d18b6d066e3c0a5b5cf1309d238f43798fd71d2e05ac763832918c235244c78e431ac23e8a66dc9e91a01391e6878eab1bf629444f48d01016e279c7ef8fae9c8705ac6478d3117e621446118c9912be10a462283d90de6390c7238f3716d6336a773cd0f1bf63b9c52880b71fbe279c7d74ee793d234027b1c7691ec63da2755c9551d563b9c6fa8cb9137a336462c8a0514313b9e75589b71aa632d44de89c71d12286c65b8fb11a1e336454e8aa1161e2a7c57f8b0b1c923b9c6f88cc11b423aac7d88e4913d63b9a6d0c9f119ba166c6d08bd3167e0ca46308cbf131e085c5f7822b1a7e04047878bf71e1633ba787cbf51a1e26bc64a89f512a6340479b8f0f1b0536862cd8aa1153a26f462c8a1b135e271c7e485e713ea34045e68bfd1b423c4c6308f7d1d42245451c8fa3042e32c46b04cc7998e11727eac10f1bcd28360878aba9b3b05343c68bae97fb2f347f28c611b4138865b989af037226247104eab94563aac6fa8cb9141233645028a18943b27d46b74a3f926228a27dbc429113e364a6a1cdf51b1a333c6a18ccc9d57286c65b8eab12aa26b47db8ee91a1e37c44e18cd9147e2a745508b0f14ca2a7c57f8b0b1de632d44f58a1d045e13a44f88cdd17a6166c7d9832918c232fc4c7821717de29045fe859b1f6634143e08c61108622045e98bf5135a3cdc71e8d8316f23c3c6de8b4503ca36725fec953192a27d45fb8cee943b32dc66c8c5914363a247898a1d12aa343c6f88ef3161e2bfc65a8b0b153e2a8454e8bf5135a2f3c5fe8bcf029a2a8454e889902023e8c69f88ab0f1a35841158009131e39d45b18217148e2eba5fec9f119ba2ff42cd8f0f1ad60ca46c18009197e3cdc5ac821712a6283250ec9f51a0128fe75589551dd23edc51f8eab13d63ba251fcd0f196e28fc63c8dfb1f7e27c47d74a3f93ea3402677cb591a0128365fb8bef192934762018daf1a3a27460148e0a9ad734146b58c91005239fa737cb590012263c6828d6b192200a47374f03944228945028f029a9f166c7d98c9b08060ca435084b71f7600ac6a74d199a1e32dc68c89f51a01277e52a8ba911aa27444ef4d199bf631e47df89f11f5d3cde4d6800b16ee38f27b0c9111ec1355e6b58b5e9ec31e347b04eab9c92343c7dc4fb79a1e37c47db8cc113862f247748eab179227ac7744eab98f227c47558cb519ba355c786850b1fda27d46804d579a1e3aac4e08cb49fdb299454e859b16e2286c4d68bcd1fda368474b8c611fae3f9c2d18f131d5313a45b649b3988a35fc6cb8205171a26ca755ca1b1a1e27c463c89c3196e2dc44d68ef31aa63e5c7d7850b0b363aac5d88a5517b233645b889ad12a6015c71e8e85180613a40058fd71e26360c651849f11aa2eb45e38ea10d4234147168c431f422bd471b8bed16cd3aae4f189f513f234047558bcd176229545ec8cd918062624274800b1e763c4c6c184651b7223545d68d3f0d42326c6308d0515ea12dc7168c431f42100c7098d4f17da3aa2755ce8716da24ec00985a31fae328c7558227179a2ec452a8bd9093e36e476286a1193631846828a7b1f42100c4c78af51c6e3a940ab8583140a355c79b8b97144a3462755cf13045e3cec4ea8a0f188a128446e875514423aaa722c6a118c234147d08af51c253cde2858c571bc630544ea8d4f181a32525b3cdc11d53371c2c38cf49793343c7248fb8938737c466089c31e1a3e4268accf314353a265158b7b19b232e46fa8e8918f234545368d0f138232d474c8c37179227ac7748ea91c0e279c6194ea994562dec66c8cb91bea343c61b8db713d63ba44aa8a6d1382286c6508f471e2627a44f38d011d5230ca5e4ca2b16f6336465c8df5186e255463c8e93179227ac7748b6713d234025e4ce9314da28ac5bd8cd9197237d468789c1186e255450d8ca11e8e3c4c4f58ee91792047c4f48d009793279c6198b6f13d2340268acd15160e2f2268ace811791381e0ef849700b20f245e98f950b3631fc5478329197e374459385809d53047c5b74b678d9a077c24b8a1b179e32244c78b63168a2eac76f8d829aef3ab46e54bc99d122f2463c8a2b16f6336465c8df51f62343c6fd8a5113d2340405b8fdf13ce3eba75dce37156e3aea5e4cbc9160e35da5e4ce811aef3a2463c8a2b16f6336465c8df51a1e3ee44f58ee89d1328ac5bd8cd9197237d47448d77160e343c4e08cb51d3230dc6db8bc916ce3ba452986cd0896077c7ca805918663f4c4f78d0096cf32d452f8f9716ce25525e4ca2b16f6336465c8df51aee2c1c68789c1196a3a6461b8e891f622d4c52a8bc91f5e3aa45158b7b19b232e46fa8d77160e343c5e48faf138232d474c8fb116a63a247df89f51a013aa677482a71f292f265158b7b19b232e46fa8d77160e343c4e08cb51d32) (ReplayFast.packedGroup 6 0x27a46b74f098c8a3e745d78dff16762ed46e68f0915b23a7471a4a958d9a2f4c63f8c61001e2dac68287c1131e326c48b83330652396462a8f95152a2a5c350859b0ed22c345848afd176228cc7f08d0f1bea18ac1c68ccf14363a247628ec314d23ae43a98f5d17a631fc630898f14d21b34762800f16d634143e08c9b122e001420183291cb21a847148d470826352c4198625175e36b44988a49167636d46e18bdd156a34a27aecccd1eba1edc16f8d0d143226b420b847b18cd28666c68bab168a2f0c4988a49167a2bc45af4d0d9f4628225afce5d1acd3c2e6798a1a99df2f4c366862b071a333c66c8ed114a232b2773ca57138632dc315838d199e334c7f0824713d235ba7b9c967114638d26feccb70c560e346678cd30ada37f47688cd916aa34944f38cdc9bfb15b45338cd91daa34944f38cdc96a72d4c6618ce8998f301c6fa8d8d198e350a4e1c62b071a333c669856d196e29344f58ee894af32dc52b862b071a333c65b8fe11a1e286c7558a6719a615b46928cc11dc63d1c6668b55161a2c2457e8ab1155a270c67989e719ba37f47738f7294af28ac66c4ee7976215dc5198aa31b722f3476286a10652326c6308d051d72310c7258403000a245c007898f16d6319406684131a9620cc7738e2914ae38243d18be717ba359c14b8db49dcf35dc2a48be914b233146e188cd08aa359a6feccb70c560e346678cd30ada34945aa8eab143626b47f08d0f1386299c5568ab1196a33047718f47199a33cc4f38cdd0b361da42bb8bf713d235bc6dc8bcd0d420ca46218dfc9aef310c2cd87690aee396c7cd8e35167a00a44668e9d198a2a5c3ad89b89bfb39646a48b7103f60e3470b8ef9180633146fe8c150b0e15245c68c4518ee31745f98f9b1aed3dce4f48d6e9bfb378c6cb8c4b17e630547488cc50eea310c6fe49c38c560e346678cd30ada29344f58ee8996f32e46fa8fb11a1e37ec65b89c31f922ea47b98a510d9a0a9c7738cb91bea343c7d88dfb13863f247b982a714a23e544f38fae9dcf31e43b48f951bae3c947d7869b001e0e9c5b18ee7175233ba773c9ef1a0138fe71f853e9ee732e46fa8fb11a1e270c7e48bc91dd23dcc65c8df5179227ac7744f739ee631e46fd8cb91bea32dc7df89f11f5d3dce4fa8d009f1b1a847c68e44938732e46fa8fb11a1e270c62c8bc91bf6286c75581fb1d122dc47a38f131ee63ba452885771dce31e4246876913721a6c4ca800f197e393472b8c611e1602dc7de8edf1b053c2e6808b8f1e1632e46fa8d01171e31e42468fb11a1e15dc6fd8a510ed226e40078c61132a310c34d8e571c9a32fc5b88bd9138631640fd8bf714fe29ec1fb89ef1f5e166c77e8cdb137632ac28c81790052236c5af8e35183e3eec5f98d95182a03cc6868d829e173ef44f78d831f5e166c66d89bb1ed632ac28c81790e8e236c5af8c1f029e03cc7dd8bf31b293b9e65c8df51f622f2468789c314363aac7a38f131ee63ba47d88ee69ee732e46fa8fb11a1e37ec7978d831ee627ac63c89f11f7a3ebc3508db913ea34027b9cb71135a385c6018fb11a1e37ec5d68bd9196e29fc53e89f11f5e2ec44fa8d0115572f346dc86a11c8a38b46218bed15553aae4aa8a051d5532be6578f729d573aac4de8c591e16286466c4f0b9d5626f462c8cb91bea3c2c7d84ec3841a166c5e68ec29d5728ac7558df5197228145048a1919b131ce3b48a530d9a375c0d68e831996003c6788b63132a317c6248b0d16122bf42468c731a962c345848ae71b0e175470584050df22cb2639c62518e62ebc7058a490b4a36ba6ddc6cd0f1a36ea7aece29161a2c2457e8ab3155e29cc6a58abb1492028c7838baf146e2cec5d5863717c63a726ddc0cd1b763d745b54df79a0e3fc2781c9b913a3003c6248c61137605e44e84ea996e226b47544ff595c22b740414cef997e2f3c5a28a471c8e2d2472f4e4795c22b741d94eab9a1e270c7558f0b18b13aae7558e4718f2343c6778ff5140a294c7ef8faf0ed237ec4e18c5913e6294c5018a2516923c0c6fb8d1b15da0e9c7568d2c9feb34046778eab1a1e391c3b48dfb17b231e45298cb713de3ebc1068efd195a375c5de869b1e4a0e9c5a48e5e9edf1da463c8a53176208342cd8217094a32fc719869b110a26e2756c1570c663d6c6ed8eb7132a322e59d8d8a99df3aac6878dfb016e340472389c3140a31647558c7913de3ebc2cd820d14a6280c5128b491bee346c4fb8d2d0c6631c46778c8b18693bf656e8ae11762166c7d084a507653c062cd820d0ed2294c3198c7118fa33bc34d89bb0472359a645c2391375391e68789c318b23c2c7558e471a1e37ec1538a511f2a279c7d74e6f979a39ba522cc9b18c234740078a45137136862728d9493cb103c4f24e27979a3c4c6b580091d4a199c11e85a717ee33647138a53025e103c5d3859b0b0236846988e970ece13946ca83d9191634fc7808efd1bce3ab468e4e27979a2fdc4f289b9179a35ac11e8bef14822914521828b191e3f9469f8e97193609c43b384e51a3a389c60a8f6e9d5b182c52c4c8b815609c46454d31991e34c4524885115aa34744378eac9b4330544af8da093cb2ec4246863108260e5463f859b0d420ca46308e33197e395c4f28581156a307a785cb0b15fe280c7814cef98c2003c787c7691371)) (q (ReplayFast.packedGroup 6 0x294c0c28bcd1aae35ac3508a4500120ab471985491fba3a92791c9e91a0139064f38cdd1fbe27a46804fed9fda2fc45298577091a1da472089b90d36003c70b8cbf19e2300c10b8bf9149629347914fed93f632e46fa8d0f1be23bcc315838d199e3f246608e49196a29947688a1b1dd238ec78689f10a1633744fa8fed1a01293660e8d809b432e346d04cb78c560e346678cd30ada286c4d68eab01a618e47448cb71fc229346878df514ae31e450e8cc91dd21b345298a01155a2abc5588ab316aa32d469287691c9e3e546eb8cdd0d36265400781ad18aa310c5b18c4d170a287465b862b071a333c669856d149a332477486cd14ae286c7558fe11a1e28045aa8d250ed231e45298e4f1bae06b46268f9519ba2abc5568dbb18e629a44f78d6e970b33342748f27170a2de45c08b8316ee3e746c68c77176e278c4f78d6f179e2d645a28bff17e636a42ca8b7d14120e345a28dad1f5224c45248c1516823a446f383cf1eea349a5dbc38d181a198c1d58d27198a30540ad8d7f040a3a42727c62b071a333c669856d196e29346648ee914ae286c7558fe11a1e28745008b551a4a1da45588aad18f2294c3668df51d12091c6b78e4f0c560e346678cd3196e3f8450e856d149a332477482471ade295c50d8eab1a1e28045aa8d250ed231e452986cd091a26e40078c6113de33742cd8d7a9c9f33344f78cdd17a6166c63f86a10652318467c8c43197e35247268e4f1cae003c4dc86630756349c5db8c0d0b6a2fdc5338a09118a3d445a98fa30a2611ec5ce4bb79b1a2eac6628dc70056056c5db8e5b1f9e2a9c46d8ad91b9a32aa500cc7914a61b346fa89ad04c218ac1c68ccf19b228044fe8ed119762ea43b48dd71e4a003c2bd82d311aa2d8c6788d8d00162ddc6158f27182a3f1c6664cc9943a295c63c8cb71fc2343c6fa862b071a333c669856d143626b475580d31d12332451f888117a63e345578ab315fa166c6408329193631846828c55122e263c3e08a2914363aac315838d199e334c2b68cb71fc2343c52b8a1d1d12332451f8f8d11022ac45568bd318f23b7c6634a29999a08bc2748f271dbe2de46c68f071b5a04840f289311482292460a8e911afe27d41028d6f1a4e31946f382ed1a953e365e98881176231e4315838d199e33647688bd9175229542cd8f8d190128fe5158cd916aa34944f88cdc93bf3ef40af814d13be2efc6a34cc998f237d42b68fe1141226b406986b50c560e346678bf7199222045e98a3f14ce2ab45578ab11566166c75086a10652341467c8c4318aa1f045148cc917a615b4440859b1d420ca466f86a118862c345848ab1155e2ab45338bf71bea3f8450488c50c560e346038d4f1a86349c7a8810116a627d46b788ab1f6e3e8a514cccd045e13a47938c951dbe2dcc5f78d8d13ea2d4c6b784651156349c7d18ff11afe30146ff8de700560eac6624a3f9fc218ac1c68ccf19b23b4430e89f51add3ede138847b1f6e364c7488c15147d33262b68cc90ada3b5469289f119b9332666c8b551a4a27c466e4a1d94ae31e465b862b071a333c669856d1fc2343c7558e89143628745298cc914ae31e450d8eab0c560e346678cd3196e3f846878a1d14a615b4514820d1ed6083463c8a531da23b245ec8f47199a1da42cd848d1dfa26e44ca800f18c226ec0bc8029169228da7b5ccd914ce2c245868d2519823b8c3b4859b1e8e3c0c6664cc9999208347b58a6716122c346928cc11dc61da42cd8f471bae27446664f6b9992083463c8a531bea2824130862b071a333c66c8a0113fa3b447648bd91e8e33343b4859b091a3f4477e8f6b0d361d1c46a83a71cbe3634721800b01e630aa664cc7914a626b40fd862b071a333c6648c7914a637d46678ed11d923d1c66685771fa23b7c7e68994999333645338aad15622acc5848b0d16aa34946608cdd1dc61da45c98b711e8e3b7c70b8ccd180615dc2468fd10d36265462f8c430f0a33245758c15146e37245f98f9a9e0712347814a2997ee31e42b68fe103f618ac1c68ccf145215b476a8f411a4a35bc4f78cdc945333645338aad155e2ac45aa8d25198233747718b9316e23d1c76f8de31896365c6668bf31d2230545148f311991287663c856d149a3f840fd862b071a333c7748a1d0ada29347748c791fc207ec315838d199e2fdc7978a6716aa32d46928cc11dc62dc47a38e3b199a2d4c4f88fd713ea337463b8bfd1add3cbe63c8df50ada3f84315838d199e336476a8ed11d9234945ec8a7b14aa29fc7a38f2f199a363413489f113ea33746b78bb11555287650e8cd914ce2d5465a8d2519823b8c5b88f471c7633345a9850b13e23f5c4fa8cdd18ee35bc24f8ec4943b31e46fa856d199e3b547688ec91a4a3d1c7978ccd1b1a3ef435089f119ba127c2cd8ec714392ff62cd822717f9295e315838d199e334c65b8fe11a1e37d475580d314ae270c3668dfd17a63b9c6778b09161a3c2c63f86a118c23414714800f0f822dac54a8fa9019a07dc6c68ef717c633346938f5d0d9a2f4c3b4859b18fe1a8467c8f95152e0ca46a48e591a0a1f047848c61001e2dac606898f17ea3b0c53487530b22193c6848baf167624c45248e9115e205bc1028d23183a3a745af4f5d93d235ba54ac62b071a333c65b8fe11d56295c4e18dfd1dce334c6778f0b152a) (ReplayFast.packedGroup 6 0x3e8a79bcbf707ee3bfc46e8fa29fbf294405b8fde9a3312cc05b876914a22eb446a8fbd1e4a129434a8a3d11b62c747514d15996e2c1c65c8df517923f047748d0f1f6237ec50d85771a2a32dc5838cb91bea25545e48fc11dd2343c7d88dfb14362e4c68c85770ed2294424689b9035a31340078cf10d3632fc4ca80b7096635a47de8ea3177a360c58e8d8b1e6e236c169813317f2292c52689dc9a3327bc6804d159f9235f44f78d009c7b33cc50d4fc19f8227ac63c4fc1996e2c1c65c8df51f62343c7e08fc91c7a27d46804e3d960e37ec5828fbf13e23eba7e0ca1b12aa32e47e08cff09d237d465b8b071a1e26b44d189a11f622dc47548e3d12a634544f88faf1a32166c2d1822f160e3e442598bcd1c362c1c7c88b050a163f5c64a8ca317de11944ea8d3f188a1fbc1a788db19321eec04d885116c2372a68cc9f51a013f067e089eb18f13f0665c8df5196e2c1c7d88a1b1f823f246798d189f8332e46fa8cb7160e343c7e089c119693f066a9895516e232e46fa8cb7160e343c50d89ad19e627c47d78fc10b36142c58384b31b722f34537832918c22fbc520822b1a92263c69f8ea5163604046e58c951946015c7428fd69f8327d46804a6f8b3612cc6dc8bcd0652318465f898f11b62c747524cb7996e25527f0cb3b168932de65b8fe11bea32e45378a2b19b134ce0b18d33179e3f02779cbeb1d393e4e3cf8ae89fc3286c4d68cb7139229b45378e891a1e3e447f08c5919723e4c2258ef316e6270465a8e99133e31e45298fdb1f2632dc5368d0f133e31e45298ef3138232d474c844b1f223a242bb848d13721a6c00781ad197e31845b6844b0aee31e4529848d137206b4626869b197e316450d8a6d14de058c08f8f8318b63fd45a78ca117123fbc7d184a716922c425b6cd0113de30cc2cd8e47137605e40148b49158d3f6e67f8fdb09d2294c5b9844b135a058c7438b6d0b46388c7914fdb9a0227bc619820d1c92328478c8b8f1d523df454e85a3182e3bfc6258c1519323e8c23c82bf1fb5388e53689c11d8630cc08f816314a6112c7c88c5914de2e4c7118fa3057e2e1c6ed8c99035a0d3c6268dc91ed226346514f239e4632827f7cb73135a388c03e8e851d0e365c6258c03182a3fbc64c4a9d935a084448a8f7c933f32dc5368d0f13823e4c4f489e71a0230cc761c163023e3b0a711c07d122a388a779ccb714da343c52f8f97138232d2791c6cd1fa539260ef8f949f2732dc5368d0f1f26270472489f113ea3c8c6194e49996e29b46878e49138232d474c8f9316e63bcc1e48c791fc232e47c88c59143626b44cf89c914be29bc7448a9d194238844f889f5186634045e68163134e058c5e6859b16e60f2462c89ad14da29bc24f8b6f1fca2a143c486a10652318465f8e571f36396c7dd898f1c8e236c3ba8ea5183e326461381571c6e390c48a895f195d269e67f84e91d523df471e85670b46245417389530fa632544d389b3069e32640e98c131f453c8e6a68d009c9332dc5368d0f14be3e5c4e08cb49da329c474c4fed96e2385a779ccb713d63e4a4fdcbcd16b23d7c0048a471a0a3b1a54ece991f2e179c6504cb792aa32dc54e89fb1de632e46fa8d0f1be23fb463c8ed11c923c8c4f38cdd1d8627a46804e4998f227ec65c8df51c9227ac7744ed19fda31e465b89fb197237d46878df10c560e346678a651da23bcc5858b0f153a3aac50d8fc91e8e3c4c4f38cdd1c8232dc4fd8cb91bea3fb463c8c8517ee3fb465b89fb197237d47248a1b1d56343c6f88cc118f218ac1c68ccf1f9227ac77487691de6299476889e719ba166c7a38f13093e2c2c57f8a9f15362c3c5508a9d030a36e45e686a10652326c6308e2f1c9632fc6a48e59001e263c4da85811d4a27946988f0d196e27ec65c8df50c560e346678fc91de632d46878a751c9229947688a1b1d563d1c7898df11fda31e44f38cdd093e2a7454f8b0b1b72326c5e683291a923964587859b154227ac7748769197e1604630898f1d4a2a6c57f89e51a623a5c5c6800f18aa1a84715818516e2316453b8e891c4e3e8a786cf0d1ea2360c6bb8e5b1a3a161c52c4c8593d23402720ce6f13d234026bbce2d14921dd467a8d769fdb32dc4fd8cb91bea343c6f88e491de62a6c5508a9d14363fb47208c85196e27ec65c8df51a1e37c47798eab1fda390454e8a4313f632e46fa8d0f1be23bcc5508a9d143626b435a8bf713e233742cd8b3f065232fc10b8bef045634fc0808c94948727c466e8bd30b362cfc630898f16b227d46804c859dd21b345298f6f0ed23f4c66e89ef1a01390665c8df51a1e37c47798a9d1c82294c4f38cdd1e4632145e986cd16b23f4c0048a431af532164f48d009e47091c4f48d009af734146bd4e41997237d472489eb1dd13fb665b89fb197237d4687862b071a333c5328ed118b22a8454e8a1b135a3aac09c8e891f922dc47a38f131fda32e46fa8d0f1be2392477989eb1dd2294c7208cb91bea39246878df1198227ac7748b711de632d45858aff15362c3c5508a9d17ee279c66e8f2317ee12342bb8a531a1e2c2c54f8b0f153a07ec4f48d01030a2f346b5823d00120ab47528c851482290c7508c8f148a3a5c60a8da0990b2ec42468a5315fe2a6c55089b9190a26547f18d4a9e473c3479a8f511b063c8c5d8848d0aee))))) (q (q (q (ReplayFast.packedGroup 6 0x3ba2688ca051a213bb65618dae9d7715dc5b54b7b88f20fdc7774edb9db632e279ccee9146a3ce25e5c10f1b61330e6618f389a431a3c0b38ba718152cde59b8f9097b72ecc55c8ab70d3606b472f8bdb17d6348268dcc791a6e1d344c48ce09f8b2ea47e28ed295f330dc7744dab9c723ba2662ccf1198a11846d54e93940a280c5108a251d262bdc57c8d1b1a21293e4f58ee89d73320c4dd4af3987a2dfe5118a271e653c3e2bb8f0e9d672b940ab8ae893fb38ac62f8aa90f092d9e425826716cd27fe4ff89fd1b213c765018f1c96eb1c4c5ba8d2e9e3b32e455a8f1d19652b0655f8ac1080a38dc57281571bd1353e4408d4e970f11e42258b8699f71f1467d4d59844e3562699c5451a65318e5fa8c1118c532b61068cac9e2f0bb478b4f89973e06447c44a9f953e2dfc7594a8b953e2a2a52eca5d15862bca52dca5b153e3ae25d3cadf149e2e9a554cadf149e2aa267ecbcb19f9340e5fd8d029edf3dbc69b4fcb86b63f2a6aecba91ab93c965288f249fd30afc7f44e8d97ce3a327e4cba91f912bbe5778b7b1d752b3e5288ace9aa315146a84fbf94ca2dec7df4fd194a63f42794c0ab1e513d0e2858f429f0b2dd47c24ed19dda3b427f6c9a91fd93b967728fb89ddf28d47774e679cce3e42743c6d11c3d3ce679c8c3699ab30c47438cd49e5732e455b8abf1e5530b678e8c309d2732e425e8e93185a15fc6888ab9196537c66f88cdd146a3bc464a4cb9958632e27adcd9b175d385642086171c293ade7ad8eb69ac7058c52986031fa5287e6a287570db2287a5beca1516f930f65bd8c3c968f2dec61e4e4596f6391278ecb7b1e39335e5bd8a2b19ad33565bd8cd499db33b45a34b35966a2d1a53ccb7b14f138065bd8e0096232dec5884e0f96f6383a709cb7b1c2538465bd8e109cbf2dec72f4e3796f638da701cb7b1c0538c65bd8e3098632dec6184e959ac63a52688cd11168d37be5bd8dee9e4f26b47934f67968e34447a98ced1ece2cc257fcaff145a34945838d6c95ff2cbc57f8d2496f72b0c5bd4ba593222e92744c5d51d393a7e59e8e9e9fd72f545f38fea9f272b9c7c94f7f972e220c7bf4a1b844e3a925becb9f05320cdc5be49e1866e279c69b4c9d96e2385a5aec18518c93d3e5bb800b1e9d3a067a38ccc9e9f2e844158f4e989f2a3c2c04b579bb628e45ab4dd9848e1b346ec4ee19d4a0d345ef4e8d89922f5c6d14d3b841a166c4dd4b7b96f632e469d8e8d16f632e42bf8ab5140632ca508ca11173e3b826f9cae51bd533167348d0b19ea331253bcc371b5e32d474c4c3d9e3a30c2582cbcd160a3a9262ccd531d3230dc62c8ec3187926fe4db89bf1d323e5c61b8fdf1879329e7458ac1166537ee7d88d0f1bf52d1e1bf8b469ac725d45628d63194e29dc1c68ccf1be6313c6538e8116b9313e6538c4f193937ce4f08df294ef3a042bf8c4f14ee30c2740cb071d0131664d189549a733e445108a251a713e465028b49168e34441bf4b4794062b0c5a38cb89a2b2bac55b8a5514c638ac62f86a503b616f45544e0796462e6a6dbcd3713d63ba267dc297093e3f940bc8cfa9b5f27046698d6e9b6b36d443a8dae9d2736dc7494fc1994a3a2c743cab5166526be4d78b731e4d3d9629388c5184e3d947a94e1994a611e415f8dda98eb2fa463a4f65942e36647b28c2c9fd329447f44cb9958a32e266cc78d17ea24d46844b05996216027d5cbcf1f5624d468287c11a8d3776529848d1bb932de5808b0304a22cb43e786f91c6932e665c8cb7160a28ac66c4df79bee3eca65cc955196e2c1c65c8df51792343c70c8ee91d0e34047e08e07196e2c1c65c8df51792343c68a89a11c323ba463c8a531d0e34047e0805907923e4462c8a1b134627245808b03160a3a245b88b8f13de3254106859b1e0633fc75485a31c36235c54e8c4b19323e8c23c8b869c0f3b4470389ef1929386665c8df51d0e27d46804e87996e2c1c65c8df51792343c68a8fc1079231e47c88a1b135a268c4d089c91d123a1c65b8b07197237d46878d151f82286c7448e19138a2c1c02c83c91f2231644d685e713e232545e68a6f19fe3df448a8fa308da27ea4e2ced11a9a27c464a4e19997237d47e08a5f1f2e3e3c65a4e879dd2294c08f8ff31bae1b342bb8ed119fe2dc42748ea91d0e38642d18e2313893fce08f805907921a6c0d68cbf189a2d3c58f8b1d1fe637424fdc78913f628ec7af4d15997237d468a89e91a01345665b8b07197237d45e489eb1dd2343c7e089e71d8632564e08c329da33b446504fc1997237d465b8b071a1e2f247e08ee9192a34547d78c79196e2c1c6878fb11bf63f7c4f48d009f2b29447ca4d15992a279c63c4d599ed22f146ac4e3d96c63e727e4ca510d9a0a9c7924c9592aa32dc5838cb91bea3ec46878dfb17923f047748a5116022c0c7448a1b192a32dc5838cb91bea2f247e08ee91a1e3ec46fd8a1b1f92286c4aa8cb91c7a345467f84e9196e2c1c6fa8bc913423f047748d0f1f6237ec4d689a316e23aa474385a313de2e4c5838cb91bea343c7c88d011a32360c3aa8c571c393f267e486cd1afa27bc6804c959f5e325465c8a511bea343c3b4820d0b363c0c67f8fdf1a023e4462c8b711d52168c79b8cad1bae2ef44ca8d8b1f7a1d1c6c18755149a3bfa64acfc91f2b0a9c7ca4a4d829e) (q (ReplayFast.packedGroup 6 0x36644e78d9096eb37d46678d8d1dee3a3c5d08b749ad72b145198a31179a35ac754c00918ca3aa47be4c9385e6167c72d4a1f875a153c36a4f3399a615b2580caf7160230ba7c8cf331f212dfe5bf8f9095e72bcc7c84a05940a287a7b3ca051ecd2bfe57f8f909ecb3e4404381571ec935b66b68f909e7b3cf47c84f59940a3d627a9cf531f2130be5028c2e965f2cbc7c84d45940a3512766cecd1f212cc65028b309e9301f47a44f7d8e1a380278ec5831d49286e5e28a1a98f7177463d87b51b313b3e7c88ecf1e3a2ccc6184a35946a3a6461b8f7c9fa315dc7e84c59891a32a2653cca71db62afc71b49bf937e31627a2c8d51ac9391663c88d51f913a8644c8f3a9a0f341c7504e9d80d63a726e2cfb51f2a34146fb4c818c3a3192671c9f11dd1368e5eb81211b453df64f58ee8985302dc6324aef8bc23af2589cba90d9a0a9c6d64fa58c8a3c1a569cad315a2396a6bac24718c932663668ba914a23194004898f18da2d8c6ba8c98938b2b9c4fb8cec9eab34947aa4f33810e055c7994be396e202f403e89ab1c3d3a36746862502422f8a6c4c4b31d4537de5188a331c012cd659a8a2b1f123c745998f911d9e30c257cce9916f62be25bccd2513ce3372750ca3314623b4c5d78f97092e291c66e8e310d423a827bdca550e8e3dea5f7c9eb17de3a2c76a8c31071a333c51a8a5f12aa354c74c89a914ca07ec35a8d3718f227d476f8b790e8e37dc6508b711fda142c7a38fd7066e36244c48f3b199a32cc7a189d51a02343c60a8de3192a328c5c48227138934265e78ba914c229945ec8bb10b3622047d98fc31a123e9435083291a0a2a2c1588009178631947c08b1315dd34265fa8d089bef1d1c52a8ccf19a629944888d8b02be27ec6fa8d8d03ca3f145e98bcf1ade32524fdca6513f52fbe76a8c31071a28d44aa8e99135229944f58d3718f227d476f8b7917de23546c48d8d1fda37d44fd8ca097df28d452f89551aa61d2c35a89eb1a6e226479d89d918f229544fa8ed518623a6453288c517de309c68d8d991fda30546508df718522f3c6c5815f1f8937de1c68ccf19a637da5f7c95513523b546188a3514be354c3a586b513d627d469b88991e7627645f789551a6e3b7c63c838d118a2bb41d38f7d1c2e300c68d8d890e9a309c5f68bad1b26338c60a8c8097df11944ea8bef18f229541c68ccf19a63a6453288c51b8a391452a89551daa30c41c68ccf19a628d474c8a65182a1ef47a28b7119253d1666789551c2e3d1460183371b1233346598d011a1e2ae45758b3d192a34446e08bcd1fd611746b68d2b1e41391668d8fed1925371663c8a5512aa34dc76f8ccf19a628d474c8a6517b2231406981fb1b2631143a68ca11b8a3ac46808d6f1bea333464a8d8d1a4e35fc6898bb10b363bf45e98881180a30747d98f050d420ca46828c9b1c8a38b46c58cbf0f822bd43f7802b19ee236c71a8b251c1927ee6808d0f1f7e32525bccb79175a362470b4c9399423ac46fbcd011ade37d46668c950b362f4c4408df69d63297c6148eb09b8b28d474c8ca114be2994425845d1a0a37146148d6f1f6a3252640c10b1b813df61d38a55071a333c51a89551d3229945bc8b7119423df41d3838d199e166c5e988811f7e320468086a11a0a37d466687c11b1a3fc45f68c931b313df66198daf0c3a2f3c6c5815f0d2a3f146328c15184e3662649cc271d793ace56a8da49e3f02dc7774a2d80d628b261ccbcd1e4230e478f4ae597da2b9409a85e11d66324c75a49c5967a358400486951a0a310c6e08acb19213c962bb8bad016e1da47924a4f8d9a293a4e9cb4b13a636427d1c6cd0ed2294464cc2a71bad312e17d8ae8953b08e42028de89c372f3457282fb1922341464d8009054a3a943a98de899732fd42a28c28994f329c65c49d1958627426fdcac31bf53f067e08cb894ef2b0c53b4daf958636ba7b9cac31ee53c065618f0097932b0c5e44e6f958639ba6b5cac31ad53ec65618fb09f1f2b0c7c74ca5994a32e2745ce8b1971334e5618cd29c172b0c7054d679586359a71acac31c6939fe5618e7e958f2b0c5634cb3996632e264bcac3192d343e5618d0e9a032b0c6804ebd95da3af2754c1630f123a8a67fcd5b10723542781cbad01ca3c926f0ca5b17852cee1068fe89f9330dc7748769186e32847e48ee89ef72ea47d989111ef53c164408f049c93294c7244c3f841a08e463e8c3f1a75386652983c91a6e0afc70c84790d3626540d68cad1ca2315462f8bb910b22a6455484bf0cd604646e88a491bc92a2624f89ba94d7233474e4ef395da17547794d79826a2b9c1288b2c9c2b38546bc8a6b1b4a2a242368b3b17d22d146f04b078e4e11e45b54d9d892e3672744caeb17ce3a227c5ce791ce6076c35285bd155137e609a8df8945b2bac59e8cbc9de32b0c6fa89551de234dc59a8fed066e28aa778c38d199e27c469b8ce51cea3d1c4fa8ccd13f23bc424f8c331b5e2d245168ac312aa333c669856d0a162dc463c8d370d6a07ec7f68fd71312317463b8f3b05de3e2a516cecb19d93bc6285895518f234dc35a8fed180626247a18f3b182a1194693810f096e36c27c5cbef08ca3e2c46d4cd5892e34ca79acb7304223cd2515ca2b19a93b2e5028a2514423b2a59acb35168d3ee663c8d371d32339c61b8ca11c76) (ReplayFast.packedGroup 6 0x125c4408dfe987f1da461f4f6f97c226b44c88a1508f6283c36a4e898ce63a22538cd6f192937d66fa8c1f983e2b145388f6f13f6340469c8d0f0ed22a1c6fd89f713de325471f8df0983f2b145a489fb14e231e45298d011a1e1da44f78c95195a2ee477e8f01183d29c64f48d009edf34044f48b49158a34044fd8d0f1ede27dc63c8ae113de32547808df0983f34044fb8df09a172f1c63f4f6f9ede27ec69c87691a1e34046858e8b183e27a463c82bf14e1307e6808d0f0b3627bc64a4fe1977e3f82538cbf118f2085c5298cbf0d3629c459b4d0b93f61da46878d0113ee37c468589e91a01342e63c8d0b12b62cca685c217197e1a6c63e820d13de325271ec6cd1f462ea471e800e9edf34044f48e9313f6340469c89551a6e3cd46878f6f17b23e5c4e08cb49edf3dbc4f78c949a0334e46858d009fa71b347e94e579cae3e6c7dd8c1e9a172b1468589fb1a1e3b446fd8fdf13ce3252768cec313ce3252685c9fb1a1e342c7618c95187627cc6f84d0b9d262b144fd89551a6e26b46878dfb1a163b4464e83371e562b144aa8d0f13f637ec7ef8c951a163b447d889c1196a339c63c80b714a62f246368b570c6627cc6f84bc99d26318c5a48d37135a327419b80091ed2328c5118eb71792383c1db8fc098772d2408f8c7914a61da43198c3b18f218cc5dd8bb90896294c536811f1bb61a6c4ca81ad1fe63e8462681631cbe055c7514c3b9bb630ec62d4bc9894e3f0275bcb49001231e46328d89177e3adc7074d0b9afa270465a49fb93f6342c5628bc913ea3ba2685cd0b1a0127ee5628bc913d63ba2685cac518f234e46878d0b180227ec5628bc913e23ba24fdcc9513f635346fd4d0b9a722b145798c6312aa2f246858d0f1dd232547688ee516e2270465a89bd16fe2b1474989551a1e270465a89c913423ee25bfcd531bf628d469b8c7913ea26246808f3b16fe27546f18b971cd1342e5628bc913e23ba267ace8713d634da734ca21144a3b325d0cdd3174634bc5d08ecc9a472a0c2748d229a0f22045e98d071a3d3dfe6318b711efd3a1e74989a9122a2dcc7434d7d958a2d2463c8d370d9a35f430e8bcf19322fc474c8ba917ea29947d187691f921a6c0078c6d162e32fc5b18e0f168a291c7234e4597da28845974eaf9d5e3b546164eaf871a3abc5628b4918f2187474c8fbd0d2a2f3c5fa8c651c8a27e47b34eaf9d2631e452a8bad11aa18747578e69179e3ef40af8fc502b633d44aa8d0b1802304469b8b7d1f12350c4fd4b69945639967498e65169231e430e8955071a333c669856d196a29545d688d51d5e39a45e78fbd02be3f140ad8cf5182a342c34a8c1114ca34dc69289c11a1e3efc6328f691bea350c66e8c2718ee321c79389f316d23d9a6e3cac514e637d45e78c7911aa34dc5d68a550c3a3abc6858e691f7a057c7e2815b19ea371c1d58acf1dd201ac0f28c150d2a271c6738a0314563294643874b113210a46cc8c2719013df674989551a6e002c6018f471bea333c6c68ccd17d23c927a2ca55175a3d12792cac51d263a6461b8c7919ce3e5c5328bad11aa3c945b38ef11dd138fe5628b4918f229545ec8efd1e013a067498e811d1d2d364d78e9296032c045a64df196923b2c6764cc3958a330a64acc9514da37c26d2cbe51b493b965628e931dca3b447f68ee89b23294c3b482bf1371369e7498ac512aa3a646508b711c2d39961958e9294e723147494dd384c23a4a637c72f1d252f8620b8e929507034c7494e7d92523a4a73bc6391d25382609c8e9298c707ec7494af38d6a3a4a545cfdf16fd3d362468f1c95033d5c5438ea494fb062c4ad88da966f2b1474c8af9186e2d5c7744f1d94a63c3a790c3c902c6236a544c59b1511322e1d38a5518ca3adc64586949d6f2bb452a83a71d6d28e65e8858318c92dfe5bf8b49158a166c4aa89a3179a271c5308a65176232fc51c8b4912aa2f345328bd917621a8468280091e423c7471b8b371f42295453e8a8118f23da46f08be9146a32d44e08d0f1e9a3be251ccec71dea3f9c51c8e9312ce228c6b38ae115b62bec5818d351c8e089c51a8a8b196a27046878df515e60e346678cd3199a15b47968c5d1a4a33046318bd91f4229545408ef917d23782631c69518c62f645f48bad1c1239dc73e8a5514fa2a0c5f08c650c6e31ba631cd8d1f5a3ba478a8ec1171a318a5bfc3291dea259c4518c349e9b2bcc1c64f1d9a0a00245ec85831e3a29ec6324f218bde3c8278ecd0500121a845f28f1d044e3782513cb97010a03ac6ca4b4397722d0a511cb7101d63f5a7f2cd051fc926f6562850b0bce339a7d6cb7713523eb270ac9f11dd1357665c8e7b979e3b4c5d784971ddd35d65e78d749a6721747b64ed38c3a3b4a7d2ceef17523e9254bc6951ead27fe08785bf1a4126865628e99186e27ac7744d5b9d2623141e48c89001231b46ad898f16c631a46ec8839181a30545f889551346268460c89c917ea300466b89ff1912263c5b18c691d9e18946ad83c9001231b46ec883919ae1b346b18e93118a15146eb8a97181a305424b8d3317e2357c7358e7b1a560c7c4e48bcf17ea30046138d5d1c2a26f45118a271e9a2dfc6e9890908e629cc7328c211b4d3856613816318620f2470a49ff9b3227fc6c88e3f1ba538565998af3031614a45698e149b23))) (q (ReplayFast.packedGroup 6 0x16027f0cf9b1fc2281c71a4acb95962a92649cde515512ebe7cd8baf1c6a239c6498c0e9a2f2c0c7d08cab1776345c69a4ba39dde2f645288fa30d3626540d68bf517e23a647e483a719be23540078b631c9a32fc60b8c49054e38f43b486cd17522f5c5a28b131492291c60a86251cfa2e8c5468ae11bc20b045f381f91c1a28da5d1ceef17b225542c08cab164a2c0c6078a371ce20f84768838d1b1a0c8c5bb8ba3185e27b46764cdf95ba19ac72f818b1c6a303e5d98aeb15312ad66798bf517e23a647e48ed501ca2ad45a3838c956b3be44aa4c539be225544d68c1714263b441c68a03141e314c59c8d8d0b2e3c0c7e04ddf9bbe2ad460e80f8958729c46698ac30ed231e47778bf517e23a647e4874711aa303c69b857b1f461a6c65f8cdf001e39ac0d68ccb1ca629744ca83a7054e38f47268d111bf62d245c782511bd61d5c5908b1b163e366c46d89031496373a5c7cb8f1be12d265388eef1f46265463c8bf517e23a647e483a7054e38f434d8cbf0ed239346888dfb035a332c0078b6318aa34dc2bd82d3181e10cc3668a51175e29245238b8f1be2094446d8deb181634e45a48b211c6e2bb458b89fc971f27dc4f98f1d9b5e30ca561ceef054e31e42468bf117ea3a643b48fa31f9238f434d8995035a0e9c6078cbf1c9a332c6888dfb158637c44fb8d6f13e63252697c00b1a5d29c66a98e9919a615b44aa8ca114e22dc478e8c331b5e2e3c41189e91a6e31e47a387691cfa365478e8cd314e23a646508d53186636bc4f48c7912aa34dc7a38e7d1e9a003c678869b1c9a32fc4ca89f70ed2269463c8f4d035a332c0078cf10d3632fc4ca876905de391c6d985d5146e37e46f849a5934a15dc3b48f9b14922fcc4aa8af51a7a30544f38d3718f226b47a38c9d1cfa300c6204af592aa2dc4669856d186636bc63b88231fad26966888a370baa36ca6cacd9509ca1fd463b82ef134a3b446434d11960632ac7fa4db3982a12342bb8c411b660a5c6888e349e3b334c53889551d3232845b88d531726315c78e89e91ade279c64a4f1d92aa34dc7a38e7d18f212344aa8d37135a32746018c150ed2310478e8a4b052e1a6c0078cbf19e2391c5ad8d6713e634426e0cc6d1e8934463e78df094e33a6461b8ee913e227d45384ab99d3230dc7748955194228d44de8c6f1a6e31e44c48f3a988315dc2468c411e9934f65b88b931b91363e6c78af71a792b0664d82a51581355611385bf1aa92b3e7b98d849d8728cc5188bcd1d863f7c63f8cf91c05350e5b88c11972e0ed462b4b379d3230dc7748a53166d268650f8f471b552dfe76a8b469d1b00140e68be709922b8c7468cbc947335a451c8e5e94d72cf45354e1b866e3e1a594c2fb15c636143508d0519363fcc00482a51d4a37a45948e1b1bf53fce0ab80871bf52f2624f8f9a9f633c847004df98df237e25efc23917bd3b465018a2a98c731bc7744eb79a723ada651cd39194537de69c8df703be2daa683cd391a0d3a067408c1e9b8b34e44e48dc513d63ba2661cd391985289e6318a269447318c5114a1f9f5a3a4a5bacc1f1d262eac4aa8ed504c22dd4616838c9ad734e45a48d6a9d5334e47544be197c2287a63dca7318f5274e53989d297c72f8c7494af9958a2be2653cd39194d3a8669c8df69e933d247494b799a722de2579caf31d413d5669c8f549e9f34e46e24bdb9a722f6a560cd3915813ee67498ac51f71321e6438df499cf2b146734eed9a723bb268dca731a353cd679a8e929de3307c69c8ef11d2528165a48a04993b32747494dd39ba63d3a7c3cf871d2532de5be8e92974b2e947494f899f123a4a508ca111d2526be4d78e9293a32d2456289d0937f2b144df4f6796923d9a561cac5158632da796cd39158a3cb26d7cd391b5d3dce5a48ac51ee53e167c28e929e032d245628f009a9f2d246a74e6f96922b147374f279e4e3a4a771cac51dc531be7f68e929c7738ec7494ec1958a3b027ebcc631fad3d1e7a38e929eb32d247ac4f2998de3ca250bca171d253d467a88e929e372d2478d4f4b9e96307a7a1cf431d2530be5a48c2e9c2f385c7494edf9dbe3a4a70fce1f1d2531ae6358c1e9b1b36346fa4e8f9d1e307a71fcd391a4929e669c8a789c0334e47004d53958a354a588cb491a722c42707cd391692383a708cd391692384272fcb491a72397a6fdcb491a7238da51bcb49146d382e5a48ac51c15359e5628b491acd38d65a48ac51c6939fe5a48ac51cfd2b1e5a48ac5158d380e69c8e029c4b38947494d279a4e37d273ecccd183d38c669c8e3099d32b146744e99958a3a6274dcac51d3538265628efa9daf2b1476b4c779a7231da6a2cb491a89315e6318c569dbb2f8476e4b3196922cc277bcef7183d3be660f8ef91d25270669c89c09bdf34e46f74ba39ba62e8a6f1cc631bc5277670489dc973339f45cc4dc998c6372259ccbe104252af65f086d49cef39dc55e4d2f9ba634ba6ccca731b3131166318c449b2f318c6cb4d9598c636526c9ca731b252a0e5418b389a272a0c6894d7f950635fa629cbe118a52d2e5398b4a99c329cc6704d0f97c20eb279dcaf31e75319e5f08c669a03280c5154ecb96923b2c67649fb958a2d2456d8ae31c69384e69c8b4915ba09447094f119d26307c66b8fc11cd20e347c48f109d2b2dc45b98e949bff) (q (ReplayFast.packedGroup 6 0x26ac7d08e691a76385c1da8c031b9238645f98aeb15a62b1a7d4cca117a622047d4878d1ec23bbc42e8f6c9f53255474c8c3715863ba44d4888117a639f450f859b1f6a3dec6828eef1f2e1f0442e8b731f52385c6c68c6b14560e32697c9551e8e34dc74c8c3713d63ba27b8c7691ee135065c98a711d3230dc4aa859b1a8231e474c8c371a5e3034538859b1d1e2e4c4aa8e99041a2dec3b48b6b0d36003c65f8e4d1ca231546308ba71f6634ec6858ca11d0227447688519160634d41c68df1195620fc7ea8d269a5f27ac7744d419a823ba457c820d1a5e3a6461b8d411dd21da4106859b1d1e25547da8f4f1b8a318467c8e3d1bfe39f40078c15056230145838d231cd224046f84d2f99423a040668b6b13a22afc5994d4193d631e26e2cfb51a0a1f044408bd31b8a125c6a04dc598f23a6461b8dc51aa52e4e5388e99186e2e4c6978c791d1e3a1c4f58ee9136e34bc74c8c37172631e44f58ee914e23a1c24f859b1f2e2f645288d9d1e1e104c4f68df0936f1da424f859b1d3226dc4e38f491aa6328424b8e3d1f6a3c146828c610eb6003c6fb4e8792aa3a3c63c8e99186e39f47408ca11d0e25544d68f951f2e24546334e8793d63ba2697cb9314e2255474c8d2f1d0e3bbc7728f950ed23dc46508f471cf93b96538859b1d0e354c4aa8cd31d3230dc774889913ea35bc7728fb51936346c6138dbd054a2b9c54e8b329b7b27e46f84d1b9d0e3bbc5d488991aa61d2c6798955135a2bcc4fc8df11f6a34143e0832911022f4c3a5859b12aa27544eb89d91a36366470b8c1517022e0c6de8a490c8a328c73b8c23166608e42028e5c9dcb32847728f471efe3d0c6018e7d1cd227e460a849f17aa20cc6f881351a0534be5c98a711d3230dc4aa8d371a5e297c7cb8c7f1c9233d47744c7f94be3e5c1e48a7119a63a6461b8955194227a46b78c7f1ee233d47744c7f94be3e5c03e895516e60f242cd8e99186e39f446e8cf51b2e31147748b89171a2e5c5f9820d14a631fc6568ca31cd20ca46308a87001e33f433189b89a5f29c42cd8d371726334c4aa8e991aa63bbc5ec8a551a5e3a6461b8f4f1a0e3ba2697cca113d228d40758d6f041a1da46978e7d11ba288c6228ca317e6342c1948c611cb6003c6028c7d13723b446f88663071a3ca46934e8792aa3a6461b8a5f1f2e3a1c7a48ee91c9232827b8c59b14a63dc45dc8d2f841a166c6ce8f4c9a0f27ac69b4fa59dde2ea45e98a5517b2354c4db8bfb176225547d289df1a0e362c6f08d8d182a305c5c58b771a5d2e4e5018fc093c318cc4f68df09b3b2ec44ca8fa113a138ee5a68edf1cfa218c6c64e3d83be3db2561ce491e9d29c64aa8a7114be27247cb89ab16e62b0c71e8e3b1b3a38ec60a8e3d12aa29c452f8f9716e626ac74c8e1713c22e4c4aa8a7114be3e5c4d58b731c2e278471d8f1d12aa3c9c76f8e7d10c63634515838c9e3b279c69b4b9399422e4c6cb807d1f8136766198daf1c2e36744aa8a5f1f2e3cd44f48d369b3b335c1c68d9d1dbe1d346c68e1f1e3a3c626cec9e91a6d3c7643181211e2138ee71d8e7d12aa29c452f8f9716e63c745618cd319e636746b789e719293c767938d369c77334c71d8a7115863c7471e848d0aee112c4aa8a5f1f2e2dcc4d58e991c2e300c3a68e1f17ee37740078b6319e231a45ad8db119422b447a48eda9c7734dc4f48d6f1c76325278ece99186e3c747744e3d9c7a34dc6698ebb13d235ba75dc9e7192936764f48d369c77279c69b4e3d958625545388a5f1f2e2dcc4d58e99186e28cc5188e3d1e4e39f471d895514e2297c7cb8b731e4e39f45618e3d1d3230dc42e8d9d0f8231b475d8f1d1dd138ee6508e3b193a3ba457c8edf066e112c2bb8a531bba37bc34d89951ca6310c64f8d8d14560e3271ec95510da2d3473e4fd582323f52561ccd3158627a463c4ac39ade32544f38c7894e33a6461b8a711dd23c764fa89f11e3929c67778a7117522fd45ec8a331d322fc452886cd054e2b0c3b48fa31f9238f434d8995001e06b46368c17153e32fc7268e5118aa38a462f8b631cd639b46658cdf14e23bbc7d1800f1abe2d8c4ca8e2f0d36393465f8a3318da0a9c71e8a9f17ea2fc474c8fc90ed22b0c3668ba917b233cc6298bd7168a2c4c52381210562302457d8af717ca2c5c6558bdb178628dc5468581159a3aca629ce6915863bbc53886cd054e1da45fa8bf11d323f246798c53156a2dfc1c68955135a3e8c0078cf1182e31245058f89142a0cdc73e8be1082627fc6934a0b92aa26b460b8fc11ba636345058a0f18ce2ce455e8e7d181a149c60188631796349a66fce8f074e1d1c46a8cdf1746345c72f8fe11bbe397c5178cdf18aa394465f87690d9a25542468ed1071a36345bb8baf1492291c4988c871ae229245d985d51592310428d8de09ae335c45d08c5f0a36224c5e18a8d1526160442c8b2b19252e866208c03174213047344ddf9bbe2b9c3198deb163e2b2c42c8aa91bca23fc5248f5a9fc32fd47778bf11d323f241d38fa30d362f645d48a510d9a0a9c3b48e3d132a32fc726800f16c6345c72f8ba3035a337c46a8fe11dde3e8c34d8bf517e23a647e483a711aa305c4aa8e5f145e3b441c68d8d06462ddc5d0843d1cd13f8673e848d1fc233c45248a471f9636042ea8d71146e37847388a8d164a) (ReplayFast.packedGroup 6 0x2c8e4c68dc8971328ec51e8a5314e2058c3b48b89171a316c63b8009131e0c7c6ac8e7516c2374469a8f9f9f3e2c8c5da8f1b0bc22fb45768fa717da2bb47c58fd89f4f3e2c133884b1f4d35964aa8e99191232845b8876914e22fc44df8b47071a333c669856d138e339c6b28577147a28ec73e8e8113e630cc6088fa5171a31dc62e8c8b1ed232c469a4c8b94e20e346678cd30ada2e3463b8d59171229446458a7117122e3463b8c5d1ed2356434a898f16362d846fd8f9f162e2ed46c54c8b98ca322c34a8dfb020639a27d2c9551e8e34dc5288fa51b1a3d1463689e11bb535964e38ce714a23a646448ca114e22d1c1c68aa312aa375c34d8995035a31b46268d6514a2375c0d68c4d0d3631544ca89c719ce3a646448ca10ed229c45a3838d1546305c6248a511bae06b46268c6d132a1da45388aa31f9230345288dd7035a31340078e6d19e22654714869b18aa3a646448ca10ed229c45f889bf168e0e346678c211546255455b8abf1f422eec6148f0315be2b746068ccf0972181473e8d27021e302a781cedb0c9e1d1c78188f31baa3a045ee8b5a9f933f2475b8c0d0d3631540d68b47071a333c58b8b11163e2c7459086051a4e379425c810f1cf931266248add15be2bec5818fa1177630a46138ca7199e03ac4e98ce111ba30641388e7d141a349a653cca70e8e27b463c4c49982e312463681ad138e339c74c8c8919421da45a3838d199e29c47e48b19184e2c5c5888b1d164203ac4e98ce111ba03cc1388e7d1b1a349c0878f45072a34826b2cd65177a2f045d68c291ad23e846c68c271bf628e458a84a718a234dc0058a1101d611ec0798597169528467348a111f812c660d68c4d18da26545288a7115463ade6328ea31b123adc5dd84bf1bf62c6454c4b2194063f027e4cc4d04e62c441db8d8899131da45388bf1168e0e346108e9917ea2f3c3668c89138e297c6be8c99175229447d18fc919ce309c7e9869b132a003c0d68c17162e2c843a98c551caa2d8c7418dfb1cf62d1456f8abf182a23cc52489311db6352c5cd89d31b5a2aec7a54c898d9a2d1c1c68ccf14e225547778f971ac6322466a8e8f00122eac5098c6d1b1a3bdc6878f50968f3b545a349cf9daa2d1a687cbf716d630344aa89ad1a1e375c4e78a511f2d37166068c170af6343a7d2c95516e21d541918c571c2e26ac6734a719daa29c46678b47071934ce4aa8b711b2e315c03e8ce69baf1da46eb4b9396e6385a6d6cba917ae18946d64a719d3230dc5388b931a6631e47478fa51cfa127c6e28ca113d63ba43b489d1136e00a469d8d051ede3a6461b8ee91daa30c41c68bf715f23a2c7a48ce71f2e294453f8a7b137230341ca8d2704e235b46c680f31f293dbe5b58dd7019a29447458f491f2d26de5388b931a663a3c7d28e7d1d3230dc63c8dc5194227ac77489d10ed2255424f89ad1daa30c41c68bb119660cdc50a89b717ee2be47458f491ede339c7cb8d8d17b2294453f8a7b137230341ca8d0f1a4e188413880ab1f363074419821d02f23e1c5c58b9f16ce2cbc57d8e7e9f3734ec35083291f42359c7cd8bf30f4e38924dbca1512aa0cdc4d68b6b1bae30340668a511a1e3a2c48a8f969f2b11ec6c94d6d967a23345b349d1893e166c4aa800f13a2318455b8afb160634ec7758cb3183a35b470dcb9f1c35371663c8e99186e371474589eb1dd23e544db8f969f4b2fec74c8c3712aa3d1c6508fa5180e3e547744fa592aa2d347cb4d3394e23b545c98c31071a255474c8d331d163e946508b711a5e3a645388b931a663e946508ed518620e3461b89551ee2350477489c718de339c51a8db718060cdc0058ef1196636345d688d5167a2d9a697ce7d11ba34bc1068be30ed2294c10689551e8e23745b8859b071a2ec45ec89c719ce03ac62b8c4517122fcc3fa8d1f195a321c350832914fe3e8472d8c0511fe0f6c7a58e351afe300c68a4be39f2e26ac03e8be31c2e387c7c28d9718061a5c60b8d8d17122e5c6598b3d1a3e2bac63886a11a0a3fac1568d8f1d7a2cba7d2ce8b1daa30c41c68bfb1d3230dc669856d1c7e25545618ee919ea3e5c6038e7d12aa3a6461b8ac31dd233d47cb8a5517623ed43508bd91f42339c3a589c913d634dc7d28af31a9e11946934c07980e2fbc7494d3394e2166c76a8b9318620e3474c8c3712aa34cc73e8b3b1dde369c4aa8a710b3634cc73e8b3b1f2e2dcc4d58eef17262ec47a38e1718061a5c6978e1915d632ca6d3cca11586125c42e8ee91e0e287c5d58d8c9677255474c8f7b19423d1c69b8b3b146934ce538859b1daa2e4c618838d1d3230dc4aa8f711dd226a469989c71ef6339c51a8ab91942369c2858d371de2275419b800b109631146598d8d182a2eb476c4d3394e23a647778d4119421e346994d419dde272474c8c3714e23dc4774895517ea27ac7dc4b9394e23a645c98d411f5235045c98a71176225545b88fe91a8229c45698a71093e2e4c6a0886d12aa2dc45fa8cd31d3230dc7a18a71093e2e4c6a0886d17e22dec59b8c590f8a2cca62cca5318b22ee46ce4f439dd227ac4fa89bd18de3ee46b78c03131227e47a18fd71be23054651859b0a322f1c6814ad39a6e3dc451a4fe99cfa3d1c2cd8d2f041a2dec5298d910ed23fa4656869b132a003c0d68eef1f2e2ee45c48bd518c2)))) (q (q (ReplayFast.packedGroup 6 0x2b8e57182fb1a0a326c63082a51bd2312c7098beb1d6a32f46018dc4938327047b149a393462552654c2bf19512cf659e8e9c9953294c1068ca899230e346828bcd192230742cd83c91cf239cc259861712122c9c6438aa91a4e2c1400f8205151e2a445418c0d10b1380e5188a331c0529c67998e9a9fa3334c2b68e3f19823a6a799cf3319813d8e65a8e159c2a3d8c7e88a71179e255471d8e99186e3bbc7748cf51f2e2ea4673874b197228ec5278dbf1a6e305444c8af313b22fd270ac9551dde38ec74c8c3714e23f445e78ee919ea339c70a8f9717e23efc6198f63175232e47e18d5d168a30545f989311b2638ec74c8c371dde3ba44aa8cf519ce1d2c7688115071a321c667842919a638942b6876718ed364e69b889917ea10a47688c869e673ccc71f4bf594e23f444aa8e3b1d3230dc7778ee919ea3e5c5f88a551752339c3a58bf51b32364c6138c171d613d8e5388fd1179e255471d8e99186e3bbc7748cf51f2e2fc465c8f631daa057c1758c4d19023d9c7de8c3d071a36346e989eb1a6d2fc674c8c371dde3ba44f58c789ddf29c47e889550d9a3bbc5f88fa31fa13bbe7778f971ac633546a88bab182a2dd46ad838d1df12fc67e886cd14e22fc471d8c1b19722f3c7b189551daa1a6c4ca800f035a317c5b18e6d189a332c7418d5d1aea3e045ac8c15184e3d9c61289bd1aa63bbc5d48a511afa3e7452d89bf1b163d8c5388df11fe62afc5994d8b9b161d4c5ed8c311966305c58b838d13a6397c6a58ccf181a2b7c55f8adb165a30746758e1b1126216474749bd82c629c271dcfd11ec629c471d8df1137a06b46f18c4d1ae926f671d89bd19ae0e347b18df11fa21b345388cb9179e25545b58dd71f462d5c6068eef1f2e335462d8d51175634ac60a8ef716ea28547b38e691d1a32926ebce3b14e23f4465c86cd16d63e8c6eb8eef14a633fc7478cd719a126f67e886cd14e232e45e789bd16ba32640048eef18da33fc5b54e3b9c763b441c64e3b9d3230dc7748e3b199e3f4474c8c371dd226a47778ba917ea29c44aa8c1f1d3230dc77489a91dde29c47e88bcf1726277c1758ab9189a26f464049df93be29c47e8814d197225545e78d471df1307e73e8a1f1b1a27ac60f8eaf18f22cf452a88d5194a26f47584c1f9b8e307a71dc9eb1a6d2e4e5388fd1029a32e44ef8bcf12aa057c6a38ef893bf3f4474c8c371dd226a47778a71197225544ef8edf1b192ae65388f631be23f445e782eb189a320455c8ff2935325544d48a711fa232e45e78f6314be125c7cb8b9313d634dc63c8b4d1dbe0cdc768838d199e38ec6c68e7d175605346df87c102be33947168c43193e32946f887cf1d3d3f464aa8e99186e3f4477789c91f723f447778e9919423d8c5388955023e39147b38df11cd22f44632800918da2d5c5838a711fa23bbc08f8f631be239147b38e6917a231940048c6d16ae3e5c74c8ca11daa3d247478ccf185a0e32583cb070aee3a046678d0107193ee677489eb1f7139167e88eef14e2047c74c8ca11ec625546f88e451d3232845cb80851a65391658385771c8a2d5c7408ccf139e0e325abca530c662d5a722ca71035a378c6268163169d2c1e7e88eef14e2047c74c8ca1160e06b46268de302c62d3a583c44b12aa2dac63e8b070826335c6688e809bc7265453889431fe62ae655f8eda937b3d8c7ac8a709fa33a646508c371fa2271c67389551d3232845b88bf1137a31bc4f58ab91a6e275476f8f471bc62e5c72289eb14e23b3c60f8e9312aa34dc7f68337138e3df4515838c9c8b0e346678e7d180629c47228f7d183d39166c68e451e4a307a7e8cee91fa23c7c7b18a711be2021c0ab8e669e3f25544e38ce71e3e350c64e8c29082639f46678ed1071930a65288a71016e2a8c5ab8995035a31346658c291d462eec7d08d890ea637cc6fd4c9d9ec637c27e8cfd11da20e327e8c9551a6e3d1c4d68c791d3230dc7748a71016e333c73e8fd1132a3ef46c6800b19393d664a18f5919d93c7e5288a71016e3d8c7b38f1f1ec629c47b38a51016e25545dd8bbd17a23b3c598838d19da333c76e8a5114e202dc55189951f422c646c54edd96ae104c3198e809e3f30a40048c6d1be22d5c4aa84130c663a046678ed107193d8e74c8c371ec627e47744f6394e23d8c08f8f1e9ec73d8c4f68c789def333c7478d8d1dee3b727b1cf630aee25546b28f97135629c477781631d3232246508769168e0e345518a531bba1a6c4ca800f035a31b47298cf1189a2d3c62d8bbb177a2efc5e88fa11422310c4aa89ab16e2327c1348b67182e387c03e8b209423363451e8a1100fa3e12508ca1103523f0251ec4a7076e37ea7b1c9551aca3e5c4d58eef1d3232246508b7114e22fc44df8b47071a333c669856d1cfa3a044f98a531c2e30cc6018697064636347b189551e8e29c40b18769071a333c669856d147a2e245da800916c239d469a4b61871a333c669856d12aa3d1c5c48a3b14a629c40b18b710ed2002434a898f063e31b47398e7916c237446ed866315522c8c51d8a3d14e2058c5e28f9f1ab12c8e63b8b230bc2311a591cdfb0c2e321c1a78b229ec7375c7b181ad18ee31345c68bb5976a29c40b1838d199e334c2b68c5b1ed22f4463b8dc9076a39a26e4c95516e237244c68c87170e3f025dac8dd1a65) (q (ReplayFast.packedGroup 6 0x3d1c7718a7116a23cd45b28a52987f083461f8c71158231f2529c59b041a31e45298bb114da11e46c88ca9132a2ee47d08c7913ee3c046764fd196ca27a44fb8ced12aa28cc5188c791a6e3a6c2b68e3f1fa233042cd8b4d0d420ca464d8e31197e0a941e48e471b8a29b46258d7311163c6a6e2cf3513ea37125a6c9551f6a2d3473e85191511312e3cf8ae70d42326c1528c4b1f2637ac5668e349407280c74a4c39987233b27accf5914d935165808d449db73b6c61c8df09d2b3a545ac8daf150234147f34b599d3615b471f8da29f63055c0438e6695032a047508009179a25545198a311a6e29c47f383290b3635340b183c9197e3ec45a68b591a6a2c7473e8a851c1e127c72b4fe79a6e29c47f34e959b5e3a5474d856d1c7e29c46d18ee117622a8c6798ec31fce1a844d88fa11fe627b46f84ee194e22a046828fe6958338d44ca4c39979a08e461c8bdf15823b825efc89b17bd3b865e686a10d2a3b8250dca1b04623f940044c8d9ba62faa707c157010e383a7f3cbcd1fcd3a5674a8e9b0ada38fc6d78a711982368c7958ec3191a317c73e8b7317ee3b0c5e689eb1e7238bc0b1807d16b21a5451e8fc0991b32344f58ee896e725545b98f331b2e27ac717cec31dd23ce46a68e389b2f2e5c6cb4c5f8b362f347478a331462127c6dc86a10652341464d8e2b18be38bc7188cbf0012058c1e48d611a6a39bc5428bc91f76359c5548aeb0baa00a459e8ef31d4e38440ed8b1d189d3a5674a8bf712aa28cc5188f331d3615b471f8daf14e233046d18f5715023b0c2cd8695063e31346828e751c6236e47da8ec71392058c1e48e7d147634d470289cd1d1e300c1918aef1da23242577cbeb15de3c6a4e6c9cd191a318c7cc49cd939a272c70b4e9592aa3ccc74d856d1c7e36bc5388da315023b0c2cd8d051d8e36e47da8e7d13d63ba44d18e95172e365e1da8d969e673ccc74d8cc3138227bc6b74f339e663cfc77a8cc314de36bc5ea8a0513ee37c25eaca3114662f545388fe70d4238c41e48329197e166c4f489f71c8e33b4667c6d90eae37ea7f3c59b12aa3ed47f38b4d1cf93bd674d856d1c7e368a79fcd37198627a46d74a6d94063f02799ca0314de3ccc6618a6d13d236ba799ca6f1e6630744aa8a331462330c79f8ef50d42341471887c10d3e333c69b8f791102125c5f48bd717d636bc7a88ac49e673ccc7b68a6d1cd13cce5378955146628c46618f3319863d8a799cd371e66334c2cd88811f6a1a841948d051c6232fc3e0869f0792125c7238bd71ee639f45f48beb174a287c7748a771ea23822536cc7914a634dc3b48a33146229b45ea859b1dd6083465686a10652326c6308e31197e003c5428a871c8e26e472d88db110a0eac56b8feb1c1529b674d856d1c7e368a7b6ccc313d236ba5a6cf47169a2d427a8c9551f6a341434f8be917d63cd47a88bf71eda0ac47e04cd39d3615b471f8da29e673cfc7bcc59b12aa34dc6d78a711ef239f47a38e3913ea3ba27bccbd518f23f9c64d82a51ef227dc6f84f3f9d3615b471f8da297af2f5c31288331e7d3d8e4f48f62999f330c4f48dae94e3333c5384fd1999e3f42704cccf1e663822562cccf158a3a4c669856d14da34946608a5f1f2e3bec65a8ee91f1e3eb46664e159c2a3a4c5e7861d18f23ef40af8fc5024234dc4aa8a6516d239947678b3516fa325c2b68d251f7e3372740cccf1d013d567aa8e149ec73d8c6678eec94ef333c5628d3914ed36be6678daf1ec537d67688ff11be9268e4d18f1497d72fac6c64e8f999e3a3a74dcccf19a5368e66e8e149a4f2fac6934e7d999e39f263bcc771ec52fa65f48da29987330c74d8ff513e63d9a74dccc31d3627cc7b34ff5999e334c2b68ff51c7e33027facccf1fea25545a78e15199e2fec669856d16f12d3e63c8b4f1d42380c6368c4d1e9a35d473e8f471dc52d3e6678a530ed225544e48163169e3f4c0048c6d1e9a39f47a389af1f313fd64f38d369d37333c669856d1d3638fc6604e9b999e3a6c4aa8ff51c2a333c5fd8cd30ada2de27facce31cfa3fd45378bd11d493fd64f88f3899c726bc7048ce29d4b0f240b18ea5001239d47fa898f1abe0c7c34a8c791d1239fc4ad85a514fa3c8478d8ad51b4937167048ee89d37279c69b4cc3999e3854669856d198638546678cd30ada3a6c7618e3f19b93a6e70a8ccf12aa28cc5188cd30ada3a6c6798f531b893a6e74d8e9d14dd3a6e74d8eb5179a058c7528acf14dd330e6618ec31c7e3372661cccf1d1e31e46618aff1d3a29ba540c0091d422f345404cc3999e3854669856d1c7e337257fcccf19a615b457f8cc313d63ba26e2cccf12aa334c2b68dc5199e3854669856d1c7e337274ec5ef0b06399a537ca21144a3b3274dcccf1c2a334c2b68e3f19b93d4e7a98f6713f23ba466183c902c638fc6608cdd1d362f342cd8d4d1c723d1c73e8fe714de127c1948d05197e00247d88b59150a395a6e2cbcd0b362bfc7508f2d1a0a3ed47f38cbd1cf92bfe667859b179a2554669856d02c635347528009159e341457f8fe7198239f474d8cbd9e8e26bc5a84b29979a2ca275acccf19a615b46618db6959f166c5198a3100121a546828e751c622b3c1e481631a69333e6678beb9da20e325a7c163169d2bbe5f68aee9c2721b41c18507198937a626f884d1cb9) (ReplayFast.packedGroup 5 0x385c5c18b8113422fac54589f913c63e24788822f179a1d2c79d89d708ca27644ea8d27166217b450b8d1314e63dda689cecb1a2636647c88ae705da35542288e7718ed2cc65e68b311ece33b478b8c8317bd3c467ac8f110e1a3ef454b4f8992aa26b45998a6f1d963e247d88cb305f62b8c6c24ce999d238fc6604e3594062f647df8a551fbe2a2c5d889551d3615b424f8db90d42326c7d08403054a28f471a8179052e37e46da8c151be228b471f8cc0945b3a6c2b68f2d145a32345b88a6f172e315a646ce3913f23ba2516c9c71d8227e47744e35966629bc71a8e8b005228b46464a33940628cc30e8d0894672f4c682831500121f043508a3314622ec45518d4d1c022ea4769861d1e0e3f0c4818d9b1f0237845f68dfa96532ccc5378f891e5632cc59489ed1d953eee52f8e5518aa08ac26f8fbb1bd228343378e06944f3a6c2b68b71010a03ac5138a1b1eca3a4a50dc4e5143631da66cca030c3a2ea466c8fab191a3a2a61ccb311ece30e26dbc9c71d8236da575ca031d1e2a2c74d856d15d63cf45988e3f140636e40bc849f052e326c2018db5182a3efc7ef89551d3615b479689eb1dd238cc71c8b71172e315a79ecaeb1d1e3a6c2b68f3d1c7e330279eca03138e3cf45018abf147a29b424f8eb919da05e414b8db91936100c6da8d05062a0ca462a8fbf0b362a2c606860519f53cf624f8eb919da2a2c55f8a3d14da3cf40bc82971b72326c2018db5182a0ca462a8fbf1fbe3a6c2b68f2d13d63ba47608e3901d6366460c82711a4e12dc11584df1bc933ee67d8d2704d208ac26f8de91f7637943378dec947b36e43508a3d1ad5345674d856d1c7e368a719c9c7140633046d18ec11fbe3ba2575cbd9140636e43508bb11d1e29547d08e3515d617547198d15097e29fc7374a5f94be280a4e3c9c7140529865308a0297b32f645014a6394c6280e50189ef15ba2cb47998b431b5e1da463c863312aa3a6c2b68c3b1d423cb46368f4d1bb232f473e4f3393ce280a5a1ca0313ce34da596ca0313e63b2a56ecadd140625545968b4318f22b9c7998a33146236bc5108a251f222e5460e86f51cfa04d457482a50a863b7c7308a7917d6058c1e48ae514d6399c53e8c34972b3e4474d856d12aa280c7998e3f198231e45738a3314622e546718e7d1cc604d457482a51cc229e44ee8edf02c60f245fc8beb11b62b941288e669687279c5014e638df21f3c61a4b2d9406279c69b4add940627cc7654ae197622b8456e8b2d054a326c5a18e629d73146444d8eb91bf1280e5018fd11d3615b471f8da29fa327a463c8fd11d3615b471f8cc11586255469b8f711cfa))) (q (q (ReplayFast.packedGroup 4 0x280c52f829712b629544aa8edf17d623541348ecb1cc62b9c09a8df9080a150c42d81dd1cba27f46628e1318aa39541158de50526381a6b6c95513e63b2c6b68a03026a2b9c59988d5175a29bc5e882df06b2152463a4a6f94de32dc6598e631d3d35b676f8bea9d3f3a7c6b64e359a2a279c69b4d159b5e280c52f89551d3615b468a8e3514063454545895515d633cc7408e9b0ada38fa740ccc11d02280c6798db90d4238ac5d38329093e25542cd8fdf15163a6c2b68f2d179a2afc0bc8a3d1f76349c4f68c3919b23d646e98beb13d63ba47d5852704e2285c04280eb144e366467688a11a893eae71c861d1f553d667ac8eda99b3271c76089eb1dd12f365018db91a0a1a8424f89550b363f7c5458bcd1d3615b47968b3314de336476b89ed1d9627ec75f8d2714c6289c4f58daa94c7298c5308f591d523a2a76bca03138e25542cd8b33151629bc66c8fdf1d823ba476b8c6f1efe27e419b8f591d163cac6b54e819cfa3a045948abf13d6280c7ef8a8b179a3a6c2b68f2d1dd2268c71c8a331a3d2bae5018d1515d639f47478fbf1fbe2a2c4aa8e9b0ada29bc6db8e9b0ada3cb46a18e3913d63ba26dbcdb71c7e330271acd3718f23efc71a8e7d1e8e32846748a0312aa26b471a8e7d09d23f7c74d856d1e5a3efc7a38e391dd2) (ReplayFast.packedGroup 3 0x333c63d8d991696276c3108b9917223b3264dcc9b054a2a745718e0a9d7327a46d74ae7940629545738eb90a3204d44dd8ae10d420ca464d8e0b054a3bcc6bc8e5e9a2b36bc68a8c791a6e3a6c2b68f2d1c7e368c71c89c71b5e280c6008a5f12aa3a6c2b68e3f19823b7c5f589f51e8e2dc47748e7d1d82127c4118fd718ee336c3508d05193638b46218fbd020a100c64f8d9e9c7338e44fa8ee89a2b27a46d74c01980236be6d78a0312aa345471a8d6d1dbe2fac4f38c791c2a280c4aa8e9b0ada3cb46b68e7d1e8e38e44f98edf17d63b2c4f88ee9016e37045ab4d6d9ada31e474d856d17f63d526b6cd6d13e6)) (q (ReplayFast.packedGroup 2 0x31e663c89e91b5d3ae675c8c791a2a3a6c2b68e3f1b46166c4408e7d1d3615b471f8b65138d39f673e8ae716ca36bc4fb8cec938f280c5ec89c71b5e34546d18fb51a0a1f045d88eb918f229543508fa10b363dec4408bd31982255469b89ad14da0f3c6fa89e313ea27dc4e28ee919da3b0413b8c9b184e) (ReplayFast.packedGroup 1 0x3ae44f78dae9d733ae474d856d1c7e36bc5b289e91a6d38fe71f8da296cb2d945018bd91b5e1da45288c7919e63bf461f89f719d9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x180000000008000000840000000040402000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x180000000008000000840000000040402000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b24 : plus l z d 24 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ _s 23 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j4.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ _s 32 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b51 : plus l z d 51 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j0.mp) (eq.mp a))
  have b53 : plus l z d 53 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 53 = true ↔ _s 52 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j5.mpr trivial)
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j2.mpr trivial)
  have b88 : plus l z d 88 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 88 = true ↔ _s 23 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  exact peel_all [8,34,49,58,66,102,107,135,175,176] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b24,b29,b33,b51,b53,b67,b87,b88]) rfl
