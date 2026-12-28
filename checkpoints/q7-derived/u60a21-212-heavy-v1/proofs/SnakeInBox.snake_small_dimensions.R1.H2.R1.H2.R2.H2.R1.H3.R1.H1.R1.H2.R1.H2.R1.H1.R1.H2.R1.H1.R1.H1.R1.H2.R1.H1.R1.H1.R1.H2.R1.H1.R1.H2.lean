import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 52642485)) (leaf 1015176725534081272640691126410)) (.fork (leaf 1129066605497276867736515969096) (leaf 4473289))) (.fork (.fork (.fork (leaf 4506029) (leaf 66528037642313)) (leaf 56138415)) (.fork (leaf 76425118900227) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 16084304263614980227)) (leaf 130304007577645)) (.fork (leaf 140204578660475) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 53975463)) (leaf 96218744414255)) (.fork (leaf 35737953558581) (leaf 16476112489837125755))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 438945358537)) (leaf 443509318355)) (.fork (leaf 42686259806) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 437468783299)) (leaf 46440415236)) (.fork (leaf 55073325) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 1247920940039705221737177874552)) (leaf 53332689952847)) (.fork (leaf 1005271995260933923337441165334) (leaf 26941055115281))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 5021748)) (.fork (leaf 1064700371365736244199323451438) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 727958917284696616160911966214)) (leaf 98416693764227)) (.fork (leaf 453979579121) (leaf 53401953))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4506057)) (leaf 5218380)) (.fork (leaf 655) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 649)) (leaf 461765157637)) (.fork (leaf 35737416622125) (leaf 58384657))) (.fork (.fork (leaf 122) (leaf 52228882915351)) (.fork (leaf 114912858284177) (leaf 53332555735117))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 72019286745091)) (leaf 4530727)) (.fork (leaf 575) (leaf 39192829977))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 4407695)) (leaf 435857973953)) (.fork (leaf 4432411) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 88521357615247)) (leaf 95115071070253)) (.fork (leaf 129207986053219) (leaf 4473271))) (.fork (.fork (leaf 55614063) (leaf 124805778268291)) (.fork (leaf 4407703) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 70926621089889)) (leaf 48934106603603)) (.fork (leaf 54663675) (leaf 137997098901611))) (.fork (.fork (.fork (leaf 42817151055) (leaf 138005287166179)) (leaf 53331750412365)) (.fork (leaf 53332287348809) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4366867)) (leaf 53330676293649)) (.fork (leaf 1079557465668652625655670014100) (leaf 89619526868995))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 4489665)) (leaf 440690401997)) (.fork (leaf 80823433846787) (leaf 58384687))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 107212249784323)) (leaf 127008023060679)) (.fork (leaf 457201197817) (leaf 44025258081))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 51129505521691)) (leaf 4309293)) (.fork (leaf 55530505150469) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 134705544192197)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4522497) (leaf 125906229502117))) (.fork (.fork (leaf 44535523156041) (leaf 26941189365777)) (.fork (leaf 4407759) (leaf 708149458509379421723259224078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 127007486189767)) (leaf 911196408632676376074215096368)) (.fork (leaf 469013799703) (leaf 133))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 132506252353737)) (leaf 67626341195803)) (.fork (leaf 4522457) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4563499)) (leaf 70927023743073)) (.fork (leaf 124805644050563) (leaf 41743278143))) (.fork (.fork (leaf 4538769) (leaf 1247920940039705221737177612408)) (.fork (leaf 4522421) (leaf 478275953455))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 1178586625400023222798062420060)) (leaf 16480616639220310139)) (.fork (leaf 99515801968661) (leaf 4424081))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 85218258296859)) (leaf 119311441764553)) (.fork (leaf 4440461) (leaf 53614971)))) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 4366867)) (leaf 112707257376845)) (.fork (leaf 95117218521101) (leaf 123708011454621))) (.fork (.fork (leaf 88521357598865) (leaf 53746059)) (.fork (leaf 123705863938193) (leaf 4588003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 57072417)) (leaf 114909770817677)) (.fork (leaf 56548065) (leaf 4358465))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 66524279119897)) (leaf 69823350956087)) (.fork (leaf 100617059360903) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 445120127705)) (leaf 131407277777123)) (.fork (leaf 50601672770) (leaf 13745036271623))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 44535120011273)) (leaf 136904835915977)) (.fork (leaf 57449295) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 22541666164743)) (leaf 58006419)) (.fork (leaf 100617059377319) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 141303419248833)) (leaf 831958574674898568059919368264)) (.fork (leaf 130) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 97318390292525)) (leaf 52231030431771)) (.fork (leaf 57613155) (leaf 5014111))) (.fork (.fork (leaf 136901614280873) (leaf 467805692693)) (.fork (leaf 139100905971885) (leaf 1238016210762704572061983604852))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 76424849481731)) (leaf 139103322218701)) (.fork (leaf 53205321) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 129207850852451) (leaf 29139004465157)) (leaf 4456945)) (.fork (leaf 473577759523) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 139104664461493)) (leaf 114912858317001)) (.fork (leaf 45636067449) (leaf 4440549))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 57731139264581)) (.fork (leaf 940910596906454227163330347068) (leaf 123709085573325))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4555237)) (leaf 53332555767885)) (.fork (leaf 34636696870935) (leaf 466194883345))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 7129)) (leaf 57269049)) (.fork (leaf 101716973658265) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 62125695688749)) (leaf 452368769771)) (.fork (leaf 96210556149775) (leaf 29140078338053))) (.fork (.fork (leaf 31339772813353) (leaf 55777923)) (.fork (leaf 29140078370853) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 53, 113, 117] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(limitC h true)⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 7, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 44531361898505)) (leaf 140204578857083)) (.fork (leaf 1252872095844639916863203786938) (leaf 4440517))) (.fork (.fork (.fork (leaf 4506097) (leaf 53332555702301)) (leaf 4473301)) (.fork (leaf 16079734143533146123) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 96211495673871)) (leaf 4456879)) (.fork (leaf 911196409186092210184164016208) (leaf 463107498759))) (.fork (.fork (.fork (leaf 450892194535) (leaf 841863304062557166928214392852)) (leaf 68725718491165)) (.fork (leaf 56531679) (leaf 100615985504407))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 46574649350)) (leaf 639)) (.fork (leaf 55528894341157) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 56367819) (leaf 56515293)) (leaf 55433817)) (.fork (leaf 138003407855771) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 121510330736797)) (leaf 4456953)) (.fork (leaf 4456905) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 4440533) (leaf 681)) (.fork (leaf 105015105904807) (leaf 47830836387863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(monoC true 21 6 (by decide))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1084509830141125496230477217846)) (leaf 67627146567723)) (.fork (leaf 4210971) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 1158785629363652716749034913876)) (leaf 16476099295160590435)) (.fork (leaf 30238247673863) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 56875785)) (leaf 101717107974313)) (.fork (leaf 693292364427837485998026178580) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 138003407790235) (leaf 130307497681093)) (.fork (leaf 35736342732817) (leaf 119311441666247))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 469148033815)) (leaf 46843117578)) (.fork (leaf 1247920940039705221736103870584) (leaf 4522489))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 871577492225609516479219892256)) (leaf 54335955)) (.fork (leaf 52883652708) (leaf 13745036271621)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 53331750412305)) (leaf 70926889394241)) (.fork (leaf 1228113899115946189564484649072) (leaf 51132995575837))) (.fork (.fork (leaf 67626206978075) (leaf 40133315338245)) (.fork (leaf 4497955) (leaf 53332690001999))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 911196409186092210183895384112)) (leaf 46732801122309)) (.fork (leaf 130307497500845) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 136905775063223)) (leaf 136901614280857)) (.fork (leaf 105015642808479) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 461630923525)) (leaf 1158785629363639204299945443412)) (.fork (leaf 70926889607261) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 1030033818471898054197563752480)) (leaf 891386950410734484999266435112)) (.fork (leaf 4342093) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4489713)) (leaf 136905775440087)) (.fork (leaf 444985893593) (leaf 135804653068439))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 1228113899115955198962762645616)) (leaf 54680061)) (.fork (leaf 4424105) (leaf 119311039013063)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 58384737)) (leaf 103915996995637)) (.fork (leaf 4588017) (leaf 56335047))) (.fork (.fork (leaf 136905372803241) (leaf 53002939)) (.fork (leaf 35737416605737) (leaf 95118293082253))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 62127843434573)) (leaf 53332690001951)) (.fork (leaf 623) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 120406926254107)) (leaf 53582199)) (.fork (leaf 53959077) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 30239724216359)) (leaf 985462536780692576485103419406)) (.fork (leaf 15940171481205268579) (leaf 4243757))) (.fork (.fork (leaf 139105067229307) (leaf 132507191861423)) (.fork (leaf 103915460059181) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 4358445)) (leaf 40134925950983)) (.fork (leaf 1168683104938148213610415063128) (leaf 4587979))) (.fork (.fork (.fork (leaf 476933612333) (leaf 123709085573321)) (leaf 121510062301261)) (.fork (leaf 85214231748619) (leaf 1005271996146404661023355322390)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 1064700371882249584611597336622)) (leaf 4555235)) (.fork (leaf 4309329) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 4522493)) (.fork (leaf 645) (leaf 1049828770395719859609753681960))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 136904835670185)) (leaf 58384717)) (.fork (leaf 58384665) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 53598585) (leaf 57629541)) (leaf 74225826193411)) (.fork (leaf 85214097530891) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 53332287348821)) (leaf 822024830477183337389646970892)) (.fork (leaf 53008689) (leaf 62129856700463))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4407779)) (leaf 123705863905425)) (.fork (leaf 132507057627309) (leaf 96211495690287))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 1218209169838954549289179250796)) (leaf 43432789811215)) (.fork (leaf 647) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 132507057823917)) (leaf 1119161876109595754168954421316)) (.fork (leaf 4325725) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 4440501)) (leaf 95111044505643)) (.fork (leaf 136904298930329) (leaf 96218744414351))) (.fork (.fork (leaf 4424109) (leaf 62129722466349)) (.fork (leaf 99517413531813) (leaf 88521223397525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(monoC true 27 8 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 31, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 127008828350631)) (leaf 105015105675311)) (.fork (leaf 851768033450251791294590943256) (leaf 54483429))) (.fork (.fork (.fork (leaf 4489723) (leaf 58384705)) (leaf 89620063739907)) (.fork (leaf 88521223397517) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4407755)) (leaf 136905372803301)) (.fork (leaf 4489725) (leaf 53328528777233))) (.fork (.fork (leaf 4342109) (leaf 742796666782183246296282071052)) (.fork (leaf 139103053652125) (leaf 70927023743041))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 130306155323469)) (leaf 45631544647683)) (.fork (leaf 48051224604) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 43756789853) (leaf 458677773053)) (leaf 5218911)) (.fork (leaf 473846227747) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 69823216607263)) (leaf 53332287332425)) (.fork (leaf 437334549187) (leaf 22541666230281))) (.fork (.fork (leaf 22541129293831) (leaf 138005152948451)) (.fork (leaf 40134925950981) (leaf 55237185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 66526963769429)) (leaf 132505178546321)) (.fork (leaf 7194383321030331514884) (leaf 114909770817679))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 53762445)) (leaf 54122937)) (.fork (leaf 11545476112387) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 127005338443943)) (leaf 629)) (.fork (leaf 99516339658901) (leaf 1267728283084220669928156954752))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 585)) (leaf 43488321625)) (.fork (leaf 1267728283084202655529647472768) (leaf 132506252353741))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1267728283084220674327277469824)) (leaf 4440573)) (.fork (leaf 4334095) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 4407727) (leaf 119311441666201)) (leaf 72018749874179)) (.fork (leaf 140204713140347) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 97318389293101)) (leaf 56892171)) (.fork (leaf 132503030833297) (leaf 62127843418185))) (.fork (.fork (leaf 44964896879) (leaf 1064700371882245078263190896686)) (.fork (leaf 96217938911367) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 1257824460501553204927940493436)) (leaf 52822711)) (.fork (leaf 822053845287203943693542834188) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 4563499) (leaf 125909316690019)) (leaf 40133315338247)) (.fork (leaf 583) (leaf 4972590)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 577)) (leaf 58383297)) (.fork (leaf 1143928535577249675705230868558) (leaf 55417431))) (.fork (.fork (leaf 49796268086) (leaf 127008828055651)) (.fork (leaf 55401045) (leaf 4456951))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 42334217674757)) (leaf 955748349207967563039883952259)) (.fork (leaf 140203907735727) (leaf 4456897))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 1262776220732490710621275799678)) (leaf 141304224751809)) (.fork (leaf 665) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 26940249612297)) (leaf 123709890928845)) (.fork (leaf 52212482138) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 43085619283)) (.fork (leaf 827006209981051255601953816590) (leaf 124807791796355))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 35738356146207)) (leaf 124808194449539)) (.fork (leaf 51407077454) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 99509896421429)) (leaf 25839664226311)) (.fork (leaf 458543538941) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 15971647750865510403)) (leaf 4358529)) (.fork (leaf 131403384741935) (leaf 734096635537178628))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4473257)) (leaf 99513654550581)) (.fork (leaf 792339658304644129070137081888) (leaf 4440541))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 141303956299993)) (leaf 439079592649)) (.fork (leaf 136905641205941) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 54352341) (leaf 140200551833759)) (leaf 41877512257)) (.fork (leaf 121506572230797) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 35736342732825)) (leaf 250)) (.fork (leaf 464449839883) (leaf 132506789404873))) (.fork (.fork (leaf 53017886822) (leaf 4210983)) (.fork (leaf 127008023044231) (leaf 55531042054213))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 66524279136309)) (leaf 45501833335)) (.fork (leaf 461496689413) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 4588005) (leaf 118207768879239)) (leaf 87421577486363)) (.fork (leaf 48856629288) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 133606435217507)) (leaf 111610833232003)) (.fork (leaf 66527500738601) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 4407791) (leaf 452771472107)) (.fork (leaf 822053845287203943693542785036) (leaf 132506789388489))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 62126769446957)) (leaf 114912724066449)) (.fork (leaf 58384725) (leaf 58384765))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 33538661785629)) (leaf 96218610196615)) (.fork (leaf 455456154355) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 124806046703747)) (leaf 67627280851043)) (.fork (leaf 4227417) (leaf 99513654517813))) (.fork (.fork (leaf 107211712913411) (leaf 136903761928345)) (.fork (leaf 4587977) (leaf 139103322218709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 35736342749209)) (leaf 464718308107)) (.fork (leaf 16480603444543774819) (leaf 56711925))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 43433863536647)) (leaf 26939175854089)) (.fork (leaf 138004481728715) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4424089)) (leaf 4522491)) (.fork (leaf 4522451) (leaf 1138976170883411369896294056012))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 30239724199943)) (leaf 141304358985919)) (.fork (leaf 437603017411) (leaf 4489709))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 1138976170440675999679115264076)) (leaf 1143928535060736335292688089166)) (.fork (leaf 113811198697607) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 42145980485) (leaf 66528305913909)) (leaf 792339655980340863884071403552)) (.fork (leaf 4497955) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 1049843277800703140339202981928)) (leaf 134705544077493)) (.fork (leaf 641) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 70926889525313) (leaf 4473223)) (.fork (leaf 141304358772929) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 1143928535577249675704961974350)) (leaf 55253571)) (.fork (leaf 42334217707533) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 140203907735783)) (leaf 31339772813337)) (.fork (leaf 112711552868493) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 85221748859011)) (leaf 140200686117039)) (.fork (leaf 4407767) (leaf 95119232573485))) (.fork (.fork (leaf 4571561) (leaf 114912858317003)) (.fork (leaf 72019286728707) (leaf 138004750229731))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4440571)) (leaf 123705863954577)) (.fork (leaf 99509896388629) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 54499815)) (leaf 35736342700049)) (.fork (leaf 70926889525345) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 12644987756547)) (leaf 4596271)) (.fork (leaf 123709085556881) (leaf 43354087511))) (.fork (.fork (leaf 17043571204103) (leaf 475322802985)) (.fork (leaf 457066963705) (leaf 4473337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933166587913) (leaf 67627415068771)) (leaf 1247920940039705215139034103928)) (.fork (leaf 732911281978543932467369525284) (leaf 58384695))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 123705863938201)) (leaf 140204444672231)) (.fork (leaf 70927023611969) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 105015105904783)) (leaf 67627683438675)) (.fork (leaf 53332689936415) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 48453926946) (leaf 55531042086981)) (leaf 136905641074869)) (.fork (leaf 1129071441495703231432567619656) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4243741)) (leaf 4407783)) (.fork (leaf 70925010313297) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 1129071441495734758279226654792)) (leaf 4268551)) (.fork (leaf 57729259741193) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 117110136348821)) (leaf 55056939)) (.fork (leaf 99509359501333) (leaf 476665144109))) (.fork (.fork (leaf 4588021) (leaf 698225385127853240133640929290)) (.fork (leaf 53331750395977) (leaf 140203773255855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 66528037642341)) (leaf 57088803)) (.fork (leaf 1064685864255900868649226977326) (leaf 131405532487823))) (.fork (.fork (.fork (leaf 58384681) (leaf 836910939368709853920291733522)) (leaf 136903762026697)) (.fork (leaf 4210975) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 34636696870927)) (leaf 85214231765019)) (.fork (leaf 58022805) (leaf 53188935))) (.fork (.fork (leaf 134702591025205) (leaf 172)) (.fork (leaf 615) (leaf 7147429601283))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 53221707)) (leaf 120407194820635)) (.fork (leaf 64328477483107) (leaf 451160662759))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 136904835899561)) (leaf 56351433)) (.fork (leaf 141302345244833) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 46173003905)) (leaf 96218475782191)) (.fork (leaf 631) (leaf 472235418401))) (.fork (.fork (leaf 57465681) (leaf 4424141)) (.fork (leaf 57645927) (leaf 85222151577731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 131403384938543)) (leaf 54876693)) (.fork (leaf 1104319288916514748262704726078) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 455724622579) (leaf 140202699514015)) (leaf 4505997)) (.fork (leaf 58399683) (leaf 133606166782051)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 53331750395921)) (leaf 87421443301511)) (.fork (leaf 134706081079523) (leaf 97318524526737))) (.fork (.fork (.fork (leaf 4440523) (leaf 103916265447477)) (leaf 55827081)) (.fork (leaf 106114751783085) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 97318390276241)) (leaf 4555181)) (.fork (leaf 58203051) (leaf 55990941))) (.fork (.fork (.fork (leaf 57285435) (leaf 99517815234611)) (leaf 58384669)) (.fork (leaf 4555177) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 138005018534011)) (leaf 131407143362735)) (.fork (leaf 22541129293829) (leaf 54319569))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 8246941245443)) (.fork (leaf 5014110) (leaf 1030033819615609698665949691936))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4489645)) (leaf 965653078595662189055595044870)) (.fork (leaf 53330676293661) (leaf 56498907))) (.fork (.fork (.fork (leaf 4227393) (leaf 47380054034)) (leaf 106113677910169)) (.fork (leaf 99517816021045) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 123708011454617)) (leaf 4407799)) (.fork (leaf 443643552467) (leaf 4440469))) (.fork (.fork (leaf 4571585) (leaf 48185458718)) (.fork (leaf 1119166712108040132263515553860) (leaf 53331750363153))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 454113813233)) (leaf 136904298930377)) (.fork (leaf 1134023806189555049689116655690) (leaf 47830433718279))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 53332287348761)) (leaf 1064700371882249584611865968782)) (.fork (leaf 871577492225609516479488393248) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 86322064891931)) (leaf 599)) (.fork (leaf 1158785629363652716749034520660) (leaf 66528440148023))) (.fork (.fork (leaf 53565813) (leaf 43432789794823)) (.fork (leaf 4506061) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 45099130993)) (leaf 4440531)) (.fork (leaf 4292909) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 4588033)) (leaf 455590388467)) (.fork (leaf 132506789388457) (leaf 140204578791547)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 70927023808609)) (leaf 141304224555201)) (.fork (leaf 57105189) (leaf 4342033))) (.fork (.fork (.fork (leaf 4424185) (leaf 4555257)) (leaf 38655893521)) (.fork (leaf 80814775779332) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 123709085556937)) (leaf 35737953542169)) (.fork (leaf 827006209980988204657079271438) (leaf 57826173))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 4260113)) (leaf 24740957888517)) (.fork (leaf 1223161534459014884902752075886) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 53025075)) (leaf 1049843277800734667185996464168)) (.fork (leaf 120406926319643) (leaf 54628696190))) (.fork (.fork (leaf 4587973) (leaf 96217938927759)) (.fork (leaf 141304358985975) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 5218508)) (leaf 56171187)) (.fork (leaf 128107132035269) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 51809779796) (leaf 135805726941411)) (leaf 139104127393965)) (.fork (leaf 4424129) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 64328745918563)) (leaf 653)) (.fork (leaf 127007083520135) (leaf 57252663))) (.fork (.fork (leaf 112706183635021) (leaf 117110136316053)) (.fork (leaf 114912724033613) (leaf 16084238292916330507))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 141304224686305)) (leaf 4260161)) (.fork (leaf 1049843277800734667185862017064) (leaf 4456873))) (.fork (.fork (.fork (leaf 53926305) (leaf 657)) (leaf 62128917192781)) (.fork (leaf 100615985488007) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 140204310323383)) (leaf 85218258313243)) (.fork (leaf 4506031) (leaf 38521659407))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 68725987057741)) (.fork (leaf 52229017165851) (leaf 40266702889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 112705378295821)) (leaf 129208120270947)) (.fork (leaf 120407060602907) (leaf 47245819920))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 643)) (leaf 671)) (.fork (leaf 132505178595533) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 673482905652448238364382052364)) (leaf 51944013910)) (.fork (leaf 117111747322053) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 4571523) (leaf 473711993635)) (leaf 15976151900248694787)) (.fork (leaf 1228113899115955198964373258352) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 123705863954585)) (leaf 4538785)) (.fork (leaf 44535388905489) (leaf 4407751))) (.fork (.fork (.fork (leaf 435992208065) (leaf 57432909)) (leaf 4301323)) (.fork (leaf 58384761) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 72018481422339)) (leaf 4596271)) (.fork (leaf 88521223381137) (leaf 124801751228515))) (.fork (.fork (leaf 18143082831881) (leaf 88521357615255)) (.fork (leaf 68726792233005) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 57990033)) (leaf 40669405231)) (.fork (leaf 1178595087991454503741959667804) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 464584073995)) (leaf 1138976170883411369896696709196)) (.fork (leaf 1030033819615609698666218127392) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 827006209981051255601953849414)) (leaf 445254361817)) (.fork (leaf 56187573) (leaf 51272843340))) (.fork (.fork (leaf 95111044505613) (leaf 4489627)) (.fork (leaf 138004481663099) (leaf 140200686117023))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 114912724066501)) (leaf 106114751766673)) (.fork (leaf 4530727) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 127005338427527)) (leaf 822053845287149898848545570828)) (.fork (leaf 136905372803273) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 141304358904033)) (leaf 4571537)) (.fork (leaf 4588027) (leaf 440556167885))) (.fork (.fork (leaf 42682916941) (leaf 4235779)) (.fork (leaf 53778831) (leaf 58384753))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(endC h 55 true (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 56154801)) (leaf 98)) (.fork (leaf 130303739125805) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 22541666164741)) (leaf 4440493)) (.fork (leaf 70926621089897) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 140204578889967)) (leaf 469282267927)) (.fork (leaf 53330676293663) (leaf 139104127590573))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4456849)) (leaf 4522419)) (.fork (leaf 86322065793051) (leaf 135805324288227))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 87421577420827)) (leaf 1084509830362490931464203714614)) (.fork (leaf 53795217) (leaf 442032743119))) (.fork (.fork (.fork (leaf 4456857) (leaf 87421711769627)) (leaf 4506085)) (.fork (leaf 593) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 5021876)) (leaf 137996964552795)) (.fork (leaf 4432411) (leaf 141304358985967))) (.fork (.fork (leaf 96210421899303) (leaf 15935667331822084195)) (.fork (leaf 58186665) (leaf 466060649233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 118209782145159)) (leaf 70926620958785)) (.fork (leaf 62125695672361) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 141304224768237)) (leaf 1129071441495734758279361364040)) (.fork (leaf 56908557) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 4522395)) (leaf 55958169)) (.fork (leaf 96214716899371) (leaf 4334095))) (.fork (.fork (leaf 40132468775) (leaf 125907840344261)) (.fork (leaf 434515632827) (leaf 85214097530899))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 67627817787491)) (leaf 4407743)) (.fork (leaf 127008828317795) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 4407775) (leaf 106115288703129)) (leaf 113811198828687)) (.fork (leaf 1059748007188411278803332268172) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 443777786579)) (leaf 4489727)) (.fork (leaf 68727597867061) (leaf 4440499))) (.fork (.fork (leaf 132503030849709) (leaf 106113677893785)) (.fork (leaf 99509627953173) (leaf 134702859460661))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 1163730740281207899548793618518)) (leaf 137997233119347)) (.fork (leaf 792339658304644129070137147440) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 4440525)) (leaf 1143928535577245169356555534414)) (.fork (leaf 96218744217647) (leaf 137997233119339)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 58219437)) (leaf 436126442177)) (.fork (leaf 14844279480323) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 4538779) (leaf 138003542139035)) (leaf 85221614641283)) (.fork (leaf 123709622493385) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 119311307448473)) (leaf 69827243532351)) (.fork (leaf 132506789404841) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 89619258433539)) (leaf 4407803)) (.fork (leaf 95111849844781) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 125908377215173)) (leaf 30238650343447)) (.fork (leaf 53332555767837) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 35738356211743) (leaf 141304358969537)) (.fork (leaf 54303183) (leaf 4473305))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(monoC true 30 11 (by decide))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4522453)) (leaf 35736342749201)) (.fork (leaf 105014032031895) (leaf 124802288148579))) (.fork (.fork (.fork (leaf 54696447) (leaf 54843921)) (leaf 106114751766697)) (.fork (leaf 101716972740661) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 99509359386645)) (leaf 105015105904687)) (.fork (leaf 136905775308983) (leaf 24740957921293))) (.fork (.fork (leaf 4506083) (leaf 55024167)) (.fork (leaf 24740152582149) (leaf 127004935774343))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 625)) (leaf 4325661)) (.fork (leaf 4440475) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 70926889590881)) (leaf 35737416605713)) (.fork (leaf 35738356211759) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 106115557138605)) (leaf 911196409186092209084383756336)) (.fork (leaf 128108608643271) (leaf 139104933028021))) (.fork (.fork (leaf 4424177) (leaf 66524279119913)) (.fork (leaf 138005018599603) (leaf 50064736314))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 443375084243)) (leaf 44535388905541)) (.fork (leaf 4473317) (leaf 42414448713))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 4465183)) (leaf 1084509830362490931463398277174)) (.fork (leaf 136901614297269) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 136904835915945)) (leaf 138004616012003)) (.fork (leaf 141304358969569) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 58384741) (leaf 4538755)) (.fork (leaf 54532587) (leaf 53385567))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 58384671)) (leaf 1138976170883411369896697167948)) (.fork (leaf 106113677861009) (leaf 4227421))) (.fork (.fork (.fork (leaf 4587983) (leaf 1105924)) (leaf 1178595087991454503742496538716)) (.fork (leaf 105015105871919) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 112707257475149)) (leaf 139105067163771)) (.fork (leaf 29138736029701) (leaf 55810695))) (.fork (.fork (leaf 135805190037703) (leaf 62128917192783)) (.fork (leaf 54494462076) (leaf 133605898084451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(monoC true 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 140202833862863)) (leaf 87420906365063)) (.fork (leaf 106115691372719) (leaf 478410187567))) (.fork (.fork (.fork (leaf 55450203) (leaf 633)) (leaf 125909315919971)) (.fork (leaf 133605897822307) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 55040553)) (leaf 53942691)) (.fork (leaf 53823291506) (leaf 141304224751857))) (.fork (.fork (leaf 57056031) (leaf 69825498701855)) (.fork (leaf 39033266823171) (leaf 55974555))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 128107668906181)) (leaf 58384685)) (.fork (leaf 44) (leaf 437737251523))) (.fork (.fork (.fork (leaf 826977195171021643198180671502) (leaf 980510172086854270676569718796)) (leaf 476799378221)) (.fork (leaf 635) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 4522401) (leaf 4268551)) (leaf 132506789159081)) (.fork (leaf 141303956250817) (leaf 1168690358751333830316596068440))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4440451)) (.fork (leaf 132507192058031) (leaf 109411541508227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 7] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ba5cdcb8b0cae08a45ccc90d172f14944a04b9590e60eda5c9c9b904252e465b184ff06ce0cf40508a0b02fa17bc1094b8f96fe0c9405786e70cae14942d5894115222e361148b8b91b62e2c4cf89a110b211e403c842c97172d5440080e10e6601e442c89a508f12da65c28b7f171212fc48685250f8e02bc5af8941045201e45b48479139e2a2c13a4b698be212fc4868525015e1f1c5b44b8996fe2e143e384bf015e274c4ec8b8784ea2a1c2d54b858be22dfe0f58b838f3e08a446d8b81170626844d28b7e97072e0c14a86b30f3e0bd4114892b00f2298c23c4b8381c210b44008b55133e216452d8a5d08f224ac2e282f50d652e064d189a716ff257c5aa885916fb1ccc4004b7b892e1ce25bcc3e7064a03e436589630a8a033445f80dd0fdd2dce1f38a93151a2dca5bbc2bf16820bb25bac8090ad221e439c8b6a96e7260401a859116e316ac4e7827496df0edc23c4b6d829610cc2e4849716d70de457281dc96d316ac5af8a91128211e4114807896cf08ac02c4b6591ae2d825b1c5c116c31b241e54b5f96be273c4eb8275151224aa5afc5ab150e2a3c13a89d112552d761ef8b330db52d6e5ad8b3514960f7a5adca29057d2d664478b5792d20c2a5aac6310a812d4e0b384dc96a3225c26e4b4f8b0613725a6c6d709b92d2e1ed84dc969324dc26e4b478c2a13725a2c21909b92d0e26e83a703412d0626e88cb03412cfe26e828103412cf626e871b03412cee26e841903412ce626e87eb03412cde26e84df03412cd626e81a503412cce26e834d03412cc626e83ef0e2d2cbe26e80b50e2d2cb626e89110e2d2cae26e85f50e2d2ca629d85b2964f08142d94b258d2e16ca591c3950b652c8602785b2963f25542d94b1d8e2e18a426e4b1b8e2e0c0c26e4b198e2e1e8c26e4b178e2e127c26e4b15906a1c5a589c1df0e2d2c4601e8716961f24ec38b4b0d8c361c5a585c2ef0e2d2c263cb8716960f122438b4b0591a21c5a581c5b90e2d2c06145871695ff1c8c38b4afd8cde1c5a57dc717067e105a57cc7170fbe105a57bc717117a105a57ac7170b5a105a579c71704ee105a578c7170e16105a577c717080e105a576c7170196105a575c717125a105a574c7170c16105a573c71705c2105a572c7170f12105a571c4dd0372034a570c4dd06b2034a56fc4dd002e034a56ec4dd131e034a56dc7170e3e0d2256cc717083a0d2256bc71701b20d2256ac7170fda0d22569c8ef0b652b4616685b2959f119c2d94acd823e16ca565c84b0b652b2629785b2958f07dc2d94ac58d1616ca561c38b0b652b0602385b2957f0ddc2d94abd8b6600e413f4abb8b66120413f4ab98b66085c13f4ab78b661a8c13f4ab58b660e9413f4ab38b66232413f4ab18692026c38b4aaf869223f438b4aad8692178438b4aab86920ac438b4aa9845e034a553c07d01a52a9647080d29547171c0694aa186ba034a54fc66701a52a7619a80d295371f540694a998802034a54bc0d3124a1fa254ac0d305b61fa2549c0d308e61fa2548c0d310ae1fa2547c0d30a7a1fa2546c0d3040e1fa2545c0d3072e1fa2544c0d300a21fa2543c0d312ae1fa2542c0d30e4a0d22541c0d308420d22540c0d301b60d2253fc0d30fe60d2253ec6550b6529ee19185b294f31f142d94a77869212f40694a75869205e40694a738692228c0694a718692163c0694a6f8ffe0d22536c349024a0002535c34910a20002534c3490a6a0002533c34903fa0002532c3490d220002531c34907220002530c3490096000252fc349129e000252ec3490c4e000252dc3490602000252cc44f0341295e03381a094ab0a140d04a53834219dc26e4a518342135c26e4a4f83421c3c26e4a4d8342103c26e4a4b8342184426e4a4983421e3c26e4a478342124c20b4a45834221dc20b4a43878e09fa520c08904fd28fe2ea827e947b1d1c13f4a3b882e10e40d04a39882e03c40d04a37882e204c0d04a35882e13f40d04a339176105a518c5a9082d28be1398416945b105c09487169457105c29f87169453105c3178716944f105c3638716944b068409087e89447068429887e8944306840fc87e8943f25f413f4a1d82a209fa50dc87d04fd28662b7827e942f08dc13f4a158d8209fa509c3c504fd2846474827e941f174413f4a0d854209fa505c73f04fd282613f80630b65281e13f88cd0b6528162da827e940709fc27085b2940309fc0d385b293ff09fc1a785b293fb09fc00485b293f709fc33a85b293f309fc26a85b293ef09fc06785b293eb0fa413f49f389921fa24f8c1890fd127be45987e893db16843f449eb84d21fa24f4c3fb0fd1279e06187e893cb25443f449e38fd2021c06949e18fd223ac06949df8ba61fa24eec7e901da034a4edc7e909f6034a4ecc7e906ca034a4ebc7e90042034a4eac7e912e2034a4e9c7e9062a034a4e8c7e90f6e034a4e7c7e90966034a4e6c7e908ea00024e5c27f05e216ca4e4c14104fd271e436827e938b156c13f49c3844609fa4e0c6af04fd26fe1d7827e937b000414787e893770efc00049b980fe00024dbc8e3000126d62e580009367190400049b1861a00024d7c7b3000126b60008829069126ae0008515069126a600087930691269e000886106912696000854d0691268e00083a30691268600080610691267e00088c70691) (q (ReplayFast.packedGroup 6 0x1ae423483f1007533ae3bc860699d328ec51a8a07159628144fa833c99cf07c4231870919c600ea672c8b10361338e5d789c9143e278448c807b03fd338651c8a350d72107c1164cdf947628d44fa8a0b1409337650f89e1188207fc5d781f10e11336e48c84630075336613d84ff00d5335e4da888699ab0d0c4ce4cd3943e274c4e887e708fe28ec51a85210d4e2d84594872d19a633542908b610e5a287c4e989d108fe28ec51a89c1141e28145de8bd1178e083428e8cca99ab07c43034cd38e12334c4e08a0f140a2ef4344820c99a714845b0872d0c0e334c506811b0e41334e30385db158a29ec56c8ad502361c846678843121e247c4cb819699a31d6c4874ccf946e28d462b82e30c1e00ec3b18ccd8e860392665c9c11876287c4f089350a961a84620852b108e07fc44387210076094c02c4cc9938230ec62b88870a5a1ad4035885b0075330e6618cac998f087422a8cc585261bb2661cc2f0141330661d8a39146e1e343d48763043a287422a86ed13d2221a65fc88b122600ea65ec83b16c21cb40868a0f13b2275c20a87910d4228ec51c8a37146a159c44389b313ce08344dc81c099770d841e84cb9801a271c35c4cb7903a150a65ac4c709cd32ce3bc860699632b6456a86a7165207b2657ca0d14361cb43b18b61164220ec3078772995b30a46388743105a2c843b14cab947628d44e58a7d14f2281441d8607141e32a63968b60994f0b64652c75b03b1328e62b83a1043a0a4c650ca39146e31542f586ec993f1bb410e4c9d8c02326e1a1801099331c240c88c5f192a1c8434480b70c0d325e4ce8343132132564018be105712e565358a67125626a44eb8b8108f22e541db8b5f10e6195c6478620992732341d68c91807e1ab41be828914c2299c5368b8b032608a45d084410d96258c2a280cd117e03743f74b99939e27442d5892b0cae2e62647c90d0a49323664483cf0c6a084449785af09d21fba645c0f9064a2dfc37384bf0cae149422085ab0326275c52f892b17162e164a0822899131434644881f02f62e12644cba1032608a4643ca5f14ca2e2a5bbcb77190e1c5c1018416990f321c26e84710341321e20b85d703412dde5bb8c87082e0a940d04c8789ba1e040d04b778e2e14e420b4c7b98f62ddc5ad83f303e631ec6408c7519092dde5148a5116ed32160f080a70f7e205c36289590f0a22e45138a4b14a20bb459c83df0afe11244c3891507122dd42668603073215cc21d864b0dbe042c1448aeb15e6320e1bc81dd10f2039a640ca4f14a21b6c59f82ec96b7196c2248a29149e2e94159837516b60afc2bf8b3b18f931fe1ef82bf16ae0acc1ba4c7d98ea1b6a63dc1e1014e1efc40b86c512b2249c2668a2716da0cdc20183990ae610ec32586df02160a245758af3173d31e6224857f07bd31de4e889cf15262a5454b85ab12562e2c3f7822912821494486865701f20aac365819312c629b42a28289019a146c45f86ad01b931d64b4863e96af2d5c0b24b5996b20272639c7c717092dfe0578b7e970721045c14b6184822d82638c09311e531be2ec82a898db1d2c21e4c6b81ea206a634c5070399319e1b6803098cb25ec3284c6386421f0a630c4bb02e9317e450858c98bb09543714c5b87ca02b262cc9070bd9315e161876c98ab11640884c5386fe0102628c93f0c3d313e179879a989b12340a14c4b90de1572624c2250d61311e1d98072988b037c3fd4c4389d606da620c357002930fe4c68660987b0cb43e64c3b915a166a61cc2610df52d962618b64986f06045b24c3591522d92619c59316c930c612e8b64985f1bbc5b24c2d8c621552615c631075530a65b283c90b65309e5b280910b652b4e5698b64984b14145b24c2383922d92610c36916c9307e0168b64983b25dc5b24c1b8c9a2d9260cc31f16c9305e3e08b64982b12e45b24c1382e62d92608c29116c92d8e5b2872916c5303e5b287f716c530365b281b316c5302e5b2898b16c530265b2865d16c5301e5b2832b16c530165b284c516c5300e5b286d10b6530065b283d50b652ffe318806e97fb234c5b24bfb8b762d925fcc28d16c92fde318897e97eb18c4236834897e71a145b14bf192862d8a5f7c62316c52fb617b8b6297d72d8c019827e943f287c5b14be996c6194c13f4be792122d8a5f2c5ef16c52f8e3b78b6297c3116c5b14bdf82262d8a5eec83d16c52f6e2918b6297b307a45b14bd787022d8a5eacb650cc62d8a5e9cb65065e2d8a5e8cb63115e2d925e7cb630b3a2d925e6cb6304c62d925e5cb630dfa2d925e4cb6507ee2d8a5e3cb63017e2d925e2cb63123a2d925e1cb6305a62d925e0cb6312962d925dfcb6304b209fa5decb630dd209fa4fac9f516c52eee5b1827116c92ee62028b62976f03245b14bb592522d8a5d9c60516c52ec616f8b62975f1e1c5b14bad8bd212dc28086c5047a205c09d87bf109e0f8c0354bab96f204525d4c383022a0f9c19282ab03252e9e5558aaf157d2e965ab8969049618fc0b28a4b149e2d725d1c74316c6287c50d8b66972b0c945358a6714c22e3c373892b0a4a26a45c08621172a11e25d0cb8516fe12fc3e3890d015e14944a08b5e973f0de45bd81dc9737202443c81dc973b2dfc4ee89db13aa2e744ed89d5171e09d45438a8b173616aa5cec92b15122a3c13a85ab0cae) (ReplayFast.packedGroup 6 0x1d8c390814f02b6306c2684d098a96339c3034ce984ea2a2c5c58479138e297c2e28afd0ac2265416b8671068a33a45b480e110022d544e384bf16fe09d45de847f147628d46848a07140a2fa456187209a1330ec5b480e110022d544e38bbd08fe28ec51a8d09142a286419e8721180215f460d87e49a1328145f487210bee336a674c60714f202dc3908be9140a33a45068a1b0e5a1d8c5b0874f19ba20ea66cc8590a42296c52f8b6108f22bf439685c5132a158416b834519b2287c4e28a0519be281c506833d0e42300460d8cb69a0f306c60e833d122e1c22682c11b016e2dc2681c83b033a340653d860f19cb0d2c672819699ff1c845f48b6901c220045aa8bbd08fe28ec51a8a05138a271c2908b6119b21cb267eca19140933ee66a884493cb300c16585f9067a01ac5648c1b004e16dc13d806d0cf61d6c3544cd7943230ec4e983b919ae1a7267cc9c3141e30ec20a847f0d4228ec51c8a35045a159c67c85ab150e09d44e98a1f13ca33b267cca0f18761e443508a3b146e2764086888713ce26cc0e089b90d3933de0558cf586c20d12679cc0d105933c6635887b0b4a2512677cb610e5a283c52f8a65171608a4534811516be21cc5c0892b128214944868657064a1b9c22e893508fe1a846148ca70d4e2ca46778c5711f218ec3d5821d0ec601ac56385a519e22ab4555847f143e270466f833d09fe011442283f9133a0672678c27514fa2e9c28b891f0a522514022814f09fe1c844de833c99df1cb45078c3b147628d4677872d141e30ec5568aab150e29f42d589d9021a1cd444389af0d3a1a240fa8709067a2b046108bfd174d33be13a89d3143e270435a8ced940a221c5de89b50d392ff63f285170eb619ea653cb610e5a283c61d84150d4228e451a81e71116270c116891904ea2a1c2d5810d19471cd44434c9598421f92657caad15562f4c5f184db038a0282656c721141a2dba655ca39146a2ca459086a70ec6272448c857b04592dbe3f788170f7e029c53682890a361ab406e88bf019a15144b186cb01f20c9452f8a65171608a45348b79022a2d7c4398b811256250429286e704ea32341108721137a2a1c64487ef102e1efc0538a6d0512146c35680dd117e03342a28963048a0cf464682210e421b2c07c8525121a195c2d5881d16de2c843b18cb907e200ea5b7ca7917d22ab45558c29174e145c48f867b07e200ec14b8543073a2f4c5f1874309b602840e28762970326a45b78b8099732fa414b8743073926f65f4811516be21cc1928a5f14ca2e2c1148a6917be337c4de8479076e2e0449589410a4a2434373865704ea2a1c2d5881d1882150a5afc3250c420e0c292890d0dce195c5af4bcd8e5a1fbc3df80a714da0a2428d86ad01ba22fc066854512c61b2c07c8c8d044229a45328a0d0e42326408d8cb1816e322c13a4c99991a1efc0538a6d0512146c110872114be29945c5822914d2046c5cc4cb78afa1f9266ccc73097e2dfc13a8a870b562da4070880116aa2ef44868b83126a11fc51d8a3519b2310405b82c70e421c245f48be1141a32da66cc607137e283c5028be919b617dc3904cdd8c1e065a665c83b16c1336e5b480e110022d5425f890d170632ce659870899a729845338b8a99d715643f7872709a6102c097805b0af20aac19283e7022a1b1464985e9102e0c743df80a717421104365888912c6151406688bf01ba1ab4435851b051229845338a6b17162e541c18941028e149422e890d0dce195c6758b9919a6336c4e989d118521b1464988170f7e0f8c6658a07142a287450c833d0ec61c84600814f02b6306c268899107f2267466e8c010a5a336266ec20d0bf23362665c9c9143e274c4e8847f147628d45028bbd041a287c4e48a3508fe28ec5028bc717a2152c3508ccb1876272450f89e1188207fc0dd8cd6999720ec5b0872d0a3a1a24665870899b71b1440b8c930bd20c74669854b0c0e272466d8cdc99d724d423f86a1192617a425b8501047a1b140798817063a1efc1f18a4b04ea2a1c2d58ceb153e326453e8cb1179a27644eb8a3b146a30ec4e18cbf188217dc3908be9143228144438bbd03c608325e6c2c70c0d32c62908cb116c20fac39682670bca31042fb82c712261c84303803b17d2286440e8543073a2f8c6614c998d8a324c2f48817063a1a9c64c8817192617a418e86a713860b1c3034c99858e181c65e888b122600ea675c9d913ae1c5420a893508fe085451c8a350e1233ac3848adb15aa32645dd8bcd17922ecc09d8075186e121428c83f901620ad465c8bd1179a32aa65ccad915aa292c6208cb9016e0fc4390803b195a32bc02c4cb98d12181a64cc7090322326465c8c9500261a24035860715b62b5c56a8a9b153e0fc401d80e9194604ec1008ca70c2d32e639080b70d12181a675c20d19d6318403a83b5027632e43534ceb882a24d423f8ceb17fa2fa439080b70ef2181a5fecc5b17fa2b6c56a8c37090a14641fc80b1177a28ec51a8cab1962271c5028ad915aa33b405b8caf0e4133b63bc860699d704ec6758be90e4202dc6594ceb99d628044e389bf0a42181c5b0872d016e1c844018be1196d33ae5de8cab147628d45028ceb15b22b5c56a8917136602ec19e806b19da2ca423e8773016e243c390891f14360b643b184ff0d2533b651c8a350d4e))) (q (q (ReplayFast.packedGroup 6 0x30ec5568aab110e078c34e82cb15860cf45d38c1b17f933b613a89d3143e2e646208ced1852281c50a8a1d067a1d8c0ad8c1b029e13444c883f9133a1f92677cc3b0fde256436288170f7e029c53682890a361ab406e88bf019a15144b186cb01f2297c5328b8b045229a45bc811516be21cc5c0892b128214944868657064a1b9c6448245191a08845568aab08fe30a464985e9096e03cc18e83e314962d843968cef007633e44ac86c5102e1efc64983e30bd20c7425b80f3191a029c53682890a3608843568b7919121fbc06e88bf019a15144b182450d9603e46778b610e5a24d423f803b141e297c5328b8b12b21b1440b87bf014e29b4144851b0d5a2de408a87ef01ba22fc066854512c61b2c07c8b5f064a08a45348873170224ac4a085250dce11746448245079e18d4108892f033232341108ab1155a2aac51d8a3519ee310452f8a65171608a4534811516be21cc5c0892b128214944868657150e16ac5078aa115822b0c19e872117d220745ef85429543297c5328b8b045229a408a8b5f10e62e0449589410a4a243432b8a870b5629f44f08b29141e2ab45558c29174e145c48f867b0de21c8455089bd0e412a865f4881d067a150c5e987e499ef09d44e98a1f1732270466f8a05067a2ef45e38ac10d3a1ddc39083b90a8631241b78689035a1c243cc8c150ed633dc3f24cf98d4e270c67c8c57048e058407d806b0ec608745908aa1164229946148ac319e214a448f83710a2e2e9c54e8bf695432b1c43d8cf10e4214a44228be9123e0fe466f83710a2e11344ce833d174e13fc5fb8aa119e6136a5e6ca5f14ca2e2c4ac86c5102e1efc0538a6d0512146c3568b79022a1fbc06e88bf019a15144b186cb01f22d7c0a38607179a32344ac86c5102e1efc0538a6d0512146c11087e70e2a24d42a58a37146a148441d8b6f0fde256436288170f7e029c53682890a361ab406e88bf019a15144b186cb01f20c9452f8a65171608a45348b79022a2d7c4398b811256250429286e708c62e641f8827496df00ec5b78cad140e2b3c56887210ec615ec6664cad807629ec59487ef102e1efc0538a6d0512146c35680dd117e03342a289630d9603e452f8a65171608a45348b79022a2d7c4398b811256250429283250dce11746448245191a08845568aab126a11fc6148ba70a2e247c33d8cad08fe152c50f89c919c6337c3848c95067932b613a80b719592dbe01d87ef0d8a205c3df80a714da0a2428d86ad01ba22fc066854512c61b2c07c832514be29945c5822914d22de408a8b5f10e62e0449589410a4a1b9c22e8b6f150e339c13a4b6f965230a453d8c890fde1b1440b87bf014e29b4144851b0d5a037445f80cd158a2e9c0ea82d7029a1c1c2a289630d9603e452f8a65171608a45348b79022a2d7c4398b8112562504292890d0cae11741228c8d0442324c2f484b701e6292c2d58a9916de2b145578aad147228dc62489f313de08cc04a821d0a221bb25b7c0b7076a2ca46148a7b174e040413385e50a2e247c33d872117d20a5c5b7843719852dbe5b7869f1426286c19e8caf0ec52dbe5f4805917c20b1c3844bcd96c2256436288170f7e029c53682890a361ab452f8a65171608a453487ef01ba22fc066854512c61b2c07c8415126a11fc2a5872d179a2dbc5cc8cb114d2297c5328b8b04521fbc3df80a714da0a2428d86ad01ba22fc066854512c61b2c07c8b99158a2de408a8b5f10e62e04495894108ba32241e78635042224bc0cc8c8d04422ac45568c29192617a418e8cab193229ec5d381d505ae02ac08d8a1f0e4208ac5518aa703e21c245f0854300b20dbc21b81ad03ca0284482876a9933324c2f4831d143e27843f787bf014e29b4144851b0d5a037445f80cd0a8a258c36580f9147628d435389c9123228145e881ff04563262658c46300752dbe40b8bcd158a1cb43f787bf014e29b4144851b0d5a037445f80cd0a8a258c365893508fe2dbc5348a65023632c266cc19319d6336457582890a361ab411080dd117e03342a289630d9609142208b8916d20384216880116aa267c42c8a5b08f217142b08ce916d203844008b55177a11fc51d8a35137e34245b480e110022d544df8bbd097e2dfc639847f147628d46858b6901c220045aa8c35164a289c4f24d0b90761a9c5b08ca70e5a00ec5078a05143e1bc413a4d098e422fa467e4ce98c0e33a40c987ef0f7e029c57582890a361ab406e88bf019a15144b186cb088231cc25f8b7f1a0933a63038b69085a03844008b55133e2164601872119fe281c5068a1314361cb419e876316c21d3c2be831b1a05336623f87ef0d8a205c3df80a7191a32245bb8a3b146a28b4675822919a60a2428d86ad0442037445f80cd0a8a258c365824508822da45c480e1085a20045aa899f177a33643f786c5102e1efc053822919a60a2428d86ad01ba22fc066854512c61b2c2208b6901c220045aa8bbd097e2dfc5c48c89048a3234110847f16ee28ec51a8a2d19d21fbc1148cd30512146c35680dd117e03342a289630d9611046398c89048a273c2d589c9143e274c114847f0fde30a46468b77147628d45168a91171611e452f8a6112be171457e8289177a15844ca851b140a0b5c3568221140e0cec06e88bf019a15144b186cb088212fc4868b831a12285450e8a19067a) (ReplayFast.packedGroup 6 0x258c2a280cd117e03743f74d818d5a2de44d18d811af934b669684d09b031ab46c08cf51aed35463258d509aef32244de8b831aee1c226c0c6ad1b02296c52e8d669b0332c40c98a6514d2359a6a2c5590af2351402d4d7f97322e326b8c0a70f7e205c36289590f0a13343eb860300760e642b988851a9a10ec09d81d90c96247c12882d900d60a1c6b84d7d8326297c5328a69171624ac6b3822905ae25041a2845d0e1233bc64a833c98ef2a5454b8c7699df322412289630a8a33bc0664c779a5631dc52f81929a07340c45f4d679a36346435689e10e0e053411987ef153213a406e8305044206646b381ac9ab335ac3c68131007601ac00e8251080635626bdcc29105935e63ad85289aef3254676833c992b300464a4d7586c20a8a6b9c2ab025e016c2bc4d7190b608026b7c12f00b622226b6c92712b1354e56d8ad715aa29ac53385e9096e1404047862b13aa13346a98d2b05da0b7449387d712b200ec362823d102e04ec3df8d4b07c60764035891f10b635826a9c4cd0c060e642b9843b0c962b6c56b8ad5014e353412887bf03b201ac40b891f0d8a0b644ac82010f0a216c6a94d6b853635a65ad814a9acf287c4f08c491532056c3908d6597ae150a6b1c45d0e11358616c82009a9b029c3df8d4d102d357e63385849abb192c36f4d5b87ce0c941558d479a8e15e26aac0a70f7e205c3628959124e0cdc334840300760e642b98885087604ec3258d549ab3192c1cc8d578ae610ea6aac251071e01aa5cdcb9b1aa71f5c01d4d5184a201aa5acc37516b202826a7c8b10ee935362b98885087604ec3258d4b04a20a1c0354d4b92722d8c30b4d49921a12fc22088891a8f016c3f78d45825e350e39384d3081535064e78a930b561fbc63987270882134c4448d3f881604bc02d4d3d86c2053269dcc89196215f419e8bcd979a091269ccc2915a607ea542ca8515b62b8459781a89a6f039c45c4d35939e2a4c2d587ef18e603742208d33917e34c636580cd0a8a258a697c73909992d6e0f98b5b07e534b60a68361067534ae4e78a930b5634543f74d2987122d6c3794d2795d62bb414481930a361ab46584d2596320d6a691cd1b09d21fba690c38910f1347e63584309a3b20ec2908a1f13c2214c35281ff11be281268dc5af1a3324bc1088635079e322268bc95f10b1345663984410d96258c2a280cd117e037435681e10a36156421187270682134c386840b0f1604bc1cf805b02ba15e447b82ab006a195c1f3890d022a14945af8873170224ac4a0822919a60a22689c4c7034534461ce87209a1f281c50d8a130ec633fc19e4d0d868621124f2c461023134065068a1b14261cb43b1833d16c2093c600883b1a0233a266eca7b19b9342e66885289a1330040ce4ce9833a0cf264cc23f19571fbc0d687270fc132c6679899f10b210b45b484410d96258c2a280cd117e03743f74caf94a60ea2661c80514060a62666cc0315da2bac19d866d05ae247c3be851717ea29c453a8abe971f2dfc5c7865712562a3c2d54cad808a1d8a5b7ca1f176a24640ff4cf396aa20040708b6908821b2c4b18545019a22fc06e87ee97132e144954acf94f62b3c0cb825f08fa2e22678ca39146a159c35349bd921a12fc2208aa18d961fbc4b180dd0a8a22fc0664cf797d23104163854317c21c2267cc9a1133e1fbc06e88bf019a15144b186cb08822da45d0842d0ac221642e28cbf94b611e25fec5250dce09d2676c245179b258c2a280cd19df22fc681c0dd0fdd33fe3a7857d14f6300c18d860f19ca06725c4c709017601aa64dcc9b133933664ac86c5102e1efc0538c8d191228a45bb82bf174a293c5258b5b07e607cc63d89150de6261c22485e307ae15fc1ef8b330db61fbc3d8847f19b22bcc57a82890326146c67586ad0442037445f80cd0a8a258c365824508822e245b480e1085a20045aa899f10b2296c23c85c50ac233fc57a81930fde1b1440b87bf014e2bcc144851b0d5a037445f80cd0a8a258c365844116d210b4070880116aa267c42c84bf121a2e0c5bf8c731912091464983e31586340c6778af503261fbc36288170f7e029c57982890a361ab406e88bf019a15144b186cb08822da407088010ef22d52677c70919de297452d82cb179a0d1416b87070bee14ac54c4cef8bf201aa681cd050c0d33fe3908cfd0c0e33fc5038a0d1426286c396833d0ec62d844b3874f1802093c6814cfd97d22ef451d8a35137e33f25e6c33d1802306c0b8827a99b31fbc64985e912b21b1440b831d0f7e0f8c0538c8d1912336423f86a10fde256436288170f7e029c6468c89147628d452f8a6514d229b45558aad17160a24114851b0d5a08845bc80dd022a22fc066854512c61b2c12280f9064a2d7c4398b8112562504292845d121a1b9c32b8bcd187633bc290883b138633b44e18a5f14ca2e2c1148a6912562504292890d0cae0c94373847f0a9628ec51a81bb111600ec5fe888b0076270c54385ab197e1c2437889d908fe28ec51a872117d228645028bbd0d121a725fec275143e2e643bb872114320ee45028bd103fd33b66768c3b08fe1a8451d8a3517d228645028bbd19ae09d454385ab13b210bc34e81e3110d33b63908ced165230a45438a7d0b562ff45568aab1852281c50a8ba7067a145c60d891f0cf61f925fecc4113b2)) (q (ReplayFast.packedGroup 6 0x33be40484cc9b03275468e82ed0ef20b2c4f089a314be29945348a6d15562ab457d8d81171624ac14483ad0452146c64889410d5a08842f48b79096e11742808cef0e12023c19e8c210c562b043f282dd068a22e416b8707144e28a45258a4f19060afc1c48915130e11245ae847f153233f4295872099e30dbc6b24dc98ed606b2654c521195136763bc82cb0bf226cc4e28bb5143e27844ea8bbd1872140c40c81c71b3a14845b0872d0ed21d745138a29146a292c5278b77140a0afc2a8886508fe093444884ad16ba11bc1c2844903fe261c48a838916ea133430183990ae610ec3258dc9014e09443df897500d6205c3a48cf10d8a08744ac84a90f0a249c45c82ed190a320c2ac8d41032537265138b75099a318464985e9096e1404047862b13aa347417682dd124e22e44ac8c830d8a37240c94dc5979a0cf45608d87068a0b5c3838731196234ec69183ad192217a425b881701e61efc10e83e31b8a01aa6e4cd23075a32442f484b7102e03cc10e8dc39a460eb464885e90f7e0c741f186a71b8601aa6e3cb19163a15aa6e2ca5d14b6369c3848d1d13c2267c082842b09162a626e1cbcd067a369c3848c210a422d845608c010e5a12a46e18ad515ae2b645ad85f3121e0b5c48f83d10cf6110c40587e49b872f3419e8ac11b4e1c2468e89e1133e0a2428d86ad1a7632c46c38a5b14ba04141a282d70e621c1c215848b1531370656a8ad70d2533d62d2830719e936fe45587209b7b01746d44dbb98b626626dcc987017136de26381aa99eb2b5456b8ad916b633d42214da9958230042d284ff1b520112636cc6d0d9d36d62b98749043936ce3f7872709a52d5e05083df16ae178a67accbb0be535063f789cf152616ac5718adf152e2a546a08727067a134c560840b025e016c2bc82ab1732195c114890d17162e0c082857d0e121d4c64a8cf507a136c615d804c9a87016c085812f0ab2350a6d7c4490db636b63d883d696b7117c55e8116948b316c5224d1b89d2346a68cc1991a3135ae6b5801c991309146444b6d96b62db26b4cd690b9136ae5ad849698f72d6c63d4da999f609ea6d3c1e10ab2356c4d18b8308ba26f4356851b051229ac5c48cd299072bb457a8c8296bb12b45ae4d979b2e209a6a4c915130e0afa5e6c1e10ab2108c1a0870d0f160e7c2538bcd1a920aac35685250a360a246698b85172936961448d8b8a361ab2597cb2b165e0baa585c3430a3134ae23080029b03346c27487ee9a3b07842ac8d4718ed291e59c8c81148e0f7a6ccca35147628126b8c831009935564c389149b3b287c40c8503136626bc5de8a3b1b3a35546b88503038e28ec3bc82cb0bf230e45148bbd135e26c450f89e11b3227540f38575084e2ef44d789b11a3a23fc23d8d81032634ac1768d23075a2c2c50f8da112b2249c2668a27146a293c5bb8b75140a0afc1c4847f122a12b46c54b9f96b62bb457a8b9e9b471efc1f14d9f9ada36860f085591ab6268c6d0851b06fa1ab45d68d9e9b430a245308a6b19a632c449582290d5a250401f845d175a1c226cfc9bd17061c22695ca95152e34aa6c0ca6d155e36041444d9d946a28e4502856710ca23c41c24d9b89421d226aacd710a06071c51d85f914522ef44d789b1143e27846cc8b5b014e1efc40b86c512b21e1445c8bbd135e26c45858a1f13c227545138a35149e2ddc5b68d8d140a0afc4a3855108fe0b24126832908de209c5b78d5505da2ce459f8d9707bd366637c81ff08de09342a88a351409365e36d8a478f621b4a6b8cbbd135e26c428181c71476287c4f08d710df207fc237824d0aa228d45024a45948a291c0024d95818a33b6096834a9ae328d46b84d618bd212dc280808f0c560b7426687d7124e00ec4ac86c5047a205c079813b0f7e08746a583e31ac1364e551808c96f731645424bcd979a32226b8cb5b1ae228ec50f89e1038e20642818779059617e461c89b1136626bc5de8a050d4a154443288ff049a224423d846f070a07fc5b78c61144e28e4649856703ce15d42138b7b16b6324c2f484b70a02289c5b689d5139e360428d8a75155e2acc35681930fde34ec4de8d351b2633b46444d93996235dc5c182ed067a297400187091842345413385ab0f4a122c0468bfb108e364a5bdc28914da2bac579819306f207745bd8d529b2704ec01d823d0cd235b26c8c4270aea079a6b8ca29177a26bc4d88503038e28ec5858d709b1f0d0c3004d8d837e1aec11880e716d535860ec806b123e25946b04b0b943e27845218599140a07fc2a886b708dd35c651d8a1f13c2071c28189af177a35c45b7846f049a154451a8a049ae328ec50f89e113aa071c40c85030bf226c44d989af177a289c51a8a39149e2ddc50282bf0aa2219423f824d112212b4237838503fe159c6308d7116ea0e246c589149ae3029c3df88170d8a25643c288b9037e13343eb8603124e00ec1cc82ed0ae622145708b39167e10ec09d8d711a9a0f7c36d864b03b21ec4128891f0da601ac16c8827050e216c194895305922c2c6c44d8b930e11245aec3d70afe1ec45ae4d89928e08c40ee4d879a7635da5fbca7117ed361637987629b0703943b14d67854e1d9c015858a9afb0aac32b4d818a3636043568aad1a76064a6c0cc890a361ab43fa84d3081604bc02d857918ee3604560833d048a) (ReplayFast.packedGroup 6 0x1a8430389c1141e147435a8bd1110e318447c863b043a33d43b14b6d98a22db464e819697a3287c23f854b1382283c0ff8bd11b31332e3968cca99eb15dc67a4cad83e204743844d9f9646320a6c6c9f5143e27246cc8a1519ce181a5b5ca2716d5348e68e80a70f7e205c3628959138a287c4ea8bbd1a4623b46c68d2788fe3662642c86b0e41356612585e29a8b05c43d788c296df2dbc4618dc1009a2c5457e4b6f82e22bf45b6cad515ae08025aec2d7132a2bf2691cd230326347405387bf102e1b144ac8779138a287c4f089d5139e2ef45ae8709170624345138a29149e2ddc6c68b6d057e152c23f8cfd1b32283c3968b610a422dbc6a28b83137a029c3df88170d8a25644938669007631ec2ac886b0fde35643904d4585da2a4c59f85ab0fde1b6c32b8c75055632146a24a47987a1d926c3c15d11ed35665c1890d139e1c9c269840b025e016c2bc82ab0cae1ddc2d54b7598962b4c1b984d096bb348c0c98d1d014e1efc40b86c512b21e143bc82cb0bf227145da8a1f13c227545de8a271452292c5278b77057e36342a5847f03fe33f46cc8c61141e1cb45b0852116de1be45ae8a0f0e5a2d8441d8a1d16da0cdc05387bf102e1b144ac892708061334334839916ea00ec2b988851a5210ec09d876318f6192c6ac8251115601ac6c3828715092d761768b39167e34d41ef86db18ea15fc642844910d6261c390891507122dd43eb88ab007536365148b77057e1e1445c8a271b1a251c1648329104e293c5258b5d0892261c48a838916ea13344938a4705d937361a187e29a1b34343f14d87940e2864390886b1b0d320e6258ad30946021413684d1128a27940054dbf888231cc2d54a85909e2fec1a2867b00060d2c16b891f04ce22c406b81d90f4a03146a5808d040231640b58a849a87009c2db89529ae305c46b84afb8ec608746d4cb231b5136c60b88db09a47347405387bf102e1b144ac89a314d224ac5328a5f171608a44a08a6d05121de46918afb1a3a029c3df88170d8a25645348a6514be2e2c1148a6d05120b2c610833d1a8636042664d238e1211746918d81099935be2058d6f06792bee5348a6514be2e2c1148a6d0512347405387bf102e1b144ac82cb15f60cf46a18d81099932461b080aa9a872754301892707320bb42b98a9308762e643f7864b01f21b7c6a1888895f72b044d18a691256299452f8b8b045225045368289155a2aac68e80a70f7e205c36289590ef20b2c3f28afb0e1211746918d810999348e4ea8603124e0e64176857316e610ec3f787510c9615e436f8d42973f0dd412582b295f7347405387bf102e1b144ac8afb08fe33f4620867b123e076468e85f90a96289c5cf8d23192236fa57dcafb0f0a22e45138a291496293c64182bf16ba3552648cc4114ca297c5c5822914da0a2453484cd1a46180c4238399173215cc07c843b0fde1b2c32589630dbe151408580cd10d6037445f4d23976a27844e28a1f03fe318405387bf102e1b144ac878513aa13343eb8603124e00ec1cc82ed16de0b3c2b9888515c204ec21d864b12ea0944353806b1a9b213c6a64d81944e2e7a68ecc4113aa34741768779059617e44e28bb5143e27846c081931a460eb464885e9096e1404047862b05ba22e46e68a0f14321cb45b085211076349c5758af3144e0de40ee80e71b5621e439c8389099a1f5c4938cd9095a152c0ff8b6f1b3d349e0c98d231ac21c846e28dc31a3a2f3419e8da70e122b044f082890a361ab46c3834505ae1c1c2958a989b9b36040c98dc51b86275468e82ed1a460eb464885e9096e1404047862b05ba22e41658bcd067a1de46d3870918422b0460089c5143e2ef46e687070b4e0b5c1fc834501821f94446857d1a4e2fd457c8cac9b3f318437c8d23075a32444ea8d1d05da13346cf8d529b8b296c5338dc49b8729745358dc59b4a32c26e6c9d51a3a0bb46c081931a460eb464885e9096e1404047862b05ba22e41658bcd067a271450f8bbd1b9a34ec446857d0d5a349c28d828915f232b26e6c9d51a3a0bb469183ad192217a425b8501011e18ac16e88b9138a287c5de8dcd15d62bcc57c8cad944e28a45258a4f1b320de40ee82bf08fe039c5ae88791aab11246aa83889b9b0b2c6c08193179a0cf43bc8da70e1230845608c010fca26741fc88450cf6247c487834505ae265445a8dcd18aa275468e82ed1a460eb464885e9096e1404047862b05ba22e46ce85f9187627145da8a1f13c22ef45138a29145a28e45258a4f16ee36646c682bf0e061a942a8847f128e23fc1268b5d12b611bc224888703fe261c62b80fb012e318448a80b90ec60e245ba84cd124e256436288170f7e0c741f186a700d62d6c59184ff0b6e32b41ff8afc9b9b292c6e68d8105961de42fc89c5176a287c4f08bbd144e28a45278b771b320afc5ae8551089209344c3846f122a07fc1c48b751a460eb464889d51a3a0bb4266892712b21b142f484b701e608744f08dc50aee2a626e2c9d51a3a0bb4266892712b21b140c98dc515aa2b5c56d8dc29b8b064c144851b0d5a37126e1cd23075a32442f484b713aa347417684cd124e256436280f3043a205c6308dc3123236826e6c9c5143e2ef423f8d989b971b140794d6183c221ac1108cb10a3629841444cf199e21c826d0c6f91b4235826a0cb750999)))) (q (q (ReplayFast.packedGroup 6 0x31ec2ac87ef0e4e134c205812f00b615e45358a6d19a6064c11482ab064a2e544a085250dce2e845468a93173209d25d0ca6d032631ec2ac87ef0e4e134c205812f00b615e41558cd304522e544a08525121a195c19286e71ab61174533811516be21cc5c081471742110444486cb12c6151406687e114c232c44358c930bd212dc280808f0c5628a45bb82bf174a29445278a39146e28d46d58739099a0bb449382dd12b222e43eb86c5047a039c40b80f310f21efc1c48d2907c6245466c8987095a31d42f1847f126a105438a87e719d61b6c6f58a870b5632f46ee8d1113fe28046418b610a42328456c8ad715aa28e451a8ddf140e29f462b8de1104a0744288876300d600ec59188e709fe1cbc3b98d0b05f1377e6ef8de50c1e1d8c50d8d050e41379661c8a07140229f454385ab13b22b6456b8ad51bc217ac1068de314361d8c5918de51876243c48f8997032d37963b98c6111b2379424a4ddf950e16ac6ef8de1198a0fc401d4ca1867a284c68287209a232b146888c570c1e18dc23e8ddf0ec6087403589f11a3e00944534d1194da064c3f7872709a6102c097805b0af20aac6698229172a2504292890d0cae2a1c2d58d5b08ba299c08a8b5f10e62e045d0844111121b2c4b18545019a1f846888ca118962fa44ec8c01188a379c4f3881d039e1cb40d68b61049230542908dcf041a0b1c3848be100b2047403587e507e20d2c01d88b1086e031405088151b81328619e8ca117d227646e8881d0e5a2d842908dcf10920832650c2c70e11344653681930fde1c9c269840b025e016c2bc82ab19a608a45ca89410a4a243432b83250dce34143904ddd8e2a11fc3508a39146e181c6ee860713b21c543c8847f0d420434688810d147228dc62b8ca10e6a27a401d87a9193d328662b810d141e276451d8a37110e26fc10689b90a5a070403589f30952328410e4d119a22360c40e8ac30e41360e5078a3b146e07045608ac3067a1c840be8cfd041934463038c270fce24d43c8847f15b22b5468881e70aea109a688cd11021a283c4ec8a3b146e376467e881d041a26e40e04d118076344448f890f153e2d6a688c735141e28dc51a866d0a52344439084a31bb61d8c31d84311b060c5c63880a1183e13426eec72d16c214844e18ddd1b52285450e8a19067a1d8c3908c1b1b3e315c6608307198e00ea6d4c47f0c0e14844e18ddd13b224d43508da91baa181c4ec86a11946078c10685f71965328e60d89c31946270c0b08c41110d328e3b18d9f0f1a315c651803a9bab0cf416581f5041936a64e189d90e422fa467e842f1b3208344fa8bc703c60cf42a18887039e262462b816101f606b40358763043a30546d44cbd950e16ac4ec89350266324c40b87bf07c617a418e84b701e62b6456b883b0d4e2d843968cbd10762d843968a871ba616aa65ec607194e270c01d8cbd18ae091c0b080fb00d61d8c10e8ac704da239c41f82ad07a20b5c0f7862518ce13fc19e89f5172237526f5c47f0a96324c2668a5105da249c4ac86c5102e1efc05385e9063a12dc280808f0c560b743eb8cd304522e544a08525064a1b9c535827513a6287c5cc8deb04ea287c2a58ba514522ddc15f8915130e178c64984cd14a20bb449389590d8a205c3df83e30bd20c7425b8501047a023c31582dd0fae37b423f854b042a324c2668a5105da249c4ac86c5102e17a418e84b701e61404047862b05ba1f5c0298c5b195a31445b68d8d067a2f446328ce312321c24610884f17f6364c6008c5118b62b6c56a8a6d16ee28b444181570f4a0b5c48f8267132a07643ce80031242352c5b78565044d2f4601d8ce70c0e211c344870896db1a9c5b68c5f175a0e3c29985710e1200ec0508487175e01ec5f3866b05712db66288c5b14da064c6498b6d17a200ec2768d52995b324c40b87bf07c601ac2968cad0c0d37b609d8bb71bda2e945148b77057e24544c385e31926205c3df83e30bd20c7425b80f31b4209d45db8a1f0a9637bc13a8bb7143e152c10a8af900760b3c67a89c9188207fa67ac27518ca0b3c5e88c3b158a11f453d85db19ea247c4cb81969bdf1a9c37c89c9188207fa6d0cda100d537b66f68bb7143e37bc56c8ad715aa318416786f900763684035885b16b6243c48f82d9040137be6f78cad0c0e270462081fe9bdf01ac6f78a1f138231040ff4def96da181a6f6c6a70df2272462081fe9bd708345de89c51b3237ac4e28a1f177a36646418b610a42347467386069bd720ec3538b610e5a283c67386069bd3312c5f489e913e6150a6f3cc4b19ed37466258be91ba13796006813a9bc734143904de194fa0874682872114361d8c04a87d31646110c1e882d70be62a7c3b94cc5947228dc62a8cc49bbf28e451b82e30c6e00ec662821c9bbb281c5608ac3067a1c844fa8be91b31376e6358b2304da02144a24d1197d2312c40e8cb91a221d8c6388b2304da25126ecc6f10e41375e6358b2304da239c4a24dd5859608326e9c0b70e42283440e8cf69ba3200c5f085429b9f2ef44e38d989907281c3968cdf141e2844506833d0c0e1d8c3908b230c1e306c6414da1995a14b43034d9f9b3e1d8a57ccc5f0ef611ac38480a117ce31044db4cf595b22b54487879d0abe2d6a4dbcc3f136e0ae25b6cc3b158a11f453d85db16d92f462908b610e5a) (q (ReplayFast.packedGroup 6 0x34825bccd3d0ce137763968ddd16c12e563f78c930bd212dc280808f0c5628a45bb82bf191a2e945288a4f145a36ac39c8b95051235544ac86c5102e1efc05383e30a361ab41108b7901ba045445f80cd0a8a258c3658b8f19922a1c5448a8b151a0bb416e88b90fae039c43c83891a52245466c8987095a31d42f1847f126a1f9c36d8ccf0e2a24d423f8a8915160a2440b87bf014e146c3568b79022a1fbc06e88bf019a15144b186cb01f22d7c4398b8112562a1c5c78c891a3232341108c9307c617a418e8a5f15562ab45578b8b0452051c4a0852508ba243432b85ab13b2359449a847f19662a1c2d58d791bce373c5f48d050e41379e2908b611ba61cb2659c60719fa1c842fb8cb29acb1a746b28ac51bce29e454385ab184e374c5d38a1b1a0a1c825d3c72d16c220ec5578aad0ec609b4591860f174e075428b82d7123e05342948d109bcf2a1c2d58ac51bce27bc05b8cf70e41379e54385ab192617a425b80f31bce374c4fa8a79150e16ac6138a39146e1cb45b08521107634143908be917be36646f489bb100e05fc10e80950fa60f040a682d703aa2afc62083f11646016401d87430ec5379e54385ab067a374c682872117d2379c62489e7039e06b460a82c70e122f8402c87e507e20d1401d82d70e86053468587629acb309c3038d65155e2ab45038a0f142a287450c833d0ec6377c3904d659aca2b040fa833c9acb31043508a870b56181c0f189351aca32845588aad14be1e446ec82d71aca078c5448a87147628dc1f080ab1bc226e40e089eb0e9a06b460984571b9202642fb82c09bb3109c2ba8a870b56181c5578aad155624d46ec81d5068a1f9c6138a37146a329c3538a7d157e2c8c3b1863b1a3e07d46338ce89bb300ec6ec881d1ba2244c3844ccf83262bf46588d15088226f467989950b562e0c67c82d70ce2333c3038cfd19b61c82664cb95051231ec2ac87ef0e4e134c205812f00b615e464985e9096e1404047862b14522ddc15f8ba514a2293c6d58739099a09d44e78c7705da249c16e895911721f5c36280e7102e21e43df831d071234a4053891519b2146c4c384ad18ea1ab42f1854b08fe1b6c5bc80dd022a22fc68c80cd0a8a258c3658c8901f22d7c6648d7f138a287c5de8d990512146c3568b79191a08844e88a8f152224ac5d48da714be2e2c1148147128211744e28a1f177a366466f8c8316c2339c2904cdf99ce1a9a6d3c9c5143e2ef46cc8a07191a0a2428d82210d5a2ddc516819315fa369c4ca82d7068a37745b0872d19be283419e8d3b0e42300468387e49753281c5bb8a2d17522a445038a5f155a2abc5c581470c0e33f45078a15143a1c8419e876315a61e9c6964ba983262bf46588cf9001e181c48f8cfd141e285450e84990e420cf43b187a7079a15f413688e49aff16ac63984410326297c5328a691afd332613a86ad16f21c5449a847f0a9608543508c8d0442324c40b87bf07c6029c2f4831d096e03cc50f89d313a2257c6798cc912be27445d48a6514d229b45c5892b0512051c28d83830d5a2eaa5d4cb551002038414a856113a2273c5d48a63152224ac2d5894103261494155865712192ea64af89d1139e2e2c0a386210a4a24345d4892b151e16ac32b82ab032533260c98a6514d21a745c5892b04522e644a0852508ba243432b8cc9192617a425b80f315622ab46758cf1136e240c3968ba116c126de4dd8c55147228dc12d80b30982118c01d4cf1843a33c44db8c4b1bc526de39089b701421cf414f876300762e8c5f081f10e1133c66828721141a242c50f8a4f136e02846208aa719e206b465e80fd0dc20fe43e984f712d9332630389c11992181c3568b7904ea2744679819314d224ac4af8a65171608a44a0845d155a2aac23f854b1b1a0cf466b8c57048e058407d888b00d61d8c10e803b159a239c27f87050c4a21141fc899d0339335e13a89c10d5a2de44e88cf3032629a4495895f14ca2e2c114894108ba152c3508c8d0442335c39087770076338c2958708999314843538b6119061cb428e8cdf19920cf4344870918422bec3038689108e1c2257dc03b0d6a221c4c4863b11f22bec0354cdb8bee336a667cac514f230ec3a78dd30e5a2d8441d819719ba2b3c3b187211436333a685c26d0d7937863908be9103a33c42a181ad17a62f8c22b80fd014132865578aab0e5a2d84650883b14fa14844e18c2703aa310455f8887164605843b14ca185ae25840a68ca09acb3124251862d0e4206b45f4842f1ac9377e2518d2c99432abc5568a5f15162a1c35e82330c6630e425249ff977a2fa44d78d989af329e46138a071ba61cb45b0883b058e02dc38487210176286c509806b0ec60cf423e826d164613fc5d380451af2145a688c6bd169e25126aaca2916ee0afc5288a4b1b561ce42668785124e22e41768c8101ce2ce463a887907be15fc6aa4b8f96fe12fc07c844116be064c4398a5f14ca29a45c08c8b13c62e3a6eecce70a4134b660d808504da34b435e4cbd835a257460c80fd08ad2d9e50f8c4b141a2f8c21b8b66936f310423181f1023600ec384872101062ebc5f089b69bd7104c60688c099d71cb45b08ba199ce148263bca2916ee0afc5278a4b16722cfc1ef86db18ea15fc2248987122a0e2443c80e711721e144ac86c5102e1efc0538c76972b) (ReplayFast.packedGroup 6 0x35fe62f8234988f311c0874ce9988e20e2653cc470a3d372662d848493d731bc38949b998b604da6f0cc3f0119317662e880e9bb331441c94ca198a2254a6efcc510401342e628804c99ef314429b49ab935610aa558cab1017934466238144974f31bc2d84dcf98de03426f3cc41130935e662087ca996731041934d6598ca25e2557cc3f05712ab663281ca955731941b54ccf98de18e2664cbd50f912de662a83ec959f31ac0724d0198d613ba5b0cc710719374e63880489bbb31c442649ff98e21a3266ccc650c9d3206635873698eb28ac3ed49bd9876221a66dc9e30fa1343e62a80b29a0b31543764d29980601b26cccc510d2526b663580449aab30ec0cb4d7395ba31844384beb95be318c3724c73989631ca679ca1f19e534d66228d349a7331c469c4c95988a3252597cc5b165d2e8e6258ba29a97316c6a54deb98de37aa5ffca7f17fd32be5f58cae998731ac6614dc39596370a67eccfd07352e5e63582f896e704ec442881699a7311c3b54a6d988e115a699cd330d5a1fbc0f0851b0ab229b46698b730e4e08a408a84d3172e102c6b98192996f30046228cb696e71fbc5b987271aaa1d426adc3430dc1374640e8a0d1ba1345e24388170d321b124d2cbf506c21df265fc5c5052a10b465f89a51342345a65fccbf1ab5361e386878b073e361a5b5c209018e2dac19b4d1b9a361fba5c2c337080534ce3f78d331719362e315808f16d31404535c4b7192717a463dcc7b075a324a63bcc77027d31ee01f86ad06fa31ea658ccb10d5a146c535828896fb2df452e8b6899632df452e8cb096fb29a40c94c7b98f60a22669ccd30511299e5338d8b16f9299e533828894cb299452d8b699ab611045b44b7d94ca296c6584a6594ca064a5aacb7d16a92e1e6908b870a4934866908b85135a26846b34d21935233f44954d6792be2e2a536ca6d051131ee5368c7a98ef31dc5b58337018e08240ac8d66974b2e94159837516ee28a415f4c7795e60a2267eccfd18ee034c440834898ef31dc3f487bb01a531de000889d069133f667e8c770002161c1a44c778fd20c640694cfd81a605541a44b7198de09e25c0ccd3045229ac5338621128221cc5c0892a94c329846ad8b6914da11040c94d638e6a222c0174aeb98aa143a579caf315d632325b5c4331ad236ac5b54b998b7a0d02645cc710d852dfe5bf827496bf29cc53a856a98e72fa407b8a0d041d35de53082890a361ab461f8a5f1aee064a5c7c0f9064a0f9c08a8b8f18e60c941f3811516be21cc52f8a6514d2322c5328a5f171608a453489d1125625041928b9907ce14ac6b14c8b97162e044958275045225042fb8d6298e7064c22084bf18e624342d58b83139e1c242fb8274971b03e419283e7022a2a5c5c68a5f03262a5c54a8a93151a11046458c7316e12e365cb8b8c9a33037468c4cf994f62c8c568860f032e0be46a781b099e727840ff4d1595ba2b8c3b94bcd92821582576c8ff0d4a281257acaf515da32365138379191a07726b0c78512b1371636288169a6b27d41094b5996b20afa5cec603073215cc21d864b0dbe2cfc4d582890216064c2ac8cb10d5a146c05387bf102e1b144ac892705da2e7469a87ee9b87311464a4b8793a627645c380f90d96258c2a280cd117e03743f74d5b81c210b44008859133e2d526c0ca6d0512042c36f864b087615cc1cc86031b0213325cac51b044134d639382ab1aab134c69fcd3f0af12e1e192890d0dce195c5c34c7b94c232c40c94b97952e2a545498a8d064a2d7c5cc887304ea2e043738b97125534ce06e8d329927346c3f74c8d94a2323464985e9096e1404047862b0fde31ec6aa855912b21b1440b87bf014e34d45ca8aeb15da0a240c9851b1ab6370c6e28d61179a1ab408a8d1501ba32c467988bf19f203342a289630d962e3c2208cfd18f6156469a8b9515da064c6ad81150fde35544ac86c5102e1efc0538aeb0512146c35680dd117e03342a289630d962e3c6798cf9177a32c46e28dc31a2a2f346468d610e4e134c205812f00b615e464985e9096e1404047862b14a2287c63b89c505da348416e84ad117211fc0738d9910f234a46828aed03262bac144851b0d5a34746794d058c0e3414687872099fb09d454682ed1a420b7425688b908fe039c43c8d2919fa34145de872117d2336c61d8d0e99b726bc6cc4cfd8c0e33f466d87209a1f28346878cca9a6b35544ac86c5102e1efc0538c7b0ab21fbc5798af50512064c6ad81150a361ab406e88bf019a15144b186cb171e34d457a81930fde2bcc1448d5512b21b1440b87bf014e146c35680dd117e03342a289630d96110463d85591ab604545c78cf319f226f45c18cb11b8a370c68a8bcd191a358464983e30bd212dc280808f0c56293c6d58739095a31d42a5847f126a320436d82dd11721f5c07388791a52336457982890a361ab457a819319e633e45de89bd17061fbc6e28dc31a2a32346b089cf143e27142d58d9913fe2bd40c98af30512146c3568d1d19e527fe30389ff141a37724ffcd050e41336613a8cd9158a2a1c2d589ff1ba61d3c4b3818d18761cb45b0883b1a021c842518acf16f223924ffc9ff1a0a1c8266cc60719fa336c3904d359a422a3469a82749a43355464985e9096e1404047862b14a236ac39c82ed05ba22e43eb80e719b2))) (q (q (ReplayFast.packedGroup 6 0xe646998d7f9aae35425d0cdbb174235fc20882fd1bf6316252ac9bf143210bc3508ca9021a26f449a881d1c9a2f7c5eb8be317d22954510865f036a0d546fc8e131476388c6548791177a267c5e880191752322c0938c43038135fe6dd8ba1082235fa74ecd7d16fd3a6e276885b050e377c6a5875f16f52eb671b8dbf150e2dfa63dcbad18f539ae71c8e6a9b2f365c68d4e999b8a29ac0828da2955716fc5554aed946a28ec5764cd7991e335c69f8e97150e35f274bce3917f93a5651f8bd09d1f38e47474e9398462fda748cdbf1c6e273c5bf4e8f97063a146f94e8d958a308c65b4e8b997a260471789cf1c653a264d189a71d0f257c5ff4e85939e35f26c5cd611b1637146718d329d0720cc63a4e8197e631d273fcdab1c4d39b66c68e7d9a0634c2531ca5f1a42298c4d189a717fd31763af8c5c9cd737cc5c18a871af927764ee89db1cd639f44ea8a8716fe2a3c4ee8e371cd639b273eca631b7d2e065c08a6319e939ee5cf8e739ce631fa738c9d516fe39c44ee89db1c5e2ff45c08a631aba35f42ac8d469cf339c44ed8e2f1be637d46be8b811cef34fc6ae8e6e9ceb35645ab8e73966631f2531ca691cd9399e7338d7c979b2f3453186070c42051a531ca5d14c62e2a738cb990ea2361c69f8d819b0239be2ac8db29cdb2e246434e6b991e276c4ea8d8d1cca38c2734cc1b1c85399e71c8e65950e2ff2731ce6313ba276c4ea8e391afa2a445478a871ace2ff45c44e6393ba27546478b7f18b72a2c5448b891acd2a166288c5b1509358e02b847910b224ac30382570ee219fc6b14e6198d636f267fcc3b188a33fa6f1c05708f2216449583831bc5397e02b847910b2181c0218d629af72fa4625836f0a8536c66288db094a7294c3ad844d1af52ac6598875b0dee2ac263acbbf033e31d272eca53013e35ea72dca530bca35ea664cb2b03a6332272ccb2b006e33226d3cb170f06369a72bcb310b2e2ac26ebc78d158e375a672cacb188a308c53d8c01187611f440a8ce504f535166008c451a8931b65408c3d0581291e5408a46965b2cb46364ad7989e2b5c0b74e55989e2b5c36c4b9393ea31145c94cb99436312c65c4a21944231840c24e5398c22b742af4e5197d2312c34f4e4f97d2312c02c4e4d97d2312c1ce4e4b97d2312c1074e4997d2312c2a14c4398862082723cc4b15a61342722cc49041534966348d249c87300462287e49a1331146844bf7988a300413d4c53988a300413d4cdd988a300426d4ad195a230ec66e4ad995b2314c5718702939b2b646298ae304d5316662c89cd1265272e4e584610a162fda5ffc05708f221643108de297772eec3ad86ab17fd30b64e5875b06e22fda56acc4d15aa30b2615cc4d15aa30aa5aac95f10b2236c5aa4d29945604b44348d289c8328ac23085571a5138fe5158343043e34a271eca2b0eb61aa46944e3b945604f46944c778fde06b463b85bd0ce534663f78d1903592e663f78c771731322619e8c89019a15126bec1931afa16aa6dfcdbf0325361e6c381929c73064c15583249c6f064c22084be9c6b09d4384859108b92e0e13a87090dce2e0a719c2750b2204526dcc2bf1b721d8a5cfcb9f057d346e15f832905912e161bc803b0e721f5a6b4c37905da35a45c24dcb86f200ec6b486689a5f34bc1bc4d379a6e0de26b5c2ed007635ac2014d9b85da10cc5c24d6d9ada0bb26c5cd8b05ba0bb25b5c13b043a2dac6cd4b6996d208f409d4a6b843a372c5354b9585121c845ca8d1a9abb0a246ae810a9c6316ac07c86569c5f00d42d54d979b2e0f7a6d6c0a10db636b43ab4d599ab20282716c699090d38ae3538975014d324e649831d0d4d368e0358da318f538a643c81dc9b5736ac0ee4e27807610cc3344e25807620243eb4e238d6e0b92710c54700452bf609684e515f92afe096844b157d387e096899a9c3b11840d78afc97eb11843808bf49c37118417d49ab8686170c4d54e19868603045fa4e1786861f3a70ac3430e39281647888651409384e478849c9c2323c43044e0f89c61d6455f4e0d89c6061c5fa4b4586c2153c5a24e0b86c2114c0844e0986c21cc44d54e0786c212aa702c3610379380e1b081769c030d843234dff86c211da6fec36107c1336e2f3833319b5277e2f3823913bd37ee2f387109bf3179c2ee4df78aa61c626fac70907ce11726f9c709121a2e0a65fc92b0c0e0e0c0a34bcd9256181c5e68cbe9be31d6c4318b4499eb1d6c0078afc98231d6c46a8c1095f31d6c28b8abe95331d6c1378a989bdf1d6c2ff8bf49b431d6c3ce4d538eb6106a5b7c75b03152b6e3ad8618995f19f46574d93843628125e8c47f14092db642f8cda99e71dfc6794cad8a9633ca6f6c13516892e461738b449947120c5a24dd581460422663c7f115f933061d88c109b3f20ac55f4da9831e2a626c1c5a71531327e45b8a9893d301dc4d54dc18b3e2fd26f2c9470d752bee0df88b899c71efc0534cd78fea134a6c6c0f9064932f61f381149913258c6444d63891e358a6f1c8731ac70edc5aa4dbd988a36f2632cc651ac535c66288d709a8731446a14ddb958e376a5d0cc5b000926de62f86fe99e331ac4a24ceb98d61a1a696cc6b0c49341e635838698ab31542214d3b98aa1d4a673cc551045320e62f826499bf310432c4da7941221525d4cc570a91) (ReplayFast.packedGroup 6 0x2bea797cb41167e2ce41c48a291a923a965258a4f1d492bf657a8d8d19c6371473186030732355c57e8c9d1aba2a345498f2e98db37f46488c6c9e632ca457c4f2f8ab2351c7474c9d9b1a338c6e28a511ad93c161b78f051af53cb630e8f229cb3317c6e28399062213d47168b73127a37e65fd8de0971315f47214e638c060e646ab8e631ada2a5454b8d671e0236246ae85589e033c044d48b889cc7398c69f8db31aba156257ecd8d19c6371464986030732355c4d089a31aba156405d8779122e35446c48bcd158a29ec23e8afd1ada2a5454b8add15c62d045a18b8d1e0236cc5c58d6f0e9e15f46aa89970022334466a8d8f16b6342443f8d4295fb15644ee8db31a7e35bc57e8df89b13323c6c489d5139e36cc6b68d3f152635f2598cc91194e0abc4edce01192238246538b1315ad26ae53d8837135536266c48d6d13b636cc69f8e669b132a346a38e9695fb1d3c57e4df99a6e37e45488a8f1b1134de5458a891b133c045c54de58afa39a257dcafb1bca36245728d369a87350c6d88b809ccf399c64749e99df635b45508b8c99b7183c31b8cdb13d136366c68b3115ea3962773ca7b08fa3b9c6aa4d1f8fce347a72ccda51a0634c472c89d513a632c45338c931c6e323c7808d6717160f347968bcd158a29ec05d89171bf6322423e857d1aaa004466a8d0902e2009c6464f0b92ce3c2a6efcc9d1bbd3cb65338d1d1acd3cae4b98bf71e53344c71d4b319b4a2bd45984d1197b60ce46884f2799f63372636ca6d19a602946364b31970e36346588a671e3a3c046b38b3114ce32c45c38f1d1e022e2c3a78d671e4e299c6588b871e3a3c0448b8d669e4f3c4c2be8ac5192639f453e8efb017637ec23e8d55002233546848171004e3232598c77917993a6e1c78e9a95fb15f46008a7b158a11f46aa8997002206c466a8cb71a12302c7878171004e2ddc57e49ab88fa1d7c6aa89ab002136366c68b311b4a3962598ce6d16622bd46d28b871cfa3c741638bcc9cb3273c7928d0314c634c47188c8e99b72c446924f21964e16dc6944e6d9b4a3c6c5318e6d1be93c6e78d8df29663363459889cf1e4a298c6d28c8f1c62340c6984b319b1a2cc46d28f210bee39f2792c9cf1b4a3c52598ccbd1b4a39b2790cf211b4a2e1c5ca8cb114ce324c5988a5f12be0b2c7898f25085e3c52792ca5f1cfa257c4df8bbd1e3a2fa46548a0f1a0634c46df810d1e4a309c5fc8c0118422b042be8c951a562cac68983fd14fa19ec787834512be268c77d8dfb1a6632c462b8cdb164e2ca45c08b91031a0aec0b88db11c16144c42788fb1cb22ac46604cdb98ae297c5338efb1bf63004560857d192a19ec1a28d031a6236fc53e8c27153e32a440e8cbb1e1e33445b78af90a4e0c3c3218ad9020a3c8c6738c3d0c3a318c66d8d1902563c32792cc4315da256a598cb8b1e022bd478e4ab197822ac2595cb2b16623302777cb231ddd3c8e08282431c1139f673e8f089e4336945c38cb10bf214b44af8bff1bc6323c4eb8d031a6238c278fcaa11e113c766478f1b9cfa38da78ccac11e2f15f464a4f15954236fa789cd0319113c3e58e8b1715f136366c68f0f150e3c2477c8d309bb7376c6c24f1192be378a712ca271c493c3e6d28d031a622e1c6588a671a3a359c7808c8f15ea38da786cbd71af52e161848cd29b1b3bfc6d28efd1a0634c46c681f11be637d45318e369c4b38942b48e2915ca2e12785c2bb1c113c265bf8d8d1c6e2ff45314f079c923c163408e4a9e072b145e98bdf196e35ba780ce8917113bfe6d28baa9dfb32c45338da5170e2f3477e8c8f13a2340c65f8d311716297c71b4efd9b4a2e1c5e68a8717fa363477c8d30979b3a245e64efb95422772649c6030732355c6498e2b1b8a34cc6b689dd1a6236946814ef99b4a340a77bc7611deb290463a4ef3859e32b2778cc0719a53a065208e809ddf04c427f8b969ddb2f1c5e28bd09dd7317c6a54ee997c23922773cc9b1c853b566658be90d4224d44de88990eba3b52739cb9f062613e47394ee5973e173c2b68eaa9dc71cac63e4ee196423b7e6178a529dbb1fe47164edb8ed226f2657c2931559290e2fd8a4312de2fb46574ed99db22e7a766c9c91d993b6643d88e71d553b5e5cf83c309363aaa76ace49178e2f42769c47d1aa93b46042814f05fe3562767ca0d17c2393a62ccb2318b13b365db86f919593b2e2348dba975f2ebc7544ec984da341a763cdb71c8d3b167238c9719153b0e6298ec19b2a366275fcd2d19f6322a5e4c935143227045e48e4e9d7b02546aa4ebb9bc22d8c6e74eb989620d8c4088e749d6f1a545674eb58b323ace5d789c919593ac65218cae97932f246564eaf9c9e284c6d98d6e9d573aac63f4ead9afa273c74b4d5996ae3564755ca4918f93aa64e4891919593a9e506881d1c993a9663e8c789d4728fc34a8d1e9cbf32fc4d189a71352397a750ce391b6634fa74fcdab1a5d310e507810d1379322e1248cdc97532c9c0348e40933f2a445478dee9a23260c6884e238946391a5faca8b15122fd262dcdf518b62e0a709c88d19b937e64ea89db1afa2dfa5bec36f1c9529965498b4494c329845328b7d1bdd39966e78d0d172d28866c68a2114c6323c6fa8e3111ba3992510ce371b7e37cc54388dd16fd31662d28cf09bf7368c6e286031ada)) (q (ReplayFast.packedGroup 6 0x338c79d8a071e7a3c946bb8da5058e39f2503cf3b14a23cbc6b68dc519c632747928d771b4a0b1c73e4f2d9b8a338c5338cb1191e3c046b38b5b9b8a338c68e4d77926a331479d8ccb14a23cbc6b68dc519c63c947368da51a0639f46988dbf1ba202dc5ca4f3b94a23cbc6b68dc519c63cec6bb8f3d1b4a3c745c38b5b179935de64e8f3b14a23cbc6b68dc519c6369478e8b87179a2d6e5288f2f1ada37146718cc51e4a36945ad8f1315822e1c78e8e7d1a6e15f46bb83451a0634c46df8ccb141e36344e189350d4230fc6208b8f1886313c5ca824714d63c346fd8f2d1a312d6e5288f2f1ada37146718da514ce32c478e8f010596359a79dca511e5e35b46e28ce31962299c7368da51e3a2e1c7808bcd0ef2359a662ca511e5e35b46e28ce3196233146d28b871a0634c471b8c8f1e023cec5ad81f117992d6e5288f2f1ada37146718d31150e3c245338b5b1acd3cee5288f2f1ada37146718da51a0634c471b8c8f170e33147928b7f1e7629447978d6d1b8a338c5038da51bb63c4c6818d311c6e3c945bf8dbf1e7a24d43508d8d14ce32c46478f011ace271c5c58cc51dba36446c64edd958215f42fb8d77172a0d142178a191a7a313c53582430fa62394624862d1c922f5c68c4f3b858e2f32627c0fb08aa26f26edca511e5e35b46e28ce31b4a340c6988e371e4a2dfc6628c8f170e376c6818d3114a23cbc6b68dc519c6299c6588e37191e3c041658d669bb70b1c5e64f3d9e7a2ccc2568a4b18f1281e6628a511e5e35b46e28ce31962299c6d28b871a0634c471b8c8f1e02359c5038a871e122d6c0f88bcc940f29447978d6d1b8a338c6d28d0314ce32c46988e37191e3c046b38b87140e2b145608bcd05963c4a503ca511e5e35b46e28ce31b4a340c6988e371e4a2dfc53e8cc517f2309c6c68a671962323c7808d67138e2ef45c58b87193a281c5288f2f1ada37146718a6719623c046b382cb058e2f32503cf13180230842be85f71aee2e5433d8cd51a562fa47878b2b1be22ca46cf82c713ee2f3450c8a3517a12d6e5288f2f1ada37146718d1c95fb10bc6214c9d8712293c6d78c9c998b36345288f2f1ada37146718a67196233146d28d031a6238dc6478f011ace271c5de8b8b1be62bf45c38b3d1e7a2cec5998389146a28ec5258a2918f231fc25680bb1bf62d6c54383cd00aa3c2450f877917a22f345038a7b08fa35543388011036234f466a8d4f1bb632242be88e51a1206340138c8c9bb7284c50b8ddb17292d6e10a8dc519c6299c6588e37191e3c046b38bb1171636945c38e891e4a36fc5bf8a7d16b63c4c560857d0ef22f343a7847d1aaa3b9c4cb801117a6306c60a8d8f172a34646a18803099e317c5574cc594a23cbc6b68dc519c636946818d311c6e323c6f98cc5189e29447978d6d1b8a338c6d28d31150e3c2450f8a6719623c045c583cd1b1a359c4e38bbd170e0e2451a8a3b149e28a45bb8c7d1b5e2e7c05d8bd11bf6281c79d8dc519c6299c6588f01122e359a79dcc890afa1de45e68a7b08fa355408d8011172a335450d8f3a989f29447978d6d1b8a338c6d28d031a6238dc7928b7f14fa36fc5338cb1191e3c045c58d67170e293c7528daf16520ed449a80bb1bf6313c5288f2f1ada37146718a671962340c6988e37191e3c0448b8d66989f3c4c560857d0ef22f343a7847d1dce35546068bd3183630544cb8c41172a346452981cf18e23942662cc9d07113cee68484ff1b092d6e6e28ce314ce32c478089171acd3cf664e83889927306c5fb4c9d94522ddc6a44afd9b22363657a8d8d19c6371457e89e91952180c1cc8d57193a2e346988d5d0ab236cc6498c21183a305c6b78c851956282c79e893518823c3279ecce31b8a35845148d969927327454b8a951b1a338c6e28a8d1526180c1cc8d571aba15646c48f01171636cc69f8e63177a26845c68d3116862d045718add15fa27a46498ca9135e26c479e8bcd158a29ec3a78b5b126a1c5412f8c8517d2283479d8ca9141a2fa449a8f0117161d3c53d8ac5135e2ef41fa8bdf1aa211f46aa899719a2149c5048bd1020631047244f3b9ade30042be8c951dce19ec1a28cd51a5631042ca8cd100221e947868d551956315c31b861d1b6a382479d8cc5189e1c545048b2717a233d43ae82b707ba3b745bc4cc583da331430e8e0919222fec0348de119ea054c58989db19d212bc6028d9e998b2dcc7798b7f1afa02a46624b5b9b1a338c6e28c9d1ac228a46cb4bd997b22d6a79fc2c703e239c279dcf2f1c4a35825adc8a51a693cf66c68ce31b8a180c1cc8d57193a398c4d889b3135e2a5c54a8a8d152635742ac8d891e022e2c6d98d3f13462e345a18b4115c62b7457e89e9192632a45078d230bf20b2c5bf8d511ade35f4560857d192a043433d8d1319a20ff479e86a1126a09f45ad8ca9141e3cec62b8c4113792d6e6428f37103a3a9c6218e4918ae2f2c5ad8d43050e317c5b98dbb04a6295279ecc9d1b1a338c6e28d611452365a79dcac1152e2a547808b8b0afa325466a89911a26246c16283fd068a19ec6688b4316822b8c56e8ca916b6350c43f80ef0ef617f479d8b3f167210d414e8e471bba2c8c4d64f3b8052382279cc22b052e3a7279bc42f07723a7279acb2307fe26b2799cb991b0d365e5a08b3f1672289c5258a4f1b2e) (ReplayFast.packedGroup 6 0x26841cc8d571aba15646c48a95152e34cc3a78db3171a36344e389e91b4a2a3456e8ae11a6234fc74780bb1aa2364448b8d6f0afa2b146f283451a362ec45a18b4116722ef410a8dfd178a349a76ec2150c060e645b98edd155e2f146934ddd9afa2dfc7548e249bab32145f48d269b4f0e8469d4db1951a36cc69f8e8f07322dcc7668b7f1afa346c6b0827d042a3b745578bcb1b7611a47124abd994a15f43a78ac51c123c2c67a8b65004e233c71e8d4b157a1d146aa4dfd958a379466a89911a26246c1fe83451bfa19ec6528c1b03062b4c620857d18021d3c5578c5f1a96233c5ae8f0b1b6205c415d84091b4e103457c8643095e37547238ddd0eaa11145234edd9ac203a47124d338c060e646ab8d5d0ab236244d08bcd1a66180c1cc8d57151a35b43bc8e789a6736cc69f87791d1d3d366e28ce31e4a369473e8f4d1cda0b1c6994f15903a3c52699cdc519c63d347368f3b13422f346998dc519c63c9479d89a1179a36947a68e6d1df6299c6588f011716363454b8edd172a2cac35089c718823b6c5358935141e3c3468c82cb1e26058c30e8b9a965717e46fd4d3399963c946d28e7d14fa2fe46138a6719623cec7808b8b1df634cc6c689c7177a2a5c49a86a1188217dc54f8b9517d228641658f1318023084560857d192a19ec1a28d2b1bb6281c7878b2b157227dc5e884f1137a17e461c8b791bf639247268bd718e23464529861d186a3c2c5ae4b9b95823c8c1a28c949db7283c07d8eda9e9b37146718f251b4a3bec79d8e7d13422a5c66280bb1bf61de45e68f4d016e37146718b9517c2332c23e8f251e7636945628a6719623c045c58e7d14f21d3c6aa801119aa265c65286711c0a37fc69e8bb1184e3bec6c5821518822a7c54d83f1122e3c4c2be8f5b1e9e342472284ff02e2009c4728b9b19ea34947918c3d155e317c0748b2f16d13d366e28ce31e76369454b89a10ef22f3449a8f4d1e4a369405b8e7c9e9b3d345ca4a97952e28a478d4a979cc637146718a6719623cb44eacf011acd3abe6228bdf1d5d3c6e78d89d51b162a5c6cb8d6c952f3c6c6e28ce31e493c6e5288f1a9a2b2d0c5a08b231a2a16dc66383ff0dba26b278dcf1b19c637146b68a291b8a365c6b04a958c060e646ab8d371ce235b454a8a9719333c045c54f539aaa3d160088cb519aa34240b88f449a3730f43ec8d1a9b4f1034562857d1cd219ec6528d2b19aa306c600840915a629746208ab91b4e2c047a98b03047e326455884cf19822abc7758bba9a3738b43af8e089e373c6c68d8f569b732c7458c80809ebb2c7458c83c09a3736941638e7c9eaf3d5c7364afb8e9e2b146658a7b180215f411984991a7a2be433888751aa93d5e78d8da51cfa02dc5ca83f118823cb47ab8efb14ce32c47808b8b1452362c6628f1b177a36344e38ccb17c2245c789857d0e9e2b1453d8a27149e2ddc7128afb1b5e346c7ae8a1b1b72183c67f8f511b5a32327aecbe915da11ec7274f5b96322c74600857d1e1e12641e04f558afa1d3c5628a7b0c1e33fc5688f510ce234241278b5c9b5b093c6844d1b9a3636bc61d8c710e8610dc6dc8dad038a33e27abcf1b1eae3d527acca3f0af62b3a7abcda5058e39f27aacf1b1b4a39b473e80b7172a28345f48d8d138e2ef47a68aed08f53d4e5658c0108fa183420683a1196e15f433d834519aa2be469e8e051b4e15ac5728d249ea333540088f4b8e9e35527a7c163182a390a7a6cdd1154236fa78dcf1b1e9a3c6c4e989cf0c060e646ab8dbf1aba15647a78ce31b8a36246d98bcd1e9615646d98d891a7e274c5e689e10ef23a3a7a7cf251e353d367928ce31cc637127a5c2cb1a4630846b74aeb820a2baa78dca511e36338c6e28d611ada28a46cb4f339e66260262ec93d18b93d262128895155935366718b731aae35346a84f1b9a66299c6588f2d1e02359c6d28efb1ada26845e68f1b1b1a271c5de89a3171639f46138bf91e92299c6588f2d1e02359c78d8da51cfa34cc77d8d6d13422f345c58d8d1e9636446c64f4b9dba2e5416585f91e2637ec7a58be9141e271c5de8aed12b53d2e6108ac10afa390c33d8b6f068a300461389c71882244c54e8f0f139a3d2c7018cbb141e313c6218a6b1d32315c1218f231a7624f45f54f4b9b7e340c6984f49999629f416585f91e2637ec6008c210afa17dc5608c95172a19ec6958f0f165631047a08a6b14322fa46818d311b7e313c576895a9e8f0ff46858db11e8b009c6634f43911626f26a2cd2b1a8a2fdc0138e1c9e832b042be8c951a260ff41a2867b09523c8c0148d4293b72b047214b7993de3c5276ec5f71cf9376e33d8f31140d35de507881d16b710bc7244f2d9b4a3c7278dc9a11b4a3c6c79d87791799281e33d8cd51a563c3c5958dec937326e46e4857116f53cee6d28f1c998b29447978d6d1b8a338c6628ccb1e762a1c6d28d031a6238dc7848a0714a23cbc6b68dc519c636945c38c8f1e5a2f346c68b5b141a046c5ca4b5b9e7a299c6588f011ace2ef44e48a1f1a4d281e5288f2f1ada37146718a671962323c7808d67150e36946818d311e122e1c6658a0716b607c45e64a07950e29447978d6d1b8a338c6d28d031a623c245338cb1191e3c046b38bbd1b1a2e1c6f98779179a32744e48a1f02362e545068d269e7729447978d6d1b8a))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc5ca8dd1154236fa7a6cf2d1b8a338c7928da51cfa3cec4d08a6b179a29e45338cb11e022e2c7a68ac50e9e34cc77d8f2d16762cf448b80bb1bf63c4a7a6c2c71cd937ee6fd857d1ea529ae6998dc519c63cb46d28efb14ce32c479d8f0117163c9473e8d8d16762cf466282cb0bf226cc4d887791e2637ec73685f718422e545358dc519c636941658f131b8a338c7928da51cfa3cec2fb8b951432271c5de89a31e9a398c5f48aed12b5398e7318c4f1b7e340c6984a6b999615f45608c951a8a19ec3d28b6f139a15f45608c95068a32ec50c8c211cfa3bec4e389a313423d34535895b1bee1a6c7088f1517f23bec6c58f0d1c9234645e5861d1bc2244c62f8c7b1b7611a47124a6b9db629ac74c87d304862e6c62a861d18ae34646218f0d13be04aa731cdc519c6299c6588f0117162cec59e8f4114d53d362178dbf1a0634c2699cd331e9a338c7318dc49e9b3d345478a911a66359c7808da51e3934ce7a68d3319c637145498a511ad9368e61a8e3c93d31e345cb4d339a663d346d28d031a6238dc4f48dc51b4634cc7a68f3b1b4a3bfc5628ccb14f6340c6988e3715222a3c7808b8b087e11f46aa801119aa28140f889171be52816644857d1a1205c40138c8c9b47368c0f880bb1be53bfe7a68d331dfe283408d8b949dff34cc6c68f4d1b4a3bfc6818d311c6e331408d8b95140a2f846798efb1b16118c7124a0583e237ca679cbb5143e271c5de822b123233cc7088e49020628d45024eff9e9a36945438f091a0634c2699cf4d1a663bfc68e8efc9a673d346d28a871e12340c6984a95954238da7a6cf4d1e5b398c6e28ce314ce32c46b38f2d1e0131765208bd09b1328347864f4d8c060e646ab8d5d0ab23d346c489a118ba2f3454a8d331b1a2a5c4f48da516723cfc5c68db30e9e2b145708add199629ec6718cc504be372430183991aae35747a689e9167215646c489a118ba2f3412f8c8518822a546998d8d152e369479f8b8d1b661d3c5628d3115c62b8456f8add151a332c53d893518a211f46aa8671132e00440d88cb5197633446528cd51a9e34546828d4d1e063b345128f511c92284c6b7857d1b8537266a883f51ade30842be8cb70cf60d1466a8ced194a34f46488dff1c0238140088d550c6e0eec6da8dc918ae16546208a8d1ac223147668a251c4a13d42348cae9b932dcc5fd8d4b1b9200a40a98c091c12336c56b88e5162633a47224f519c0a34f462481cf195618741848f0b1a4a239279fc6030732355c79f8d6c98bb363454b86030732355c6ae8f4d13d236946998b39198a3172682c105048612a469d4c5d9996180c1cc8d5718ba34147a88ac1184226842ac8d89152a15f472183451aea19ec6528b4316822b8456f8add151a310467189e91ac2271c4d188c50d42180c1cc8c511e8235346da8ecd01f628946278a19190a22ac7168e249a0b17e46a84c5d94a235b2716c29308d23d245568e2d18be31727a8c5591ea215644ee8db3059635ba7a8cd6d171a36cc1658d6e967334cc66586030732355c6ae8f4d13d2369459c8a7b134215646c48a951ea22b2c6828acb199629ec4d18e711cf2309c05d8d510e9e15f423e8f5b1aaa265c0088cd51a1205c40138b77170134166b68a8d16822d0c6d98d3f1d1e1d3c2be80bb1aa23d4e23e8f529ea3156430183991aae3d442ac89dd1cf236cc48b8d6e9ea335b45468b8d1b6634fc6b789171d1d2ce64d085591b12180c1cc8bcd167235b45468db31a7e1de47474b399aae1de473c4d339a662ce47a686030732355c6ae89e91b1a271c5de8a9704be32145f48a0d1a4d35ee4b9889f19e9288e5058bdf103a3922512cb7f1a8e35f259cc6030732355c6ae85591e9a36244d08bcd13d2369459c8d8d0c060e646ab8d5d0ab23d346c489a1179a34cc4f48da5144a2a5a59cc5f91aa128964d085591b122a545078a5d14b6338c4e389350d42180c1cc8c411db636d40828243144a2b042be8b9b192a187433d834519762ce454c8adf15c634ec6d98c571a7e288a512c5590c060e646ab8a250ab22a346b689dd1b660b2c6b74a259ce235b45c68db3059635ba511cc43137a35f46ce8b7e967331044f48559151a17dc6b68c8513ba3c346558d309a673d344f489a10c060e646ab8d5d0ab2362454a8a971a662ce46b68a23144a27747388e790c060e646ab8da5017635446ae8ce3158a29e469885591b661c5449a8c41016e32145f08a0d1dd235ec44c81691956245c6b78f4f1ea2315c1d08d051b693ade51f8a111d6d2ce64d08f4d0c060e646ab8d5d0ab2362454a8db3171a2a5c6c689e91b4a34cc5468add15c234c469f8e8f017635446c889171ade15f43a78ac517622d0c5a08b3915c62b7c6718d61198a31046ea8a0d05d21e546428de5030619ec1a28cd5197600444d98db1157a29bc6d38db51bba2b146f2867b068a33540088abd187a310410a8b6d1bfa01c45ed8e2d106e32aa6eecd7d16fe3aa47124dd58c060e646ab8d5d152e36344e38f4d13d22ef46ea8c410c060e646ab8d5d0ab236cc54b8d8d1e9a34cc5468d3f1d1e2ec46b08cc5030637743018a971b1a271c1cc8d571aba15647a689e91b4a26846c48a95171a2a346d98d3f1d1e02ec6a88d330e9e245c6b7857d18822b146f2834503062ec46718bbd198a346c76e86031e9a) (q (ReplayFast.packedGroup 6 0x3a9a772c09515a138365458a891c1929465da822b1d5129165288a449cf728a45278a4b1cf5361e6c38b8317fa212448b8d211e213a1642489171e21275671b8c8f1be61de45e64c5b9c7237d46f98c5b13aa3a1271acb831bea34da643c9d113ae2732534c46307e23a4273fce7f1a6536065798d5c9d5b2f347568d8114be29a472f8c869de72a3c5448d479a8e3ab262ac66502be2c6c62a4d1f946e347c6d74a7795e619ec1a28af9192229d46b48dee939b399c69b8b7f1afa2bde5488a8f193129365268a49166e2bdc63f4e9d92be399c4ea8d371d39364e51d8d9294c336cc16285291a2629846988d6f191632aa5aacc8f179935266fa8bcc99ef363c70a845119ed32764af89d51a6e3a426d7ca29144e292c5278daf193927565488a8f13a936be5998b351b5e352267dccfb1a1126e6417828313712bc65618aef15e20ffc6f88b21029e341a780cbcd1e020b2c0fa8b549e83269c7a04ec18f5e2b247604cf9987631ac67c4c59958e0c1c62c4ef797de065477b4bb793822eda782ca0d1e09395e6108acb18a53c4667e8f1097832f0472b4ab195062ac258dcb1b14ee273256ccb1b14ee2b62598cc191661350e4d38d42950b30fc5424e658d7e399275fcac11d7d2bee57d8ca89eb72b047ad4ed594323b52718cc031c61352e6188d4a9e6b2b1c79a4ee795963b9a627c9c3189d33fe5668cfe976f2edc7794de59582379276dc9c31db53bbe5668eee97930ee45e44e139582384a65bcacb196d2df65068b7c9cd32b247344ee18d7e3b8262dce3518b5298e5648e689d23298c7484e359c6a269a752cea51e6534de6908d369c672bcc2fe873d16762cf47198abb163e09b46968529108a33d46e68ee49c672bcc61285fd0e7a2cec59e8e3316a22d745638e889dcb144c6f54b518e7a07bc0cd8ceb16a237aa719c73d1246144c6758d0d9a1a37aa574c6b519593bc67788de09d5b3ab46474d6995022a0c6694a459b3629146b44e9f9a662b9c5778e9e993b34cc2568c9d18f215a46a48ae91a5d36166c28f091b6635ba6c2c9cf1b6635bc6df4dbd98d636f2699caf31a6538be27f8e6e98e72f8c0b68c729c6b37d44e889d71c6a2a1c7174c8b958230546454e8b97c6392a62ecbbf18b9376e0b08d009d572e7c39e86bf1d5539966178b211cc93cbe7978dda940f3cbc5034d819b023a2a6b5cf2f14a235aa6b4cf2f1ad135066c28d40993f3cbc64f4e2f9b0238ba6c1cf2f1b05328e7978ca29bdb3cbc6f64b919e5e2e425a2cf2f168937c67978df09b533cbc6d44d879b0e38ca54ccf2f1531366e7978d9a9c6b361c71a4d499a923502768cd411a923b446c28ee516b13a064c98e809e5f2bcc79749a18b6e38f25d4cb6517512c2e6958b0a9e57308c6188f2a93d32c8c4f44f2d847e391a5ecca0b17b12e765ce8dce9d1330c458f8e6498eb1d542c48dea9acf397c6b34ef38d6a3bca718cb651c6128f65f98a3d0fba041c63a4e6f9842314a765cbb9001a3b2a584c0bb1aa13b2e5f8880d1d952ade55b856a96e32dc45848dce9ac7391c1af8cdc9a9712d46128dce9c5305247674cef958a15f46844f2f9e5e34cc6778e291e5e34cc2b48ae5144e34ba741ca3d17de3a0a75bc8251d6d2c2e33c8dce9c472b0c7114e159c2a2c2c5bdcb7b1a952f366908bcc9353323c6b68d311c6d2ffe7138af11b5539f653d8a791c563c967928da51cf92e665338cb117163c046d28f1c9a830e246a04d87930236063a88d3f1b022e646c349a7934e268c4af89a917fd3cce5148b771a8235241c44d41944e2bcc6a08d3297d72c9c5738a7d15162dbc668868303da168c56c4b5396a62faa743cd21179a3a1c690877917993a1e3448e86973b38f426c4e1f9c3e0312760c2bb1cd205c47604b879aae2e1c6ab8b9d1cee323c6ab8f33122e257c42486f519fa358c4eb8e6e970f37cc6ae85591d4237d46908bcd170e37d46908e891aae35742ac8f2c970f35f46d98d3e9e5b273c6d98d3f1c720b2c62d4e7793a6276473b8e669adb340c6ae8c849a1729bc6eccdd910ce342a737cd7d1a7e35747374f3d906236aa64ecf3d19392e7669086f517992cfe6e58e27148b2b946d54e3197f6304269acbd103ae34d2771c511118a31c47718ed0954b11f453d8aa51aa93b8e5218d651dc631e275fcc151d7d298e5318e31191d2df65eb8b7c9a672bd46994e319c62273c7844ba1948a2e826decc211b7934ce6998b3f173a29446b64dc596762cf413689ad0f7a1b7467a4f0597ae3c125cecd33173a37146718a6719623cb44f18b871e5a37146718cb114ce268479d8da51e022e2c7368ccb079a34745e68cd7158a29ec6998efb16762cf448b80bb1bf629aa66bc1f115292e1e6b38f011b4a257c5c38cd713a22eac6f14d1d9b8a338c7968a871a3a3c2477c8d309cdb37146718da51e7626847968e6d179a3c4c6e28ce31e5a3cec6d289a11cda2f3408d8b95141a3bec6c58d8d198a2f845768cf31c492bb66e28ce3150e3c2477c8d309e2707c454a4e2588c63892736cdc519c63cb45438d1d1e123be46984f4d964604c427f8acd17ee344c1628eef169a26b2535cd0319112a5654a8df29e5b37146718d8d1e5a3c944d08f3b1b4a39f45358bcd1e9a332c05b8b95058e39b47898bbd17d211ec50689c715d93c4e6d28f251cfa) (ReplayFast.packedGroup 6 0x34d65068be91a69358661d8aa11ac1362e72e8b9914ce1d3c5ca8ac51b162cac79d8b951e0e31046c44f3b99963cec4b38daa9e7708cc69e867115a1362e5f48a1b1a6b36bc5de89af1a4d3c1e6d78e5d1732299c3a78da5177a2e545628d1906123c1c5cc8da5172a34d45068a1f1b153c1e6548ccb0466271c69e867115a23aac5954d359baa2e545068c411c9128ce6d78b41146628bc69a4dd1973236945338b951cba37445068afb1e0e287c6c54dd19b5e39745ca8b99195229446d28a671ba2309c7848d031a6137466d78af5195229446818d31175a3c246e882c715292bee57a8ac517c22f7c54a8a6b03e23c5a783cdd51e0d37466ea8dd115f6245c5354b959e762e52702ce051e163c8c6924f3b9cba046c57a8e5d016e3c925f6cb771b5e31c46a08ed117da31fa72ece5d1b5e2bd45cc8bbd1e762f344df8a1917d2349a72ece5d1729362e57a881d1b153c566ea8e4917c62bfa72ecaf51cba312c78a852b1e4939765cc8da51e392e6657a895f17312bfe5258a4f1ce92ba66d789bf12322ed45744c999baa124464c4b0595ea2ddc6658a7d184e3d6c7aa49df9646277a790cc310c923c82559c8e515661732581cb03160a2bfc76f8e5d00ca320a59dcb3b18f936366818559183630546428d8d1955287e6d78bbd143e27146934b2b96ee39ec6a04f3f96ee002c68a815b1e7e328a78fca1f1e3d351e57a8d46948f2bd45458a891bdd29b63aa8a6c978b02ec6fa4bbb95ea29fc5dd8a8b1bdd3b766178ba69e3b2bd478e8a950ef22f3268dc3471b5d37f63f38dae9bbb23146d74da784fa36ba55ec7151b5d36c620a8dae9bab24d46d74e718c2636ba716c7911b5d2d060998dae968708546d74d758d4236ba589ca7f1502378256bcdf51e01289623e8a2499b72a9c7234caf831a259c4724d6195ea2d527a8c5951e01289653d8f4a9e070f340ad88e49a9b15f46844bab95ea2eaa682c57d14c62ddc5648c1b184e300433d8d2b001634546828df1153a3c3a682cc27153632d268ac5cf1c4532d6695800b0cf630bc79f823f18212a365f3808301c62aba56fcaf51596308c40a8ce518a629cc6f7867a9c3f387c6504ae39816314a563cac7180213fc6cf8d09199f1b546aa4e699a5639a25adca1916b5376e50e8a3f1bb52f765ee86eb199d3c067808bcc94cf2bd45334e6d95ea2f8c50c8c9913ce39b2679c84719e537266558d6d1b1b0ee46c44add95ea36cc69f8e39151e2b746b789171b192b7657a8e37191e37cc3bc8bcc966b2bd458b8b35164a38726a2caf51586297452d8c1b1a8a2e363bb8b8c98f32cdc59e8c7d18f1347e51a8d1e993b2bd471b8c8f193a2ef44e38daf17d228346934ee39aba156259dcb33167631fa751cdaf0fce3a8a5cbcb230c1e2e5a755cbe91436349a514ca291d553b465148ed09e673ccc042814f1dc539ce5148e729ab335647994a55939e295275cceb91e653b5e5148ed69db328a476c4c7f945231fa5abcb571e6531e663c8f32973f28a45cf4e759cea3cca5acca2916b12ebe03d8bae95c330bc59484291cb52e363788c9e9e7f15b45618e469e5b304c7964ccf97e2333a64ccbe31432393a555c5bf15561e846b24eb18b322fb65f68eb093bf29f457c4a5f92be297c71b8c8f13be37ca658cc011592367a7a7cac11e9d34ce6998e7f15de37c253aca7514e608ca533ca6719623cec64c4b399a260ff46504a9780d238f278bcf17058e34ac55d4efd9882288a4f3c9e71c9d281661281231b9d279e4f38e4a9dff32fc5c54a93954e391a4efc779179933f62998dce975738dc6478d3717553cb65618f2c9d8b08fc7624f019e0207d41658cfc9e87270c39a8f42973728245918bd11436350274ccdaf126a374256acc1901fa2e9a6a5cd4b0bfa048c56a4c7b94ea29c457c4f0d983639a41af8e469577296c52e8c9e9acf257c5488a8f1acd397659281db1cba38ec2148aba96ab38dc5348b5497b336cc6d781331a6235bc5ec8caa9b1336bc49a8d8896b72f5c0e78b5a9e2b17dc5ca4e119a56002c7234cd780d2335a64bcc1b1c46325c7094abb8ffa2b52675ce3f108934b66968abb19d537de566826d1a593afe2d28ebe9cc72b344988cfb172d33ce2ca89131d5938966118e1295db307c7114cc586362b345cb4bff849e2b341ff8d06971f30fc2958b8e9cfb2bcc73e4d3397fe34ca7a2caf31e893d4e5798f529cef2bcc73b4f2595e63c925cccaf317312cfe59f8d3293532bcc4d44d6d95e635b25c3caf3170d35ee5798d7a9eab2bcc7aa4f3b95e63cea6a2caf31a893d1e5798f469df32bcc77c499f95e6267a5facaf317e9372e6e58d329c332bcc70c49a595e62692713ce271a6535765798d5c998f2bcc6634b5d95e62d7267acaf319e938765798e1c9b832bcc6e04d2f9a5e34ca6f7caf31bdd36965798da4972b2bcc5ca4d8d9bea3c026c5cd031a622eb2608cab1182127ae62f896b13d60abc68b4ccf901a333a789cc8f1be60b1c5e64c9b849e2b4464d8cee9b472ca42db8da29bc704c4591826d13592eae57b8e909e6b183c79a4ccd98063332793cca90e760d7c7938d0693432c9c61889a0999b19b46668dfb94fe2a0c6084efb82623cd266bcb2716ca38ea68ecaf3133e265c552cac5154938365798e0c9cdb0ee44e64e899522397c5c54b51852e))) (q (q (ReplayFast.packedGroup 6 0x283450f4dff990a245c5354d8f9aba38dc6478bcd1b1e374c5438f091c6e323c60b8bcc9b1f353c6548eff190a3c045354d4f9c6e323c5e68dd3150e3c246ae85591b923c046444c179756257c71b87791a46305c6f94d9d9ba6211c71b8df316aa2eac3bc895e9dff2afc5d5895f1ba62a1c7848bb5138a3bfc1dc8d9d195a06ec4de4a158bf22f3264ecbab12be2a1c7848a0d143d2afe5d58e2b1996257c6e98a871e12357455f8c9d19952afe6428a6b1416287a6e9ce37191e374c5e68eff1aba2afa77fca19142a3bfa55fcbab12be38dc6478bcd137e2ef455f8be91a4d26ae30e85fd1bc12afe6428f0114d5374e74882c71ba5300e6018b27157d3a8e4128ea31d6e0c5c57f4eff9ada32226e9cdbf1c6e35742ac8bab12be37cc6e98bb11dfe32246b68be110063a646658ac501761d3c5ca89ab1dfe374c71b8c8f1be636fc6448d6d1d322b145d58ccb12be32a405d8b95144a06c46a780111b1e19c46ff8d3d132e2ef44e38eab0e9e39145d58ccb144a06c46a780111b1e19c469e89970e9e38dc64783091eba32842db8b811df62caa722ce451df62caa722ce45170216dc65049ab955e133c3ec8cab061226ac6218d169c8b2cf47228db89943317c23e8bab1bbe328415d8a8f19e93bfe5d5895f1c6e245c6f94a8f8f7a2caa6e9ce371be6323c5d5895f0ef22f32599ce37191e2f345d5895f0ef237ca6efcac508fa377c5124b6196c22ccc6e94af19a260b145784a918f5a13646e78ba70e822cb2738ce7115222a3c77f4e719d5a2a2c5448efe96e330cc3478b70996f297452d8c1b023602dc65b8ced1b5133366188ccc9b8b15646d3cdb31a7d31de6c48c769a97001c0ed8c31096a2c7c6a58e3a9bbb0d4477a4dfd829e02146f84d8d8e6a299a54ac57d1582298c7218f19152a355c6218398952b37cc71b8d31152a2f4c6ae85591b1a32146bb8e6b1b6634fa6eacbcd1d32399a5a1cc291802308c6178c109e3f2fa46428f1e9e8f327c7818dee961730cc5854efb8dba3bea66ec24f19b9310e5138a4496ef38e46fa8e991d9e23747334b09941a1de45848e6b085e3a9a584c3b91a462f4c7274b9996122e626bacd7516ee2bd461389e312be34ac3d28d130cf630046108f1717f22f346f08c41153a26fc5378f0f1886315c7a34a8d96862a325adcdd516b5376e6fe8dda9cdb37547364d4596ee3512555cddd15553bf66ea8efc9d573aac6d749e79baa279a57ecd7515f92d5657a8b549d1737547454eb19d6236ba5cdcb9b1b5d2ebe5d78dae9b0b2bd46c24b7d9baa2df2779caf51de5275657a89d494ef2bd453b49eb93d6338a68bcd1719c5383657a8e0c94c32bd45304c8795ea321a68ecaf51a39273657a89cc975b2bd45d64e9d95ea3a72639cdd518e52d466ea8b5094a329446d74c5d98ba36ba719caf51c6528a65bb8a2898b72bd462d4ecb9b4e3b2a77acef51b5d3a067408dae9d073a0c6d74f599bfa3d6251eca3d1b5d39f657a8e7c976f2edc6d74f4596ee2bd47a24f5395ea2ddc7a94ed196ee3b42579caf515e63712750caf51d412a5657a8a949d5f37547574d7b96ee2bd46bd4eb79bfa3ada782cdd51e093ce657a8f389a4f349c6d74f4196ee3d027a4cddd1e913cde57a8f369aef37546bb4c4f9aea313a6a1cb771a853a3e57a8e8e9ccf2bd47334edb9aea3b6a511cdd514453ba66ea8ee89a2339c46884eed9dda36ba76aced51b5d295652a8dae9daf2ddc76b499f95ea267a5d0cda717413a9e6ea8ea694cf35d46214a43948636ba754cea91b5d2f265e48dae9d9b3b346d74a6596ee299276ccb771db12fd657a8bf49d9f37547674eb59d6a36ba759ceb31b5d31fe5bb8c7e9c332bd470c49a595ea2692632cddd18c932b66568dae96d72dac6714b7396e6338a715ce2b173136fe57a8dbe99472ddc6514b9196ee2e425a2cb77168937c65bb8df097032ddc4d38b80998f2ddc57a8cc696bb2bd45bb8b5c99eb2ddc57a8cf49c3b2ddc57a8e1c9b832bd46e04b6d96da36ba6dacdb519c52e566a88b989bdf2bd46f74d7d95ea35f271bcaf51c6d38e657a8e3897272bd474b4e6b95ea39aa5cfcb77173d2f465e88dae96b32ddc5ac4de99baa37a25b3cdd516cd2d065a08b92974737545d14cb99baa32e2728cdd51ca1393e6ea8e4e9c9b37547264e4b9baa392a724cdd51c9136ee6d38dba9acb37746b24aaf96862aba556cddd15592b3e6fe8ace9a0337f46804cd99bba336255ecdb10779330e6fe8cc2990337f46404e2d9c5a07024decd751379343e55e8d0e99c336c46704e299baa39cc7144bcf944e2912585c89f1c4a308c3478b0a9cf72ddc73d8d409def2bd45bb8b17163e33d26f6cb77163209b46f64d7f9b5e2e646b58b3f15fe0e6477b8d7e9c7b303471e4c9b8e9e326a519cbcb179e28ca72ecdb1138e264c520846914721ae269ac64913413d0e6ba8f4299c7338c5cc4e7396ee39cc3a18d409733375457a8b991a6a312472e8b9514ce369457d874f18822a9c7248f251436284c5358b0516552e666d78b95173228345de8be9135e349a69acb95173234d45bb8af5172a2e645de8e5d14ce369457d8dd113ee32a44e38e9519962c746b08a1314d63d545954d619b5e32a44e38bbd17d2349a74acdaf17d2286c74a4d8b982a32da6e8ce5d1b4a37446c58d611c4d) (ReplayFast.packedGroup 6 0x56c72389911c2e36dc336852b16052b5e7428ad6961b314c5868e429b53296c52e8da89d0b2f3c4e989d11d0927567718e38975735742ac8db31a7e38e25e7ccbd1c7234fc6d985591aba355c5e78398996b2b0c60d888d1c853b8e7718d3e9da7351c5e64a7194e629c47694a6f962637046d48a6f17f237826cace6f1b2a376259ccb3918a5281e5698cb5140d2e3e6988dd29dc73b8c6d94dd39ba62e3c5d5895f13aa323c748811b1ba5323e6478bab12be38dc3bc8df2991f38dc6478bcd016e374a76bc9491dae3502741cdcb1d062bfa754c49b078637c255ec57b19b1318662b8c610aca2af26e9cdd31aae310c1cc4ee19ae63b825dacbb51d51374e71b8c8f1756374c77f8ac113c638ac7a08b951b7e37cc52f8bcd0e9e3d1472e802719de34ac71b8c8f179a27746cd839918822d547138baf175a3c2453c8a9f1536355462b83a11b6a0a4c6ac8b7301d22ab272ecbab1ba63bfc4f18e2b1e822e5471b8c8f199636fc6f98a5f179a3d143a7895f1762271c56089dd1b360e646008d5d1a5e0d445208c4116aa389c5d78e5d175a3c245b98e99184e29e454f8a9b190a355462b83a1157a36d42fd8293015234646338815047605c477a8bd517de26e45ab8b371c393466677867b068a34ac787867916ba3c2c61e8a8d16da23d43ca874d020639d468c8eed184630cc4f58aae955b11a45564d5996ca233c4dc4f458afa2b044af80111e8a33545738b37167a33bc7468d2f18ce35645f78ddc9b7f332c71b8c8f1b7e389c5748bcd058e32247844f419c6e323c5d5895f017637cc7a08b33058e2f327a0cbab1c6e257c05d8df3191e3a442fc81f11799278e6e98eff1756257c71b89e31e8237cc5428e371ba63bfc4f18f411aea37ca542c0bb17293d0671389dd1b3638dc6478bab157e2f345998b951756257c6108e37191e2afc5e68d231e1229f46008f190cf62b046138f0f17f22eb439a8d2b0f4a26fc1cc8a9f1e8236d422a88f9052636344de8ca9143a2a145b984691e922ab468b8c5f127a3782542c287150a04c45954b33975617e44af49e39ba62eac71b8c8f12be278c5ca8b331756257c4f180bb17292cce6f98abf0bf22f324f1cdd317562ee44f189131665278e71b8e911aea211c6f94d759756374c5dc895f187e275277fcdd31c6e323c5d5895f1dfe35d45d5895f1c6e323c4f18a691dfd278e3bc8bcc9aeb37cc6108d75179a244c6918f089aeb2afc5d54bb98e9e2ee26dfc77b108e2eac78c8ac1199638dc6478dbf1aea3a4252fcbab0ef2257a77fcdd31c6e323c5d58eff14be332c7158ac10afa278c5748bcd19123c246d88c2714f2315c6c78f4a9b63297c5d58e37191e3bfc6658e2b15d22f346e989e312be271c2be8ac11e12309c53c8d8f1e96103459589b31b61322671b89cf175e36fc0f88df29b6328fc51c8db10acd2ba65d5895f138e2ba44458c8893c72eac4af8e2b138e332c71b8c8f172a2e641e98df31842278c5d5895f138e0b1c784891919c1278e5e68d23191336345d64a5f9dfe374c5d5895f1c6e297c6448e9113c60b1c3a78bb91be602ec5ca49e39ba62eac4af89c71aba2ef471b8c8f179a278c6428f1d19123a445d5895f18422fe478c8d2b1a261e941fe8c6518e2342c1628b2317fe36aa685cb2b0bf23ae45ca85fd102a342c6f04c6597563c6468982c5158230046448e91184e29f433d8f0f17f230844af8c65143a2cac2fc8b9509fe3d3477d8b7b140d31965d58f191a260ff469587a5158230046448e91184e29f433d8f0f194a354c5fc8c21111636fc39a8e37191e257c2fc8c4f1e862e544f88d6518ca317c63080d51bc2350c7a0893d07762daa52fcdd31c6e323c5d5895f14be2a1c7848f17184207c46918bcc9e2f2eac1e68dd31c6e323c4af8df31e2e2ee43bc8bcc9e2f2eac4af80bb1729297e6e98bab1dfe257c71b8e91184e29f452f8e911b7e2b046548e37191e2eac4af8f17179a26fc6c6873518861eac1cc8bf11729297e6f98a5f144a02ec5ca4b7b9b4633d25b5cb7b16d5278e5f48a191a4d32265d5895f1c6e323c5438f0915d22ebc5e681f11be52ee62be8a7b1dce302c512c57d1582363c5124bf19c6e323c5d58ac119523c646ba884f16e617f457f8bf112be2ee462f8c01184e29f433d8f0f19a22dbc4df8a671366315c6dd8c611e8236d456c80970a4e2c8c5954eff944e2cfa6c7cc01132e3c3c7a24d9d94223a8a55fcac103e23c5a6e9cdd3157e36746c78eff19123bfc5d58dd312be38dc48b81f11be532266448d6d18be2eac4af8a871e122ed44f18e3714422eac4af89b318be2a1c7848bb5193a29446b583991afe2dcc37c8dbb17e62cfa64ecbab12be2a1c7848ca9141a287a510cdf3144202ec5f08aaf172a30f471b8df3175610fc5438f09193a32a45d78aa50ce23c2c73f4d7f909e048c6bf4eff9aba38dc6478bcd1dfe38dc6478bcd1ba62a1c7848c171a9d3bfe6548eff190a3c045354d8f9756257c71b8c8f1b1e2e546ff8d8f172a2eac4af8dd31c6e02ec0f88df29bff17e45e64d8f9756257c6e98d5d1c6e363c0f88df31bfe38dc5d58dd3157e363c0f88df31b3a257c5438f09176a27144f18917191235b45528a21002232b47668c611c8a0a1c70a875f1bbd39165d78b731ad60e626ffcca91bfe2eac4af8a871e12)) (q (ReplayFast.packedGroup 6 0x2f6a6d3c6891e21281e4e789a31a422e5412f8c4517322f0a548cc01183e2b0c5498ad318622c9c6fd8a9094df273c6338d5d0ab229bc5038da7139e2e5412f8e25188929be6338a6f1be538965cc8c86952319ec7128a90940f307c5618ad3140e29c453d8ccd15d92dfe5bf8a4b0b9e15b47524b7f9c82292c4e789a31a422b0c5e78d5d0ab2307c5498d8516fe20545ca8a0504be311405d8bc2940b273c4d18d21179e35742ac8d47179a14b42fc8f1096ff269c4e789a31a422dfc5158c01179e2b0c60f8a9315a63b1450289cf134634845618bcf1e7a269c5bf8a2b1586307c5498ad319da385c5b98e8119523a1c60f8ac319ca10d47088c529e7b2e5479e825f188a02ec08e8f109e7b273c4d18d21179e35742ac8c1f1526351c5e685f90a5a3c42502ce2b1d022dcc5028e17188a2e545cc811d1e212bde69089a31c722bdc295811b1bea3cf47384e7d939e32a47158e7d086a3d4a5e1c11d1e212f6e4e789a31a422f3c6ae85591a8e2f342fc852d1e21385e6008c330a66373c33c84d91a5637ec7128e1696ff2dfc5e78a6f17b6227c4b98dab1a5d2f6e4e789a31a4229ec5618c1f15a63334576825f14e22e5462280bb023a3c425bfca07113e25cc6d58d2e940f273c5c789a31a4237cc5618c1f1d8a38ac6658c01179e35742ac8a9315a636dc62980070cf634ac0058aed1c8e097c0c18c41189231145038dcb175e36cc6558b7f1a7e2f6c6be84cf19262abc5e18bb11a223c42649c9a718be03a46494a0795ce30c45c88b251bf537ce4e789a31a422b0c60f8bcf1aba15645498d47179a37cc5618c1f1d8a332c6008a9315a636dc0038a071802002c3368d2b13963c3c7128e6f1c3a37ac618853317763042503caed1c8e0d7c721867b1a5630b407f8a0716c6373c2fe846b1bcd37ce5ca85f90a5a3c42622c9cf1aba15646228df294e329ec6008c1f1586314c56f8a7f140d3336600800b0cda33346958f0f1c4a3872649cdcf18662dca537c9cf134634845618c1f14de2e545e78d5d0ab22a4c6a38bcd0bf214b47884ccd964e3332502cc3317f6281460884d894df2b0c60f8a931d0e33b640a8c01183e2b4c73785fd0cf634ac6768d950f4a29bc4558c7b164e324c5948b27162e06c45388a8b088e33d46f8817116222c5473783451a7a2d7c2518cb2992719ec737817119193a1e4e78d5d0ab23a1c622cdb31a7d39066228e40949b2e7c59e8a4d18f931166228c9302363112649c9cf04be257c6ae8559122e36cc69f8e8e988b273c6ae8559188a351c7804c2f946e2b3a56ecc33140931164e78d5d0ab2257c622852b15b937ae6e78deb185e30c46f885131c3939067208c671586324c6e989cf158639046338d5d0ab20f340ad8db31ade306c2be8bf7068a34ac69e8dc71e7e292a649c9cf1aba156455d8d851a56324a60ec75500be329a720ce41183a39046098db918e23b4450b8a3f146e320260ec9cf1aba156460e8db31a7d30764af811b04be245c7474db9939e35742ac8db91b6634fa6dcc9cf12be35742ac8db91ba6273c71c895f1826311452e8a5b1aba156460e8a0b17b2292c796800b0cda264419d8a991ab63b7c6ee4db987ea2e546dc8a4b183e386a6dccd471e01386e1e6815b1586391c0058e1b1b7226446e6833b0cda332c69a8e1d12ce16246578f0314ca2c3c76e4ddd87ea2e52505ca0b138e2ef45198ddc9dbf273c6e9815b1aba156474f8bd906120dec653875501fa32345328649166a3b7a536cb931799304e6098a6d1495304e4e78d5d0ab2304c6a38f0094db173c2b68ea49827273c6e9815b1c5632a4622895f1aba15645ec83091e5a304c1bd866d1322356c6538a4b139e1d546468d3507ea2e5260ecc1d15ad39067208a6d149e292a70bcb171c39336e0058abb18362b2466d4e41939e374c6ae85591b6635ba536c57d18362b0c5368abb1a56390a527c5cf0ada3a92525ca4b149e39d2536c57d18362b0c0ad8e47001634ac72149d9957627646c24e3b8c9238ea4eccd2b1e313a1e4e78d5d0ab2351c7438e8e9347273c4d14d219a42273e6ab89a798860e6256bcad71b0d2a463368c1f1e5a2bb45484d879b0e2ff44d349d39d3231347674f0d885e3c326d4cced1b513c361dc89cc99ef216c1c784ed19ed3cf63bc86891e2131566388eef1ce52a5e0e78e5093af38e465e89d71ce237cc4e1888b1b1a1de454b4a93933e19b45494dfb948e31ec6fd8a989c17132c4188e0a98d331a479e8c549b6f36dc6898f0d19953a767378d4d1be5313646e89cc98b714744de4ee19b423b8254bca9718b52ed65d78bb518b527964f28ca298c3308c5668c529c7730c459385b708d62e7272dc7431eb12c7e58f831b1a56344c66a82c51a0e33146f68c351cb638ec6268c6093a3340c5c749a3934635742ac49a393ae36cc69f49d793ae268c4e88e9c9cef39dc62183991aae357273bc5591b6534866908af51ced3ca660a8027158209247948e42952f2ebc74e4b6596ca2a5a675cb1f16ca01a467589e89d9314a47648a90990f38e465e895f190e274c08e8f109be738e471a8df51be6273c57b8d7c93a7274c4ec8e9c983318f456a8c190c5a30245364edf8ada307c561815b1c8e26446e6866d1dbe36845438c2f1b9e2e9c720874100ca385c2358da31ae5385e2b68c1f1586) (ReplayFast.packedGroup 6 0x314475f8a2b177e29046c98e211e6e357c7408b73186633f433c8d2b1c26387275fcf110ab236cc69f8ccb19523afc62b8161111603ec0dd8db518c229245958cab164636f47594d5794de355c44f89731919355e6a88bcf1e2215646ab8f110ab2268c6d98d3e934735445e78a6f18fa32a47698f1116fe274464289a314c23afa6abcb951aae36cc69f4d579aae268a6d4c5f91d1314b46904ad59582308c6008c8b0cf634ac33c8ad498c3268433d8c6116553bce5e78f110ab22f346a38ef31d11355e2fc852d1a413cde5df8eaa94c3332c6548a6f1e2215640b080fb037635046da8b231dde36f45308eb3988a2d6c2b18eb313993afe50c8bcf18463c442ac8ebf14322f3c1248c8b0cf6267c79b89bd136a355c5de8d209d7f32ac5ad89cd1a460ee469089b5137931f66118bcf1e222dfc4e88c850ab231f475f8815172a36a46d98d3e9d7f308c5e78f1113a232142ac8db31a7e268c5c78c5b18ae058407d8db51d7e39ea63eca27179e3c445bf855918fa29346d98d3f171e3b7444f8973191931f663e889f12e6323263ecbcf1e222dfc4e88c850ab231f45e78f1116fe27446428bb71c562c9c6188ae51582308c4d08e3b0b6e2e747948ec9167e38a46224bb7972a2edc5ca8ac118463cac33d8c52976f34845db8f110ab219ec4cf8d470a5a2f325dbcc8b171e39dc69f4c7d9b6634fc4d18b8f18fa322c68982c51a5619e478885591b6634fc7158eef1a82323463a853308d617f45b98b3f1c721d0c7148b511bea39ac5db8bcc98fb2e546e9852d1a4129265cf8c231b962cac2358acd1cca31fc5248c7d01fa34346fb4ed3979e3c442ac89c71386359c7694b93979e3c444e88c851a7e268c5c78da9172a3644645867b1a26267c1628f371db636d45c989c3147e058476a4b939a82169402e8d2c98b7270c5068afd139a348c1dc8c5b1a4136a64d182470a5a270c57e8d211a46273276ecac11c56308c6008c8b0cf60d146958c910cf22b5467a875518323b7256ac99f18622c9c56a8dfb185237c25c7cf1113a232142ac89a319562e3c5ad89cc9e573c442ac899f1a8e17e45e64bf792be2fdc5ca80bb159629ec52e8a5b0cf6335454c8011087e118c6aa81f110ea0eec5c18f2b14a2372a5fbcacb1846339440a843f1b522fda57ac7b515e93b7676e8df0954b3a3466a801114b6297433d8a99068a15f45524d519aa22e4c7388afe9aa3292c4af8a5d14b62dfc6a88a271e2215646c289d91e2215646fc8b7f12be3c442ac8db31ada35bc5068e411b4a2f3450f8ee29bf337e47154d859e2215646c2895f16fe340c4af8f110ab236cc6b689d51ade39045ca8dd3179a02ec6fa4d039a0638aa6a8cca91aa22914560857d1e3219ec1a28d2b153234f43d28679079a122c7ae8ebb1af62e542fc8bcd183e3b8a738cccb14f632a4562874f14ba296c738857d1d1a19ec1a28d1319aa2a6469e801115462a9c7ae8d551c122acc43a83bb16223cac6634e719e2215646d98d6e9727292c5bf8b931d1a3354008834514b6297433d8a990afa257c5de8f111e3e2a9471589c71ada28346934cfd9846205467e4aa5958a1d3c7888559154a29ec6aa8c4115462a9c31b8b311ada36246554b939e2215646d98d6e942b02ec6fa8a14983f3c64695867915ba2dcc6208ecc948b3c442ac8db31add35466a8857d12be308c65489c7177a35b44ea8d57172a02ec5c18df51a462f326abcc231582332c6548e431a260b147778b2b14763a526a8cf110ab236cc6b74af5838631e26fcc48b184a36cc6b78f191a561e9433c8ebb1bf2257c57a8c411d9937e65b981231bf13aee61285fd102a3aea5cecb27186230942fe8649173936962fc8b949b0b2aec6c28d2b1582308c2be8e429a07271c5de8f1116fe3c7c6b68a0d1a4d34c65e78d231b4e2e0a6e9c5f917292f165ca89d5178a374c5e685f91a62340c6d28d511aae29141cc4e418afa308c56088151c8619ec4d08c8d158215f46118e431a260ff440a867b13420d141e682bb1e1637641bd846b19563c146e54b7f96fe292a5cec5b717392dfe5bf85cf0ada3a925bfcb7f1c82307c78885591d42097c6228e859d0a361a780c849122e348260fcf110ab2307c5618a931a8e3c024e7cf110ab236cc69f8c878176321a4eac9cf13a92eae4e78baa9dc7273c7718b929347268c7384b8f971e273c6e44af5939e2bd46ae85591b6634fc5438f091d2e34c45e68ef90bf235425ccc9cf173136064e78d809a2f310c68b49a9939e2bd44d44d6d939e35b45c749a7934e2bd45c34eaf9d5e374a671cc431cb2338a5b9c9a716e539e64e78af51cf138ae4e78e2a997f268c65f4f11939e35726b7cd6f1ba536d64d38db4972b273c5ca4d219a42268c7884cab99562e3a6d3c9a31a421de46d34a6f939e374c6ae85591b6635ba5bfca4b16fe390453785cf0ada3a92537c9cf183e319c5618bcf1aba15645498d8514de28ac5178a311be6281c4e789a31a422b0c60f8ad314f63334576825f14e231145ca80bb1785281e50389cf134e38ac5618c1f1d8a2a4c5698e171b6e314c5b980070cf634ac0058aed04be060c6228bbb17662d0c6998469192636ea6f9c9cf18ce2b0c60f8bcf1aba15645498d47179a37cc5ed89a31a422b0c60f8a9319da31143bc86891e212f6e5ca8c1f1526)))) (q (q (q (ReplayFast.packedGroup 6 0x34ac6898cd5192234f43d282d10022270450d8be1188a165461982491dda2d3c4ff8a8115062c4c42e8ce893ff37bc5398d5515a221d44ff8c2918f530ce5658c231e2227446428a350cf6344c1a28c911a7a31c44e08a1b17c231146208ccb19aa00442ca8d2b05a21e942ac8db31a7e30046558bd7197239445b98c491866048c5fd8c1116262d0c55a8def14e62b440408b4d13fd39365be8bcf1e222dfc74689d1190a29bc6a88c711e3e3bcc7698a191e2215646d98d3f1e1a393c7268bd317ae312465589d314323c347278bc717a639347538c5b139a2f2400d8bd093a72b041248e430cf6274c1a24be19996308c78885591b6634fc6388be1189a39446248a7517c23c442ac8db31a7e31347288249111a32ac65c81cf0a122dcc4e68eb518f235ec66b8cf494eb29d46f78a7f1ad22d0c65581cf0a12273475a8c7918fe2aa24e0c3451a7a324433d8f110ab22b2c6208e4f1c9a2f5c6248cab04923bb2680cbe1189a393a51aca350116340450d8e7a9a03022c6388d0116553b3e5068c411c9e3a9c5e389cd1392349a4e9cc911a7a3bb66b48a751bdd2f460818bd096fb3c445bf8e8d13a232145378d5118e215646548a0d16fa3bb478889d1190a3c7c61189d318e2308c6548b7d141a2b047158f110ab236cc6558d3f04923c347678ea71c9e393462289cd178e3124081889901ee27045e48bd1137a295c4c48c7913b62e5433d83451a5620542fe89a11a7a1e945898d9519ea37bc5888b5e93a7274c7794eed9b6634fc6558c1513a63bcc7868ea71c9e39344e6810301ee27045e48e7514ae3bb24e9ce2b14f631c46548b7d141a2b046008f110ab236cc6558d3f0492274c6228dc30cf60d146488d3d188239346248d691bde29cc5af8dc7169a37c46148b4914ed3a366a88e8d1c963072746ca5d14b635446388b7f1e2215646548e2b1d1a3a4c3a78aa51ada2df46558d8b0cf634ac66a8a9905a200442318b609d273a4c5254e8d9e2215646d98d6e9c972dfc5258f111e3e35b47258acb13aa297452d857d0e9e3a3433d8345153234f45fb895f177a271c5068d2697ef332c7ae8bf714562a8c5538cf51c122c445594e4b9ada257c61189c7177a297452d8c711e221564560857d170a19ec1a28d2b1532324469e87a5079a392c5148d310916329c6558bd716fa3a545954d319846257c4ea8b850cf6392c5148a5b14ba2a641a2857d158231c450a8d31172a31ac5954d01947e319c40a8d010d9a2e52725ca5b14ba308c4af8b850cf62a641e68d2b0f4a0d1469e8c910afa2b044e38bbd18e23c442ac8e4b0916329c6558bd716fa3d746038e951a81392e52d8a5d1846257c4ea8b850cf62a641e683451a7a15f45608c71142a2e546988c6b1eba2aa274aca1b1d2a392c4fb8c490465329e1828ca710ba3bc2554cc071a8131ae1e68d3d12be271c5de8c6b1d2a27dc1e08233169a2aa47024d319e2215646d98d3f13aa34c45bb4c078d7e1cf46f84b858afa2b047214c1d9e2215646d98d6e96c32b445b04e939d26227c4b98c8c9d2731c46548b7f1e2235b45be8ac11c56297452d85591d2619ec54c83cd15823a4c69587a5068a34f4648867b184615f44af8cab060a0dec6e38c1d170a329c67a8c0710ba28ac69a8de117892dde5bb8bcc9aa335445378c7d187e292c5d28ee0987f2e9463e8b7f1aa2292c78889d1190a30fc73b8d3e987f29bc61f889f12e6323261fce2b14de2b2c61f8f110ab229bc5168c231c5632a45658ce509e610d46298adf068a31045408a83192236246698caa945b2e546548a2d1aae311472b867b1a56267c33c8f3915ba16545b98a3d167d28b65378ca91e2215646c48cab145a3b7261fcd41172e0b146898e9299f32b2c68486d519f132e65eb8ecd152f2a5c4e64a3598462b2c6294c4d90063132770cee1113e25cc6464ee196fe3b8451a8d3f1e2215646d94a35959630ec7888b7f13a2321478f8a351aae311472b867b133e3ce42ca8c50946b28d478885591b1232ac6358c230492322c33d83451a56267c33c8cb9141a30fc74c8e291dd22734624810313923b346368c5d16e6302459f868f1b9d32e66228add16e63b344e6881d197216545138b3e946b28d46a04ee19dc239dc69f4ee199962b2c7708d13058a2efc7708d2b0cf20d147038d3d0cf6267c6658a7b18462b2c6008f1113a232146358a1b1cb62c7458c8aef167a2bd47878c0f1b9e2e9c3a08b2d04921af46248d4b1c963ce45f08c5105aa311272dcee11a5619e41a28c911a2619ec6658f1113a2321451b8e5b18a22b846f88c41146e396c6288a1b18d6308c78885591a962dc4788855915aa335c6558b73039e2c2a5b8cc8d16e22dcc60c8ecd1d7e32aa5dfcb971a813afe0e789cc9cb7286c72d4b0b9d9a2732770cc231596314a6a5ce4d1dd239cc622859518a128d6788855916fe27446428d891956322c68982c5146a2c6458b8d06946b3c442ac8b7f13a232146c48cab1916364451a8c8b1a5619e41a28c911a2619ec6a58cf315ba33d47708c191be128d66228e99139a28d451389c91d9a2ebc58f8c8d167e2c2c5b94c51944e2cfa6abce99189931f663e8a4a972734fc5e78b93182a2e3a63ecd511de62f3c5378c7d19523b4c6ab8da9172a20547888a4d1aa232a45378c2316fe27446428a191e3e) (ReplayFast.packedGroup 6 0x30d46388ac918022b4c4af8a5d14b6364465b857d170a19ec1a28c2d15323c3c2958dfd142a2a8c5ca8f231b6a3adc5954c3599b634ac5c24e8993a229bc6428e89186a273c6978a0f1b6e31c460d8ac91d8e3adc6d58db502e22c341d088310cf6344c56d83fd1ae236646c8813918553b1e595814f010a3a926dbcb951b6e2cac0a780851d49283e61a8ef3141e2cac0a780851d493a2678889d1190a3a247638f1113a232145588b291a5e3b1c6388e2b1e2227446428ad318362b246008a1115ee29ec6d5888d196a3b9c33d8095061e0dcc6da8af91b961a5450485df159d2bde5088b291d8e31c45e78f1113a232145698c1b159230045bf8c6f1de62bdc78885591b6634fc60d89bf19a22bbc65a867b1d52372c31d8d231b1a273257bcd2115ee14ac6688aef196a19ec6958d131d521e946e5863b18f6282451b8ace95632cac0a780851d493a265ca8bcf1d123bcc5588e891de602ec12f8c449563348408e825f1889273e78885591b6634fc61a8c1b1592273c33d8ab11ac62e54643825f18892ac65e78ef315623c442ac8db31a7e30d47698ef3004e2b9c5698c1b159230047298c1b188226f2729ced71ca6389c4eb888b1b1a14ac73789cd0cf624646fe8b2517d92ac66968b949ac7009c62949cf95ce31c47548dfd1656284459f8a371eb1283e5078c71147e058451b8ace986b2f3c61a8b951a5a3bcc12f89cf188934b629685f91a4136de5bf8a110d9a240468f4c3598362b2461a8db7165613fc2068c531a56344c00582c51c8e1cec6964db7986a3bcc6db8027179e3c442ac8db31a7e36446b18ab10ef21a246904db7965613fc5698ac9180236446b18af1185a3c3c67a4c359e2215646d98d3f186a34bc5088a3f18362b245bf8c6f1b2236dc6d58cb51a56002c7238c41086a26f40c18dcb1d4620442bd8db5159e0e8463449bd94222f3c7798ed302c226f4533851d139a348c6904c35804e2b9c5648c1b15262b4c6008d6318a637c6695800b1c4637c4592cb25186a37ea558cf2d156236840138ae715a6306c5648c451d3a38c4695800b1c4622ac6f88d73164a30d45294b4799ea265a63dcc7b1bf637bc5a38b13109e332257bcef30d123112668cdab1a5d2ca678889d1190a2ca47638bcf1e2227446428cd11c56009c5938ae718e215646d98d3f15a6306c5648c0116fe2bdc5728daa95ef2bdc7438e6f0cf60d146958d131d52368c63d8dfb16ca32443d28e27172237bc6048b7316962d3c5408b13188e253468b8caa96532e545e78e891de6097c62280bb023a3482744cbcf0bf23a22729cae51b55334671585b7004e2c9c5738c1b159211f453d8c530cf633446d08ea91b462d9472986829d8f2f3c78889d1190a3b1c5ca8b291a4239f45e78ec7172a2ca4690852d1de52bc660d8ac9049e325c6c18af11ac5360e4468cdc96533c444e88c851d8e2e545948ec7172a17e47794e7d84be04746224b2984be02ec6224d6398362b2433d866d1ac53b1e78889d1190a2b2460d85591c563b1c60d8ac9004e314c5738e2b0cf634ac6898da30016388c5c84ec79e5a32ac7638d2f1e2227446428ac918362a4c7158ad318022dfc6d58aef02e2223465a8c970cf634ac66a8df10f4a002c5948e4718f637ec73e8d8316c630dc7438a8111562dcc6f08dcb129a204468b4ec796562c8c77784ff058a3c9c7634d179a2e346c5ee4f2d9e5a0924734800a9d8716dc013847d1d853b2e7658b729e17053c0428ca2970b306c5c24e8d9d1a3c442ac8db31ada275469f8d6f1e162e5465b895f17fa3c2c5ae8b9497fb2ff42fc8bcc96bb257c60d80bb1a4632dc5e68ead0a5637d2785c57d18362b0c7158a5d14b6379433d83451a56344c5b78cd11b422a6469e800b02b60f345ba8dc715463c2c7918b5d15b22c9c2db802716ca368c7298b9103da2d3455b4e8d9e2215646d98d6d1ade336c2be8d2b14c52dfe5bf8e8d18e23544788855918823aba5bfcb7f1ad93a365258bcf1d1a26d46128e851476332c7888d5116fe27446428f1f1c5a319c70f8c4108fa2b745b98b9d0bfa3c442ac8db31a7e284c5ef89f51c923b344e68de913de073c65589bb138e349a4ddcd21137628dc51c8c8d1a1e18f463a87551b6a382c0cd4e1f86a62e52716cbcf184a3c446a88b7f13a2321478f8a1313ea2f7c5a08d21138e349a51dcbcf1aa23bcc16581f51a413a167468f110ab236cc69f8e391aa23a1462249b5984a2f3c78885591b6634fc6a88b7f1d1a27446428a1313ea3c7c4da8c251e2235445bf89d1190a3c7c50989f5138e349a4dacd2102fa26d451d8a371a4e38b44e4881d13992b762fe8add050e387a612ca27179e35446128a4b1aa234741fa8b94984b34842328b95149634767468bcf1aa23c445bf89d1190a15645be8ef3158a38ac5098bdf13ea3c7c23e8d1d142627d44d78d269a3b34844248b41188a319c68e8c250bfa2e746a38d2f1d3e36ac6938f3513f632a46908849188a26d40be8f110ab236cc69f8a1317be28dc716881d139a2e8c7a88b3e9e6b2cac79a8e331cca27925bec1f505963482746cd5112be3a347888a1313ea2dfc78f89af1a4d3a365bf8d6c9aa33c445bf8f1f1aa23a345378b7d1c9a292c78885591b6634fc5658c0113a232146388c23146a31c47674a35999629ec51a867b068a)) (q (ReplayFast.packedGroup 6 0x15646d98d6e9cdf2dfc7278cff1d162afc7368acb1cde2dfc7278cff1d162f3c5cf8e6d1996360c76c8c53172a02ec08e8d209b072dfc7278cff1d163c442ac8db31a7e2e7c55f8e6d199632a45f18d831e2215646d98d3f09fe29ec6458dcb189a32aa6c1cc87172939be6228c211cde360c18d8c8c9d172e7c55f8e6d1d16270450d8e7a93833c442ac8db31a7e34044e08c2118893a2e7278b9f157e39b46548e8b143639ea745cf110ab236cc69f8b7f17c63a2c4f38d01139a31147588dc3167609242848caa964f2c9c56580271ac616dc71e4a7b964e29ec5658c0108fa009c6b185b71a12302c6068d291c7e367c0d88cce9c9f2e7c55f8e6d1596332c5bf8e4f18e203ac21b801f02da35046288c79198a314c6798b949c9f2e7c55f8e6d199632a46258f110ab236cc69f8e4f1a822ee46288cdd0cf60d146958cd5133e1e9407f80111e723b946da851119be30845688a73134a2c4c62f8d6519b20a4c48c89cc99bb2e7c6548b7f177231447368abf1c9e35045f18f110ab236cc69f8acb19ba32ac6268c45184239bc6c18cf899e73c442ac8db31a7e33cc5e780bb023a3482626cc4d175e2a5a5dccb9f199639b47278d4115962ee468982c51bae3a7c6898cc510f62e425dcce9f173e39b455f8e4f1a823c442ac8db31a7e2b2c6658ca919ba32ac5dc8acb0636395c6228c4d19722dcc6758ba911ce21ec6514bb9991a22341278d089c9f2dfc5f18a1b1882393a55fcb9f199639b478885591b6634fc55f895f19522ee45ca80bb1d1e27545c18a51153133fe00f816d1675326e64d8cff168e2b4254cc46318a139b65cf8ccb19522dfc5e78e6d173e332c5bf8a9918e203ac21b801f02da31e459d8d4118a22b346628bab14292a665d28a989cdb3bcc5608e6d18e203ac21b801f02da31e459d8d4118a2331466e8f110ab236cc6558d3f16b627347868da91d9a2e545b984ff1dde33ac1438529108a33dc67a4ed39db2331254cc95f177a2e7c54c8ca91da62fa450d8d2695333504566895f14ba296c6658ca91e2215646d98bab1a7e15f450a867b068a344c54c8d3d058a0f347ae8a6d18a233146eb887b14c929b65bf8a51193229b250acacd12be3c6450a8b9509fe3532679ccf3188933ae18d8cea99e730ec6794b9f973e38bc5658c3b16fe31cc5f18d2d01d610dc00f8b3b1a8231445068c011e2215646d98d3f19e631146268e491b1231246558c150492337433d834519aa267c6488d3d18da35a46048c051bde37ec5af8b211bd9337660a82491916337467cc31b1919314e5918a7b1596300427f8eef18a633e41628c0b1c1d34b65068b7f17c631047274b9f92be2ef45068be91c5e2e7c4e38d26973f2dfc6398e2b173e03ac00f8b3b1a82326c67f8c8c973f28345bf8be31882393a717cbcf1c5e2e545cf8d2d1de52e7e5068be912be2ef45cf8ed31a4d2e7e4af8e2f16fe31cc7158ac1173e28345bf8be301d631047274b9f973e31c421b801f167631e46a08c51198a3c644ea8b951ba62f3405d8df4998b1e34591867b1a260b1466289e919e22c1c67a4b9f941a2dfc5f18c411c9d38be5bf8c7318962f3c78885591c5e28345f4895f177a2e7c4e38d269c5f3bcc7368c7101d6007c59d8d4109fe38bc6d98b929c5f13fc6258e2b15823bbc1628d131c5e322c6228b8f0ac631dc69f4e6d96fe3c442ac8e6d1b6634fa5cfcb7f18e638ac2be8b9f01d610dc00f8b3b1a82314459184ff18e2398a5cfca0d16fe2f8c6208e4e9d13289c7444af195e2350276bced718a12cee59d8b9e9cff39fc5788b2a9d133a244e88e89190a35b466d8d2b1709321678885591b6635ba4e8ca6f1e2227446428ccb195232dc6ed8ea51586306c78885591b6634fc74e8d631a5e300465a847d14f631c45698ac316fe19ec66a8f0f00223aa46aa8dcb1882097c04a857b176a31146da89cd01060a4c6b24cb5996a36aa752cb2b029e02147524ddb972a376c7798b39179e02ec08e8d209673097c6224cb7979e3c444e88c85199632a465b8b951672097c62280bb023a348259ccca919963c444e88c85196e2e545bf8ef3167232a46658f1113a2321465b8b9515ce32a4779824716fe28744808d1e95cf2b9c18d8e7a95cf300460d8ae71586314a59ccd2f1672091c50e89011a3d2ce65958b39049e36aa59ccb2b16462b0c59c867b1a260b145ff8d07163233d259ccd2f1656306c5618d831b55376e6388b7f1bb62cac0a780851d493b0e73d814f010a3a926edc9011bb5358e23e8a7b15ca009c2db8d631d862ce41a28cd50f7238040088ebd1ca93a765618ef31d3a3bcc6388a3f02c2287451b8ace9d3b2cac59184ff0262053c74e8d1319aa0b146f689ac9d3b2f3c6d38e9c95cf2b9c5618a9315a637c265bcc1b180232dc23e8abb1a5e388c65a8daa996f2b0c5e78f110ab236cc69f8ef3196e2aec5e78ef3143a369c6228b7f1156372c4088a371eb132de59584ff1dde0b146898cb71d39388e53d8ad3158619ec6958d1319aa3c3c00580111c8e388c6aa8b9111263cc265bc7790d12348255dcac318362a4c5698c0115ce009c6298df19be219ea66dccdb15762b244af8a5d14b627545c2867b068a32dc2be852b02b60f3469e8f47142a371c5a68b9515463c2c7024e899e223a246b68e8d1e2215646d989d51ade) (ReplayFast.packedGroup 6 0x2fa46b6895f189632a44e38f110ab23a845de8db31ade37d46b6857d12be32a44e38ccb177a02ec5ca8eab16462e946a04df59bea2f3450c8d2696472df45608a7d164633ec27f81311a122c6433d83451a26331c1628da31bc62d12625c95f1e2215647508c4b152a27846b68f110ab23a8465e8e991b4e2f347338db31a7d2a566fa8bcd0bf236cc4f08d6d172a36444af89c7141a34fc6b78e6b0afa2a5440e8afd085e0434627867b068a315c6da8b6f19763c8c1218105163630f469d8c6316d9312e4f08c4b150e35b46208d8912be3c442ac8ea11baa37d45e685f9172a39e44d989b11c5636cc6558d3f1ade3d3c5848e6b0cf634ac6898d771aa6329407f83fd058a2f2c5f18d7918aa3a6c52a8ba116e537564af8f110ab237546d98d3e9bab35b44f087791ba92fa65f48d6c9897312c6b6cd6d16fa2a1c54e80b70bee269a54eca9d14de34dc5be8c1b148e19ec5608b0d15122a2c5be8cf5148e19ec5fa800b1c3237047068ac915122a2c5be8ac11836291c33d8e191c1a2fd45318bc11c852b266658ac9163a331c4ed8b1d198e36ac5608c1b1e42390c0138a4b07b2335c5ba8e4716e6389c6208c711d8611a44068abc93b72e544ed8b7d18362fd40058d1512e6328c2b68a9093b7292c4ed8ec318e21b344808a371985276e5be8ac11836291c33d8bf50016391c1ec89da9a6f2df44d48d3699eb2a245458b7d1c5632a45608a470cf638646e08e0d1836298c5868ac8953b35b454e8cf5153a257c5f58b991e2215646d94b999a7e2e645be8d911bca19ec5b78b1b068a257c4e3857d016e341478885591d423b4457781711a8a380c6da8d9d15e23b6c76b85111b1a2f3473f85110526290c04180e31e5a35946a0889b167539fe2fb8df49daf3b5c73f4edb93c2399c5e68c411db53b465be8de51a5619ec4af89c7016e341460d8f110ab23a846d58a4b1da22b0c73d8b7d1a0a284451f8c2f15162a246958b8c985f389c2bd8eb9185d39ee73d8ef71cc236d452e85111e5a36346a44a5d95162a245c68e2695872df44f0895f1da202dc7338bcd0ef239aa5cccb95173217e45be80b718362b0c78885591d422f346fa8a5d17112fae5be8a9d17d62e542fb80b712be3c442ac8ea1017637d42fc8bcc99eb32a46658b7d12be33d45ca80b71e22156475085f7017637d42fc8bcc99eb2df461385f714fa02dc6828c011586257c78885591bca19ec6898f0f07fa0b146a28cf515ca05c415d8efb1bb2317c5958ecb1b6634fa765cf110ab23a847658a1d1762292c4d98e830af63ae40718a8d13da359250ecdf5179a28740b089b31d063ae47a1873513e23592765c9e11cce39ac3bc8bcc99eb36ac5258cf51c4e009c66b8eca94bb34ac52e8a5b0a5617dc64f4e03950e380c65d824309963c8c7058aeb0c8a2d4a796cf110ab22ec404180e3151a3cb47998dae9e5b133c7968caa9da317dc5be4af196b23b445784beb96fa38ac6828ac31e2215645f58cfb19ce2d646d98e7b16fa34fc6f28171192e31c46208aef1a8a0aec68983fd1bb2317c57283450bee15f405b8d0512be3c442ac8ea1153e2b944af8cc113663a0a54fcbcd153e37d45d88be7155e26cc61e89ed1d063c8c6b285df1b69339e5f58e2b1e2215646738db31a7d339e5be89e119ce2df45778d4518a22b0c67d8d4102e20aec6f28d1307fa37646958331068a32ec2fb857d1a0a315c2ef8ec099cf2b0c67d8d411a0a2bbc6a28c511d7205c415d8de51a260ff46ec8c5f068a32ec2fb80b71e2215647508cc1179a399c6fa80e31aca318c1498db50952090c2658ce69d833b046da82870486132c7058f2319ce19144db4c9796fa309c695800b14fa306c6008ac3192e391c54d84af1e5d33064f0895f137e3304735863b1b19330678885591d4232f46d34a9d9e2215646d98d6e97832a245be8c27183630041248bc115362a746608cb1162e2c046634a6396fa291c33d858114c52b265be8c2714fa2b246018cb1162e331a54fc9e116fa34fc73380b717992fae6138b7d1bca19ec6008ac91c5629f47878cf50b6e2a7c5f54a87950e2df24f0c9e116f92a265448b7c984f309c5be4a8b95162df65be8e8915ae284c5f48b7f17ca27d45e78f110ab226bc6908b41057a36cc69f8e391dfa32a47798437167e349c2ca89c91b0d3bce77e8ca91e2215645bf8e8915ae284c5f28db31a7e3bcc5f489f513ce27344e48d269dfb2f3c7798e89135e34844248c4515ae3c442ac8b7f14262f945a082bd1b6634fc5be8efd139a2d9c2ca8b3e9de7257c4d7ce8915ae284c5f489f5135e349a5bece89179e2df456b895f1d12284c5f489f5135e349a5becb7d1de52b5e56b8d6d179e3c442ac8e891b6634fc780811b04be3a3a56bcad713aa35b256bcef31d122f3c0fa82cb1a412756744895f1e2215646d98d3f13aa0b2c56b852b1d593a265138e889633300458e8b19135a0b146898ae31c1d33ee27f888d19f63bea744cb7f1d122f8c6378d83173e32a46658e6d15962afc7278cff1d1639bc33d83451a56344c66a87a505a200447728a4d1da53b967728cdf1b6a30845688c4114e639444d28b1318be296461082c5133e2c8c3078acb18023bbc5938af31a7231ea52ccb9503a22cfc5218d6514b22cea66fce6f1a5603fc55f867b133e312c66f4d839e22))) (q (q (ReplayFast.packedGroup 4 0x309c6b68be912be271c5de874f14f228346c88f5b1936350450d8d26941b332c5f48d6d12be271c5de8a0d1a4d26fe4df8a6f151627845608b8b1756360465e8da71c692b065458a8913c235b45be8f110ab22b04523867b17162eac6d98cbd1a7e397c4e68b5b1956092464a4dc59e2237144e64d819512360465f85591d4232f24dfc9bf1996257c78885591b6635bc2be8b231e2215646d98ba518952c8e5ca8b23174a35b45f48ca9138e2ef46a08a1b1a4d312e5be8c2717d227846b68c4b1ade3c6469587a5180226fc6658a7d158219ec7878913184234fc4af8ca9138e2ef462883d319c62ffc50189f91432286c5cd8bcd1a82399c14b8d1318e2301c5558d6519b227cc2fd8e5117c639d25ffcbe9137e32a44af89c7177a349a689cd13058a2ffc58f8cc6937f2fa46b689bf12be28345de89c71a4d26fe4f08be91ada38ac5068c4b12be3c442ac8bbd1b6634fc6b789bf16fa3c6468982c518022b0433d83450afa244c5a88b7d1ada207478c8d2b0f4a15f44898c21141a2fe47888559164639246fa4b51974a309c5be8d6d103a2834788855918a237d47828b51052e277c6558c711e2a12bc187861d18b22cc24dfce67179a26fc6934e499c922f8c5eb8b59135632aa724cd6d188239226facd6d18a235043a18b509897) (ReplayFast.packedGroup 3 0x2df2543c95f150e27d45f48a131952271c6934a87950e2df46b689bf12be3c442ac8db31a7e31041658a231afa245c7894a13937e284c6b64bdf937e2f7c6b649f593ea26fe4df8a6f137e3c442ac8d6f16fa0b1c4df4d6f9ade2e945be8c271ada27845de8e2b07e232a478885591b6634fc600874f158a29e46288f051956362c33d8f0f193637d47148e6a9adf36cc6b74a6f94de2e945458a8916fa2fa46b68c27148e265c5068c451b8a364474c8ccb0a5219ec70c8a791e2215646d98d3f18a2321c5ca847d18aa34044fc89fd1402286c5cd8ac71a8136461f88b7c9b8b27846e24a0d858e2df25decba516fa)) (q (ReplayFast.packedGroup 2 0x35b25becb7d18a132a66208ca91b02270c5f44c41950e31044df49c7938e2a1c62089be938f32a44e38be8950f2a1c6e24d819b022e2a5cbca47172d2f7e6b68bdf1426279a5f4cbe913ea284c69349bf937e288c6b64b41937e284c5ef8b4096fb0fc45be4a47948e14a25c5ca8715162e2a523ca87148e) (ReplayFast.packedGroup 0 0x31046548ac51996271c5438bdf18e22eac65e8d211682319c5cb8b7d1ce6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40080020000010000000840000000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40080020000010000000840000000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b4 : plus l z d 4 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j1.mpr trivial)
  have b17 : plus l z d 17 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 17 = true ↔ _s 16 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j2.mp) (eq.mp a))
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
    exact eq.mpr (j7.mpr trivial)
  have b68 : plus l z d 68 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 68 = true ↔ _s 3 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  exact peel_all [9,34,58,66,102,107,136,161,175,186] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b51,b53,b68,b80,b87,b93]) rfl
