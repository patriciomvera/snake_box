import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 1119166712108022117865006071876)) (leaf 101715094462601)) (.fork (.fork (leaf 138003407790235) (leaf 4227369)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 4506095) (leaf 54712833)) (leaf 119307280490633)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 110512261243017)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 58384719)) (leaf 54303183)) (.fork (.fork (leaf 4571573) (leaf 68727732084829)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4358523)) (leaf 138004616012003)) (.fork (leaf 4227417) (leaf 133))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 476665144109)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 53331750395921)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 4325665) (leaf 55974555)) (leaf 4440557)) (.fork (.fork (leaf 99509359501333) (leaf 106115288703129)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 70926621139033)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 4276505) (leaf 119311441272983)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 43756789853) (leaf 846815668756377456688769843222)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4424129) (leaf 4243813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 57252663)) (leaf 123710025162959)) (.fork (.fork (leaf 96210421899303) (leaf 67627817787491)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 648721082183211673325238550535)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 44535523123217) (leaf 87421711769627)) (leaf 57731139051561)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4538781)) (leaf 645)) (.fork (.fork (leaf 4473321) (leaf 16516641038191779955)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 56367819) (leaf 1163730740281207899548793618518)) (leaf 85214231765019)) (.fork (leaf 85214097530891) (leaf 35738221977645))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 51132995575837)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4407755)) (leaf 55433817))) (.fork (.fork (.fork (leaf 54696447) (leaf 88521223397525)) (leaf 866625127531766708720460546126)) (.fork (.fork (leaf 70927023825015) (leaf 4489665)) (leaf 4325687)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 42951385169)) (leaf 98416693764227)) (.fork (.fork (leaf 99515801968661) (leaf 464584073995)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 58384741) (leaf 4489713)) (leaf 599)) (.fork (leaf 4325725) (leaf 4276531))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) false) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 41743278143)) (leaf 4424149)) (.fork (.fork (leaf 57729796874309) (leaf 454113813233)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 100615985504407)) (leaf 58006419)) (.fork (.fork (leaf 35737416622125) (leaf 4276569)) (leaf 124805778268291)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 452637237995)) (leaf 4227353)) (.fork (.fork (leaf 469013799703) (leaf 53025075)) (leaf 54335955))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 52642485)) (leaf 931005867666333555936184696888)) (.fork (leaf 105015642808479) (leaf 4407751))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 43354087511)) (leaf 4210967)) (.fork (.fork (leaf 107211712913411) (leaf 649)) (leaf 58384669))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 861672761804897222335639683100)) (leaf 114912724066449)) (.fork (.fork (leaf 4325697) (leaf 4243805)) (leaf 4342097)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 693292364427837482149534138376)) (leaf 48934106603603)) (.fork (.fork (leaf 575) (leaf 123705863938201)) (leaf 55024167))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 55630449)) (leaf 250)) (.fork (leaf 58384761) (leaf 4456873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 1010224359954776731096469012504)) (leaf 80823433846787)) (.fork (.fork (leaf 55614063) (leaf 16084304263614980227)) (leaf 1267728283084220674327277207680))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 931005867666333557035696324664)) (leaf 4530727)) (.fork (.fork (leaf 641) (leaf 931005867666333557036501762104)) (leaf 106113677893785)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 62129722662957)) (leaf 123705863938193)) (.fork (.fork (leaf 113811198697607) (leaf 53331750412305)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 35738356146207)) (leaf 111610833232003)) (.fork (leaf 861672762837928402911926845516) (leaf 134702322065461))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 59930430972003)) (leaf 35737416605737)) (.fork (.fork (leaf 4292909) (leaf 137996964618331)) (leaf 4391281))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 451026428647)) (leaf 122608365592731)) (.fork (.fork (leaf 437334549187) (leaf 58384767)) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 4342045)) (leaf 4522397)) (.fork (.fork (leaf 58384725) (leaf 58384705)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 4391269) (leaf 4243741)) (leaf 53332287332425)) (.fork (leaf 48934106505241) (leaf 4342033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4440469)) (leaf 35738356211759)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4358445)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 72019286777859)) (leaf 443509318355)) (.fork (.fork (leaf 4571549) (leaf 4292941)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 95115071168557)) (leaf 99517413531813)) (.fork (.fork (leaf 53205321) (leaf 117110136348821)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 802244385921482852506127581188)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 18143888236565) (leaf 62128917192721))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 54628696190)) (leaf 58384647)) (.fork (.fork (leaf 67626206978075) (leaf 4342041)) (leaf 54680061))) (.fork (.fork (.fork (leaf 470893077275) (leaf 441898509007)) (leaf 46843117578)) (.fork (.fork (leaf 120406926319643) (leaf 53975463)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 846815668756404478836625522758)) (leaf 129208120270947)) (.fork (.fork (leaf 55528894341157) (leaf 53762445)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 127007486189767)) (leaf 55056939)) (.fork (leaf 55073325) (leaf 95110776053773))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 950815326183454880137596502112)) (leaf 57449295)) (.fork (.fork (leaf 53017886822) (leaf 62126769446957)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4522393)) (leaf 439079592649)) (.fork (.fork (leaf 127007083520135) (leaf 1188490447982663666200514658400)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 70926621122665) (leaf 48933972287513)) (leaf 29140078370853)) (.fork (.fork (leaf 106115691372719) (leaf 106115557138605)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 4587983) (leaf 136904835670185)) (leaf 55958169)) (.fork (leaf 112711552868493) (leaf 1030033819615609698666218192928))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 17044242358287)) (leaf 35736342732817)) (.fork (.fork (leaf 123709085573265) (leaf 46734412161093)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 881482221023039860632889884708)) (leaf 436126442177)) (.fork (.fork (leaf 118208171548823) (leaf 140204577906811)) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 123708011454623)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 54843921)) (leaf 5021748))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 1267728283084220674327277469824)) (leaf 18144022437905)) (.fork (leaf 4342047) (leaf 1129071441200555326253214793800))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 53188935)) (leaf 455456154355)) (.fork (.fork (leaf 44964896879) (leaf 1178586625400023222798062420060)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 92919001391241)) (leaf 69827243532351)) (.fork (.fork (leaf 56187573) (leaf 89619258433539)) (leaf 66528440164439)))) (.fork (.fork (.fork (.fork (leaf 16512136888808595571) (leaf 4407687)) (leaf 4407703)) (.fork (.fork (leaf 4227457) (leaf 62125695688749)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4309357) (leaf 57072417)) (leaf 105015105904687)) (.fork (leaf 100617059360903) (leaf 55990941))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 66528440148023)) (leaf 55401045)) (.fork (.fork (leaf 130307497500845) (leaf 577)) (leaf 4268551))) (.fork (.fork (.fork (leaf 16512198461460668643) (leaf 78624276406403)) (leaf 121510330736837)) (.fork (.fork (leaf 137997098901619) (leaf 109410601984131)) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 1005271996146404661023355322390)) (leaf 98)) (.fork (.fork (leaf 70926084202605) (leaf 4465183)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 970595771292620742025836265480)) (leaf 4596271)) (.fork (leaf 4555201) (leaf 64328208916533))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52232641372183) (leaf 54319569)) (leaf 86322065793051)) (.fork (.fork (leaf 31339772813353) (leaf 673482905652448238364382052364)) (leaf 4227357))) (.fork (.fork (.fork (leaf 42817151055) (leaf 70927023743041)) (leaf 136904298930377)) (.fork (.fork (leaf 88521223381137) (leaf 53332287348761)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 34638307647519)) (leaf 4497955)) (.fork (.fork (leaf 58203051) (leaf 135804250415303)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 1143928535577249675704961974350)) (leaf 4596271)) (.fork (leaf 4210975) (leaf 70926084186217))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 54893079)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 47834058006599) (leaf 58384737)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 42145980485) (leaf 58384753)) (leaf 4358529)) (.fork (leaf 1228113899115946189564484649072) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 29139004497941)) (leaf 66526426865737)) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 70927023824991)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 87421577420827)) (leaf 85218258313243)) (.fork (leaf 85214231748619) (leaf 58384657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 11] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4342085)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 141303956299993)) (leaf 671))) (.fork (.fork (.fork (leaf 467537224469) (leaf 132506252353741)) (leaf 45501833335)) (.fork (.fork (leaf 53330676293663) (leaf 713101823203226734181224775704)) (leaf 1010224360840251973481186525208)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4243797)) (leaf 53331750395977)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 125908377215173)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 124807791796355)) (leaf 673482905652376172523805573128)) (.fork (leaf 123709622509721) (leaf 114912858316945))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342111) (leaf 4260121)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 88521357598865) (leaf 96211495673871)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 4506097) (leaf 43891023967)) (leaf 45631544647683)) (.fork (.fork (leaf 4432411) (leaf 657)) (leaf 4276579)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 475188568873)) (leaf 46732801122309)) (.fork (.fork (leaf 4522423) (leaf 66524279119897)) (leaf 4489627))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4522453)) (leaf 129207851311203)) (.fork (leaf 46734143692805) (leaf 4424081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 26941055115281)) (leaf 68727329169461)) (.fork (.fork (leaf 69827243728991) (leaf 469148033815)) (leaf 52232238784583))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 4374811)) (leaf 639)) (.fork (.fork (leaf 4235779) (leaf 4260113)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4342021)) (leaf 4505993)) (.fork (.fork (leaf 461496689413) (leaf 1208304440598833875863278780520)) (leaf 55827081))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 16408554645524209763)) (leaf 48933703852103)) (.fork (leaf 458543538941) (leaf 442032743119))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 99513654517813)) (leaf 4571527)) (.fork (.fork (leaf 54663675) (leaf 56875785)) (leaf 866625127531766708720460480542))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 47830836387863)) (leaf 4210999)) (.fork (.fork (leaf 52212482138) (leaf 4456849)) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 119310501748873)) (leaf 53332690001951)) (.fork (.fork (leaf 48051224604) (leaf 4309347)) (leaf 4424117))) (.fork (.fork (.fork (leaf 4571561) (leaf 97318390276241)) (leaf 123709890928845)) (.fork (leaf 4276533) (leaf 89619526868995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 1178595087880760525202285363292)) (leaf 52883652708)) (.fork (.fork (leaf 136901614280873) (leaf 625)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 460020114175) (leaf 42280214599)) (leaf 846815667870933741150711365654)) (.fork (.fork (leaf 68727060930605) (leaf 99517815234611)) (leaf 4243715)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 69825498701903)) (leaf 62129453998121)) (.fork (.fork (leaf 62125695672361) (leaf 88521357615247)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 911196409186092210183895384112)) (leaf 58383297)) (.fork (leaf 931005867408065628105368862776) (leaf 57730333745223))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 440556167885)) (leaf 4309317)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 30239724216359)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 4292893) (leaf 762606125262424593148619816980)) (leaf 58384685)) (.fork (.fork (leaf 4358441) (leaf 4227381)) (leaf 103915459813421)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 66527500738633)) (leaf 128104447402121)) (.fork (.fork (leaf 4530727) (leaf 53332555702301)) (leaf 172))) (.fork (.fork (.fork (leaf 48453926946) (leaf 70925010329693)) (leaf 139105067163771)) (.fork (leaf 4555177) (leaf 70925010083873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 5014111)) (leaf 69826572574767)) (.fork (.fork (leaf 53332690051161) (leaf 4424089)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 478275953455)) (leaf 106114751766673)) (.fork (.fork (leaf 128106594902153) (leaf 7129)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 460154348287)) (leaf 68725718556749)) (.fork (.fork (leaf 44535388905489) (leaf 4268551)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 4374809) (leaf 443375084243)) (leaf 134705544077493)) (.fork (leaf 101716972740661) (leaf 91818415939715))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 133606166782051)) (leaf 68726792233005)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 1247920940039705221737177874552)) (leaf 57269049))) (.fork (.fork (.fork (leaf 55450203) (leaf 4473337)) (leaf 4456879)) (.fork (leaf 68727597867061) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 4309323)) (leaf 4309253)) (.fork (.fork (leaf 95115071037453) (leaf 65427317907527)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 4211019)) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163737994057491022556762914902) (leaf 4456929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 24740957921293)) (leaf 141302345244833)) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 114912724066501)) (leaf 4440493))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 1158785629216065251710269030484)) (leaf 70926621139049)) (.fork (.fork (leaf 4374789) (leaf 4489631)) (leaf 4210983)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 50467438656)) (leaf 4301323)) (.fork (.fork (leaf 4358513) (leaf 5021876)) (leaf 5218911))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 40266702889)) (leaf 445254361817)) (.fork (leaf 4538777) (leaf 131403384971311))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 55810695)) (leaf 52232775721031)) (.fork (.fork (leaf 4325683) (leaf 44535522664463)) (leaf 4301323))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 62129856716879)) (leaf 4588001)) (.fork (.fork (leaf 29138736029701) (leaf 1030033818471898054197563752480)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 96210421899279)) (leaf 132505178546321)) (.fork (.fork (leaf 106113677861009) (leaf 69827109511223)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 4571523) (leaf 53286355050)) (leaf 4456953)) (.fork (leaf 4497955) (leaf 64327672045637))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 901291679798411096616602468428)) (leaf 4243763)) (.fork (.fork (leaf 135805190037703) (leaf 128107668906181)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 1188499817268455151218130681952)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 732911281978543932467369508872)) (leaf 69827109511255)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 70926084087873)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 70927023349823) (leaf 46173003905)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 56154801)) (leaf 653)) (.fork (leaf 4211023) (leaf 134702322573365))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 62129856946281)) (leaf 122606352326811)) (.fork (.fork (leaf 58384665) (leaf 990414902064898750246649167888)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 133605898084451)) (leaf 67627683438675)) (.fork (.fork (leaf 631) (leaf 4555257)) (leaf 4555183)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 123709622395033)) (leaf 35736342749201)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 137997098901595)) (leaf 4473223))) (.fork (.fork (.fork (leaf 4292987) (leaf 119311307448473)) (leaf 4227333)) (.fork (leaf 37934560485379) (leaf 817101480593356630685620125706))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 4334095)) (leaf 635)) (.fork (.fork (leaf 141302345490653) (leaf 53221707)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 54139323) (leaf 67627683438643)) (leaf 127008023060679)) (.fork (.fork (leaf 69823216672815) (leaf 1129071441495734758279226654792)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 53328528793617)) (leaf 4456887)) (.fork (.fork (leaf 4227437) (leaf 86322064891931)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 4588009) (leaf 131403384938543)) (leaf 96214716899343)) (.fork (leaf 53332287348809) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 123708011454621)) (leaf 4522421)) (.fork (.fork (leaf 56548065) (leaf 4563499)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 4227393) (leaf 4506059)) (leaf 47833655336967)) (.fork (.fork (leaf 130303739076653) (leaf 56924943)) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 43433863553039)) (leaf 95111849811981)) (.fork (.fork (leaf 4440475) (leaf 4506057)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 4424185) (leaf 1138976170440675999679115264076)) (leaf 452368769771)) (.fork (leaf 4506001) (leaf 470624609051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 62127843418185)) (leaf 4309265)) (.fork (.fork (leaf 53565813) (leaf 445120127705)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 891386950410734484999266664520)) (leaf 4325661)) (.fork (.fork (leaf 53332555767837) (leaf 85218258296859)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 54155709)) (leaf 4587977)) (.fork (.fork (leaf 141304358985951) (leaf 118211393151111)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 57990033)) (leaf 56892171)) (.fork (leaf 56908557) (leaf 466194883345))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4211027)) (leaf 5014110)) (.fork (.fork (leaf 453979579121) (leaf 138005018534011)) (leaf 4243739))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 841863304062557166928214507588)) (leaf 128106595131529)) (.fork (leaf 4210951) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4292929)) (leaf 128106595147973)) (.fork (.fork (leaf 50601672770) (leaf 633)) (leaf 4456919))) (.fork (.fork (.fork (leaf 40132468775) (leaf 46574649350)) (leaf 119309428007063)) (.fork (leaf 48933703852101) (leaf 4243757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(monoC true 23 7 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 51272843340)) (leaf 101716973658265)) (.fork (.fork (leaf 4407791) (leaf 123709085556937)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 4489629) (leaf 4309289)) (leaf 56171187)) (.fork (.fork (leaf 53008689) (leaf 437468783299)) (leaf 1208304440598833875863278518376)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 226)) (leaf 4407759)) (.fork (.fork (leaf 623) (leaf 48934106112023)) (leaf 4506089))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 688339999733990172990103502854)) (leaf 4473241)) (.fork (leaf 141303956250817) (leaf 54483429))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 96210421866511)) (leaf 54532587)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 53332287348821)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 101717107974297)) (leaf 120407194820635)) (.fork (.fork (leaf 136904298930329) (leaf 871577492225609516479219892256)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4571553)) (leaf 464718308107)) (.fork (.fork (leaf 457201197817) (leaf 643)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 4407775) (leaf 1257824460501553204927940493436)) (leaf 42336097181701)) (.fork (leaf 48856629288) (leaf 55530236715013))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(monoC true 2 1 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 12645390409731)) (leaf 437603017411)) (.fork (.fork (leaf 4440533) (leaf 822053844696854088489839919116)) (leaf 4227445))) (.fork (.fork (.fork (leaf 4506029) (leaf 141303956250849)) (leaf 53332690018385)) (.fork (.fork (leaf 58022805) (leaf 56515293)) (leaf 4211015)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 467671458581)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 812149115899509319876720754696)) (leaf 44535120453701))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 70926621089889)) (leaf 891386950410734484999266664488)) (.fork (leaf 16079734143533146123) (leaf 112711552966797))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 38521659407)) (leaf 139103053652125)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4522395)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 4260137) (leaf 466060649233)) (leaf 629)) (.fork (.fork (leaf 4424133) (leaf 55531042086981)) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 66524816023605)) (leaf 55253571)) (.fork (.fork (leaf 64328477483107) (leaf 29139004465157)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 122) (leaf 123705863954585)) (leaf 4358453)) (.fork (leaf 593) (leaf 136904298930389))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 767577834835439091427274178582)) (leaf 4538821)) (.fork (.fork (leaf 136905372803241) (leaf 42334217674757)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 16404050496141025379) (leaf 4211039)) (leaf 4555181)) (.fork (.fork (leaf 4407767) (leaf 141303419248833)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 134702322327605)) (leaf 127008023044231)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 35736342732825)) (leaf 4506063))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 35736342749209)) (leaf 62128917192777)) (.fork (leaf 132505178595533) (leaf 4227433))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 1183547452611514839356069363806)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 85221748859011)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 39058595863)) (leaf 4260177)) (.fork (.fork (leaf 129207986053219) (leaf 585)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 118210990497927)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 99509896388629) (leaf 57629541)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 1084509830141125496230477217846)) (leaf 841863303177095435342177665044)) (.fork (leaf 130) (leaf 58384765))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 56335047)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 4555241)) (leaf 4358451))) (.fork (.fork (.fork (leaf 455724622579) (leaf 53331750363153)) (leaf 123705863954577)) (.fork (.fork (leaf 31339638497305) (leaf 127005338427527)) (leaf 4555265)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 1208304440340565946931072008296)) (leaf 57645927)) (.fork (.fork (leaf 444985893593) (leaf 124806046703747)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 123710025179345)) (leaf 53942691)) (.fork (leaf 583) (leaf 4587993))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 47782756376)) (leaf 950815326183454880137596502080)) (.fork (.fork (leaf 4276503) (leaf 4325715)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 51809779796) (leaf 51133264076869)) (leaf 469282267927)) (.fork (leaf 121509793800269) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4424137)) (leaf 57088803)) (.fork (.fork (leaf 44) (leaf 130304812884013)) (leaf 4227441))) (.fork (.fork (.fork (leaf 49796268086) (leaf 16516702610843853027)) (leaf 4210991)) (.fork (leaf 4432411) (leaf 792339658304644129070137147424))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 55417431)) (leaf 4391247)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4342039)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 4309295) (leaf 95118829920301)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 57105189) (leaf 1228113899115955198962762645616)) (leaf 96217938927759)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 70926889607277)) (leaf 58186665)) (.fork (.fork (leaf 53330676293661) (leaf 4440501)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 57285435) (leaf 85222151577731)) (leaf 1188499817268446144018875940960)) (.fork (leaf 138004481728715) (leaf 478410187567))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4456855)) (leaf 72019286728707)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 15971647750865510403)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 30239321546759)) (leaf 4260161)) (.fork (.fork (leaf 464449839883) (leaf 30239724199943)) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4465183)) (leaf 54876693)) (.fork (.fork (leaf 4587981) (leaf 4440525)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 66528037642341)) (leaf 4391251)) (.fork (leaf 935920755438411884356153589818) (leaf 139105066262651))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 120406925860891)) (leaf 106114751783085)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 4292891)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 673482904471784551806394269704)) (leaf 4342049)) (.fork (.fork (leaf 66527500738601) (leaf 54499815)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 26941189365801)) (leaf 4506061)) (.fork (.fork (leaf 124802288099427) (leaf 4366867)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 88520954912905)) (leaf 101717107974313)) (.fork (leaf 53959077) (leaf 57826173))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 1134023806189564056888371396682)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 831958574084535202057401466896) (leaf 133606435217507)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 58384681) (leaf 55531042054213)) (leaf 53330676293649)) (.fork (.fork (leaf 95117218521101) (leaf 841863304062557166928214392852)) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 132504104607917)) (leaf 52822711)) (.fork (.fork (leaf 137997233119323) (leaf 132506252353737)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 4374835)) (leaf 911196409186092209084383756336)) (.fork (leaf 1223161534459014884902752075886) (leaf 62129856700463))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(monoC true 28 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 53328528777233)) (leaf 4391263)) (.fork (.fork (leaf 35738356211743) (leaf 92919001325703)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 53385567)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 45636067449) (leaf 51129505521691)) (leaf 122610110881943)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 432904823479)) (leaf 457066963705)) (.fork (.fork (leaf 4210971) (leaf 4473303)) (leaf 4391255))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 4243717)) (leaf 66526426882133)) (.fork (leaf 58399683) (leaf 106115288703145))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 827006209981051255601953849358)) (leaf 24740152582149)) (.fork (.fork (leaf 120407060602907) (leaf 99509359386645)) (leaf 4325655))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 708149458509379421723259224078)) (leaf 51944013910)) (.fork (.fork (leaf 58384693) (leaf 62129722695761)) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 455858856691)) (leaf 140204578857083)) (.fork (.fork (leaf 140203907735727) (leaf 18144022454287)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 450892194535) (leaf 438945358537)) (leaf 4571537)) (.fork (leaf 55530505150469) (leaf 4391245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4456911)) (leaf 56531679)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 2163392811492445440261135065858036871672676356)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 85214097530899)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 132503030833297) (leaf 70926889590881)) (leaf 18144022454295)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 96216999387271)) (leaf 52229017165851)) (.fork (.fork (leaf 4334095) (leaf 693292363247137775041065943048)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4489633)) (leaf 131407143362735)) (.fork (leaf 59928820162629) (leaf 121506840682651))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 132506252353681)) (leaf 139100905971885)) (.fork (.fork (leaf 4473317) (leaf 72018481422339)) (leaf 4260225))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 26)) (leaf 4342043)) (.fork (leaf 4407711) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 4211043)) (leaf 70926620958785)) (.fork (.fork (leaf 117111747322053) (leaf 118207768879239)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 4342109) (leaf 14844950634499)) (leaf 132506789159081)) (.fork (leaf 4358505) (leaf 95119232573485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4440549)) (leaf 665)) (.fork (.fork (leaf 57056031) (leaf 72019286745091)) (leaf 54122937))) (.fork (.fork (.fork (leaf 4276485) (leaf 137997233135739)) (leaf 87420906365063)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 66528305913909)) (leaf 4342113)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 140204578791547)) (leaf 135805189939383)) (.fork (.fork (leaf 92918464454791) (leaf 4243781)) (leaf 56351433))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 50064736314)) (leaf 140200686117039)) (.fork (leaf 76425118900227) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 66527500509225)) (leaf 114912858284177)) (.fork (.fork (leaf 132503030849709) (leaf 70927023808609)) (leaf 4522465))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 95118293082253)) (leaf 133605897429091)) (.fork (.fork (leaf 4456905) (leaf 33538661785629)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4210947)) (leaf 4391267)) (.fork (.fork (leaf 647) (leaf 4456841)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 53926305) (leaf 69827243663455)) (leaf 990414901474535384244131266576)) (.fork (leaf 133605897822307) (leaf 451160662759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4587991)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 4587973) (leaf 21442020302851)) (leaf 4456945))) (.fork (.fork (.fork (leaf 4538837) (leaf 138004750229731)) (leaf 35737953542169)) (.fork (.fork (leaf 96214716899371) (leaf 1105924)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 131404458745903)) (leaf 53778831)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 1010224360840251973481320742936)) (leaf 4555191))) (.fork (.fork (.fork (leaf 54352341) (leaf 57730333745221)) (leaf 88520954929301)) (.fork (leaf 655) (leaf 4260175))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4505987)) (leaf 434515632827)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 1109271653573455062323789299776)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 4358521) (leaf 1109252612881106658073752371264)) (leaf 110512261111943)) (.fork (.fork (leaf 128108608643271) (leaf 95115071037483)) (leaf 713101823203226734181224775696)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 4555249)) (leaf 40669405231)) (.fork (.fork (leaf 127008828317795) (leaf 47380054034)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 67626072694811)) (leaf 91819355463811)) (.fork (leaf 138003407855771) (leaf 51129237069837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 84122371432583)) (leaf 100615985488007)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 767577834835439091427274276902)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 673) (leaf 4440541)) (leaf 4587989)) (.fork (.fork (leaf 1208302022488926717672722595944) (leaf 119311441666201)) (leaf 105015240155183)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 123709890863261)) (leaf 54494462076)) (.fork (.fork (leaf 123709622509781) (leaf 53332287234073)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 4325659) (leaf 4440477)) (leaf 4399639)) (.fork (leaf 62127843385361) (leaf 88520954929289))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 29140078338053)) (leaf 4424085)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 123708011454617)) (leaf 4309293))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4473305)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 123709085556881) (leaf 138003542139035)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 53689057392)) (leaf 58384717)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 99509896421429)) (leaf 4325717))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 66524279136309)) (leaf 95115071070253)) (.fork (leaf 140204713140347) (leaf 1138976170883411369896294056012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 95, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 787387293610801321311109300254)) (leaf 132507057627309)) (.fork (.fork (leaf 42682916941) (leaf 461630923525)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 48934106603545)) (leaf 53332555767885)) (.fork (.fork (leaf 4588017) (leaf 105015105872015)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 679)) (leaf 99509627953173)) (.fork (.fork (leaf 100617059377319) (leaf 4211031)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 727958917284696616160911966214)) (leaf 99513654485013)) (.fork (leaf 83022322917507) (leaf 4587979))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 114909770817673)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 51407077454) (leaf 1049843277800703140339202981928)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 1049828770395719859609753681960)) (leaf 851768033450251791294591041608)) (.fork (leaf 4227405) (leaf 4276553)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 56695539)) (leaf 105015105675311)) (.fork (.fork (leaf 70926889607261) (leaf 1158785629363652716749034913876)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4538769) (leaf 1218209169838954549289179250796)) (leaf 70926889394241)) (.fork (leaf 70926889525345) (leaf 732911281978507899821858521096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4555189)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 70926889525313) (leaf 43435608825863)) (leaf 4473301))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 135805324288227)) (leaf 53331750412361)) (.fork (.fork (leaf 66526426865689) (leaf 4309255)) (leaf 66528440295513)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 116008879808643)) (leaf 141304358985975)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 121510330736797)) (leaf 4211007))) (.fork (.fork (.fork (leaf 4407727) (leaf 109411541508227)) (leaf 114912858317001)) (.fork (leaf 53331750035473) (leaf 70926889590897))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4473271)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 123709622493337) (leaf 4571575)) (leaf 831958574674898568059919368264))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 57809787)) (leaf 4276521)) (.fork (.fork (leaf 4243811) (leaf 103916265447477)) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 945862961526514563876414799934)) (leaf 137997233119347)) (.fork (.fork (leaf 57662313) (leaf 138005287166179)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 4440523) (leaf 118209782145159)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4424105) (leaf 4522489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4456937)) (leaf 123709622493385)) (.fork (.fork (leaf 118208171532423) (leaf 4292973)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 807196751205662006868865245250) (leaf 123709085573325)) (leaf 4325749)) (.fork (.fork (leaf 25840603750407) (leaf 123709085573321)) (leaf 138005152948451)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 119311039013063)) (leaf 138005018599603)) (.fork (.fork (leaf 141302345474209) (leaf 443777786579)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 476933612333) (leaf 45099130993)) (leaf 4456927)) (.fork (leaf 99517816021045) (leaf 39192829977))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4407707)) (leaf 66526426767385)) (.fork (.fork (leaf 130303739125805) (leaf 55040553)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 990405230067978467210733617168)) (leaf 822024830477183337389646970892)) (.fork (.fork (leaf 110511187435657) (leaf 4473257)) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4407683)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 836910939368709853920291733522)) (leaf 53002939))) (.fork (.fork (.fork (leaf 4571585) (leaf 107212249784323)) (leaf 96218475782191)) (.fork (leaf 105015105871919) (leaf 463107498759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 822053845287203942044074016780)) (leaf 35737953558581)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 53328528744465)) (leaf 53582199))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1025081454921766890906921844766)) (leaf 62129454227497)) (.fork (.fork (leaf 443643552467) (leaf 4309321)) (leaf 693292364427729395758477246472)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 911196409186092210184164016176)) (leaf 70925010313305)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 68726792429613)) (leaf 4325657))) (.fork (.fork (.fork (leaf 4456857) (leaf 66526963769429)) (leaf 70927023743073)) (.fork (leaf 70927023611969) (leaf 44025258081))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 472235418401)) (leaf 615)) (.fork (.fork (leaf 4374801) (leaf 34636696870927)) (leaf 4506085))) (.fork (.fork (.fork (leaf 4563499) (leaf 51132727140421)) (leaf 87421443301511)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 47832447000599)) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 1084492905179650891422031331382)) (leaf 124808194449539)) (.fork (.fork (leaf 464852542219) (leaf 120406926254107)) (leaf 4227397))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4243829)) (leaf 103915996749877)) (.fork (leaf 101716973494325) (leaf 97318524526737))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 125906229502117)) (leaf 80814775779332)) (.fork (.fork (leaf 4227361) (leaf 4538831)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 53598585) (leaf 16084238292916330507)) (leaf 4292939)) (.fork (.fork (leaf 4522497) (leaf 458677773053)) (leaf 4391243)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 1143923699357457876775989264462)) (leaf 132507192058031)) (.fork (.fork (leaf 96214716899367) (leaf 4260167)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 76424849481731)) (leaf 30238650343447)) (.fork (leaf 30238247673863) (leaf 4456897))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 1247918824308831417896466317432)) (leaf 96217938911367)) (.fork (.fork (leaf 42334217707533) (leaf 97318389293101)) (leaf 4243821))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 119311441764563)) (leaf 4358509)) (.fork (leaf 4506031) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 127008962797667)) (leaf 57730333810761)) (.fork (.fork (leaf 99516339658901) (leaf 4358455)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 4325685) (leaf 4538849)) (leaf 56138415)) (.fork (leaf 136905372803273) (leaf 4260119))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31430f8b031a7133de4cc8cf71ad135b667c8d6b933235a651282289acf2b246b2c61f1605358e50e84669ac3353c1d580c510aa1e9430f86cb160632446afc2891ab5357652c86bb05d1356e5488d5b16e62dd44fe8549010e13aa6adcd31132203e444d808713fa2de42a44d419a662cd415c81af0f1634da6accd551a9e35642d98ac90c3e25240628d3916060a240438d410a922e8464582e49a831cac2d98ac90c3e03144a48d409ab3353c6aa89490b6603145d28bab1aaf0b9464386ca9aab1cac6a7c23d1aa7246c1448a911aa2354c5ba8b791a9d354e6a983031032246c1b8828915ce021c62a85489aa703e427589911a622dcc4fe8c4d189e152457386ef06e220626a8cb7716f6353e5938d3113fa353644d89909a97129c1d5811d10722cac32480db14de03bc4c34d49894e324c6468d489a87266433a8a251146350a6a4cb4900661abc6a3c6cb17420b926a2c4670a91350e20a8ced045135063658d3919222c0c2a48289010d34fe14580649a772a3469d4d3d8dd234ee41a847c9a7334e45d08ba905ca32245734d398d96321c64782e517462b9a69bcd211a4a34d624b8c27109134ce59a839a9a631e043214d2f857a1742696c48f0ba134ae01d85d09a53174453e81e29a4f174444381e29a4b174426d81e29a4717442ea81e29a4317440f481e29a3f17441eb81e29a3b174425788829a37174406388829a33174456788829a2f174439788829a2b18f436a4d1384b21b52688c4370da9343e44187790ba13436441838b0ba1342e44189270ba1342644185810ba1341e11688829a0b0d9c4414d03921e220a680c883078e136267fc88312da136267ec8830b8a136267dc88314d6136267cc8830d9a136267bc88305ce136267ac88310ea1362679c88309921362678c8830e961362677c88306a61362676c88311fe1362675c5d104020392674c5d107ce0392673c5d1002e0392672c5d116ae0392671c88309be0f4a670c88301d20f4a66fc883130a0f4a66ecaa90da9336e19d86d499b323ac36a4cd78a6a1b5266ac14b0da9334e4f286d499a318b436a4ccf848e1b52666c7df0da9332e21586d49993014c36a4cc7881e1b52662c6d5006e0bca661c6d515e60bca660c6d50eaa0bca65fc6d506ba0bca65ec6d512160bca65dc6d502da0bca65cc6d50caa0bca65bc6d504de0bca65ac6d50ff60bca659c3d3015a220a658c3d31566220a657c3d30e22220a656c57101c932ae0c480e4995319cc0724ca788da0392652c08d01c9328e54a80e499431bd40724c9f803a039264ec7bb01c9326e4b080e4993313040724c9781ca2b7c4bd4c9581ca0d244bd4c9381ca150c4bd4c9181ca27e44bd4c8f81ca18fc4bd4c8d81ca096c4bd4c8b81ca10e44bd4c8981ca01744bd4c8781ca2c844bd4c8581ca223c1e94c8381ca13841e94c8181ca03b41e94c7f81ca262c1e94c7d8f461b5263dc3a90da931e64a386d498ef0f4c2d880e498eb0f4c0e280e498e70f4c52980e498e30f4c35680e498df03dc1e94c6d931e0f4a635c5e707a531a600c83d298cf2d641e94c658f6a0f4a631c3b707a531864ac83d298bf0f4c0a9800098bb0f4c4f7800098b70f4c31b800098b30f4c128800098af0f4c3f2800098ab0f4c218800098a70f4c02c800098a30f4c58c8000989f0f4c3b98000989b0f4c1c38000989714640f14c49938e078a623c22503c5311657c81e298871d640f14c4186c2078a61fc07303c530f654081e298770bdc0f14c399116078a61bc1e316d2174261ac1e30f961742619c3cb03c530c60f18a710ba130be0f182eb0ba130b60f184cf0ba130ae0f18aed0ba130a60f183590ba1309e0f189070ba130960f1891d09b1308e0f1856d09b130860f1818509b1307e0f18a2109b1307623a82f29837025c1794c19953e0bca60bc70105e5305618a82f2982722c41794c1183a61362607c6c909b1303617184d8981721c426c4c0989b2151c4414c0789b219044414c0584c21362601c4d90556220a600c1e3029a25ea5ffc1e313ce25ea5fec1e30c5e25ea5fdc1e3049225ea5fccb4705e52fde0c982f297eb28a41794bf38cf20bca5f8c29505e52fbe41282f297db11c41794beb95320bca5f4c6fb05e52f9e18882f297cb22ac1794be385e601c436a4be185e629fc36a4bdf8db20bca5eec2f305ea1b525edc2f311121b525ecc2f309ba1b525ebc2f30bae1b525eac2f303d61b525e9c2f316ce1b525e8c2f30f921b525e7c4a905e52f3652f897a97971afc4bd4bc990d225ea5e3c4bb12f52f16068897a97872b6c4bd4bc18e7625ea5dfc7e712f52ef658d897a97771dd44bd4bb9871225ea5dbc97b105603925dac97b012a03925d9c97b153a03925d8c6ff12f52ebe4bd810f01c92eb64bd85f901c92eae4bd83f901c92ea64bd802501c92e9e4bd8b3d01c92e964bd83a101c92e8e4bd893b01c92e864bd85a101c92e7e4bd854500012e764bd89fb00012e6e179836b0da92e660bb82f2972f284c1794b958cc60bca5c9c27f05e52e4640682f2971f116c1794b8d831a00025c5ca2700012e264118000970f0fb40004b85803e00025c1c001137e0f4a5c0c0010c160f4a5bfc21f00012df6000890907a52dee0008a0707a52de6000865307a52dde000844b07a52dd6000806d07a52dce0008a7b07a5) (ReplayFast.packedGroup 6 0x3bd671a8ef49d6317747584eaf83b63aba6a0cd410d6d35a61598d689db33b6416f4ed79dae1bda72ace550ae53bde77b89bc9d1708c433084e3079221e448084430b1a3a2c762831f1016187c30982fd1cf235546b14efd9dfa2c72787c0030a621f3a786c2fd1e17184c4054f099a2e346c1af4f07879a183a782cdfd14ae334438289771e0724a4780c53100053bfe71f879d188a085a77ec4bd1d5229da77dce4b0c613be64a0849a9def212449a88409deb307c61180049de7057c1ea4e8b9d1635a2778c4e70d1a08da777c3cd0e793bb671687ec9dd70f3454d4ee59a423aac3158ee5092d3ba642f88d69d1b0c7c3d24ecf8f323b3a74acd691d2a354c74688729dcf0b5456e4ee58d3212cc28887aa9dc71f744104ee1896618aa744ce8914dd381670289c29d1b354474683c29aa337646a84edf87e60c4a76ec31f02c2019c3484edb82c2019c51e4d3d9c4234f269dcae11645312e6238c4b1a7b11844098d3d029e34ea76ccb5d06163b5e0c58e559caa0b3c6a0c0351a820c8a76ac52910e53b2e05d89411d9626b2769c79910993b0e76186909da31a1c2814d6b9ad6258c01f4ecf858601da766ca5d11cd3b2e3438a370a0605cc3cc8ec705860bec03b4ec98b721dea763caf71bda1d5a762cac90b66142451e8ec380ce261c0b088910b92132a760c4cb02c2019a75fc3f3031d3a2e74582b29d7b04145324ebb94de3ae641c80db0c922caa75bc8a30b7939560a48e549d6b342c1f54eb39c8a13ba758c6d11d5f2ba41328783090235a2756cb2713f93aae67d89cc9d5316e40f24ea7879a2782752c531028939ee63d8e7a9d4737640ef4c8398fe320c6428def121a203c0af81269d430aa474fc98703e622444b84e999d322dcc4fe84eb1ab2142441c8b2b0c92036c53780ef130d3a7661a844e97af26545eb83069ac3353c6b087a515ce323c3654e9b8b9e31941774bc383462f0c1534e999a62264407c8d590a1220e4595864901b629bc07789869d2f35545734e95959216cc2848e939072261c59580ef0c9229bc06d4e6b9c4a33745b283dd15b20b54306800b1cd53a4662685489d1f187c42a82e49d1b0acc745cb2b0c92036c5378e8981de261a730ce6116dd3a1e71a82fb13da374c0b74e8587aa39dc0ec4e83817a0fcc1e74e8187b2057c4ff4d519bfa25da6a2cb7d1a8a354273fcdbd060a22b42204d3987561d94211861f159221543d28d389ce3389466681471ce139f634b89769cf71d3c0ec4e7998a631646ad4e7794ba07da73ac3cd16dd39ce4658aca9ce306944b34e6f840a265c56c87f50b1539b61f984829cd7259c2cc8cc69cd329741ec4e678b72176a732c8cb0445398e39e8e61879a003a72fc3dd0a62002a72ecb6f079a2d826b1cc5d18b22b9c5be8ba91aa215246b184671a7228743d28e5b0ec9359e5d08ba30d962b9c3d28d669cb72b2430f4e59823a0eac6a788550b661e9430f85090d9607545d48c5115ce356c6aacb03051135a63038d69136a071c6aa4d699ad207541448e5798a2315c6ad4e5599f62732728ce511091394e2888699092d394659a878a9a6734cc0d74e4f929235526a7c0c51a9d354e4ed8d529c9b1e0451d4e4b814e2ab2724c7090635391e45b85049c8b045c4d74e438c0a0862720c407005938fe5a2879e9c7b0e9c4a24e3b8b5a070271cca510d5138de16388509c6b12840604e3395861c9a718c33111c138be29281389c5b10740234e2b95fa1d7a714c36d1229389e2b181789c4b28543334e2385062042710c45f0105387e079898c9c3b17840fe4e1b87c6004a70ccb530f5d385e1d989529c2b296435d4e1385a2218a708c5b51a75383e3598d3a9c1b1e0432e4e0b8f0209d2704c7811001381e3c084529c0b34ec23d86d49c0734ec05186d499bb337469d4e018c0234ea6ffc2151a7537f62018d3a9bf700ac69d4df9968234ea6fbc79b1a7537d64a18d3a9be716ac69d4df1837a34ea6f7c3011a7537b669d88931a7937ae69d80f11a7937a669d85df1a79379e69d81f91a79379669d83df1a79378e69d80111a79378669d8b4f1a79377e69d87ad1a79377669d83af1a79376e69d883f0da9376669d84890da9375e3c0807c9bab2a2469d4dd38dc234ea6e8c2ff1a75373e3c089d89b9b1e0430e4dcb8f0214ec1e94dc98fb234f26e3c4251a7937165838d3c9b871da469e4dc186ea34f26dfcd3d005e0bca5fccbf91a7936f669e87a105e536ee5628d3c9b731ca469e4db7866634f26dac8e31a7936ce2938d3c9b6304ec69e4daf93ae34f26d6c6191a7936ae11c8d3c9b53107c69e4da79a761ec469e4da59a760ed469e4da392aa34f26d0cd3d0b6e34ea6cfcd3d14b634ea6cecd3d0d7a34ea6cdcd3d05a634ea6cccd3d10ca34ea6cbcd3b096e34f26cacd3d019a34ea6c9cd3d15ae34ea6c8cd3d0e6a34ea6c7cd3d068234ea6c6cd3d162a34ea6c5cd3d05920bca6c4cd3d10ae0bca5e7cbcf1a79361e69e82e11a7536162628d3c9b07035469e4d8195c634f26bfc7431a7935f61a68d3c9af723e469e4d798f0208226bbcac30e4e037a6bac7250b5217fc41982a5135a05cc4a089ed093601da6a5cd4b027d35ce46d82fc9ae3003c6b7c3cd0b05358e1d58c5d18b2314c6b0885515ce187c5be8d510eca358c2a44d699aaa353c2d989491592)) (q (ReplayFast.packedGroup 6 0x3d9e7248f669faf38647d54dd798fe375a6bccd891af13a766df8e9c9eeb39247ba4f919c323e427eace3512fa36842e94bd79c8a2f5a738ccdd1ce13da66698f689fa737e47404fb99f7210fa7e8cfd11fa6220c4f985d09fa73f4c0f18aa10ba13f4e26c811311053f467e88fd309b226944414fd383c602642e84fd1910605642e84fcf9c6a2fec5ff83c51b0a174a7e6ccdd1bf2351a7e5ce4506f13f260b98a3713593e0629886929dbb389403282ad0c89359672088b29a93388446f4e7999b61d3c63d8d5c98bf38842904ebb9d76202c4c382310c26198462f8e791a922244144813f0b9235942658edd03a939f66ec8e1f050e39f26a4c9871a9222447c088bc9f8f2d847e2c3cd109d3f0e4d88be71ec13f0644b8ec49f7f156c4d687ef10652e0e07d810902513a463e28ead9b960fcc4774b799c5e047a7c6c6ef060613ac7c68b7916ea3ab27c6ce911f193d4643c890108863d42758ceb1130d35561de84c29d77261c75d8d5e9a631df46acc0a118bb17fc76cc5a91ee31c947bccf7908b23dc267bc1751a5233dc7c58ed89ef3010c40584191ef13a6674c880b0c26317417e4f0b9e16313c6ac4e999e16313c74c4f0b98b607527bccf7905f939e673c82fc98b331647858d3098b3316417e4c5798ae31346accf8d0a123562698cc57189a3a6262bcc5703a935366a68d309aaf3ef46ab861e9f7b3ef46aa8b8316ea3eea7decb7d1f722b9a7ddcb271ab5317e62f82fc9ef3317c7bc4fb99f723eec0728a3107a53eee7dd897b127e03927ddc00114960f4a7dccfb91f76000435083d29f7725ec1d180e49f7303940cd83d29f6f388418e8a169f6b1a7c15d89031f672f9470f8bcf14aa36ac3254fb19c920bb26a2ce790512317462c8765160628746a28ae698a7314c7c68d5918be14240ea4d6d9b8a0c3c2c84f8f9c822a926a3ce250d8d3b5645d86971ed7387c6ec8e151ed625ba6b3c6e307913e2e6178c2b1f1539665bb8b750efe0c9414d8bb09a73392c4144d4f9a9e0b92727ce1905453e966038d891b323e9274acdbd02322f9c1314e8b98a60bf4309880b1c3231440ea8e8b1d2a286c1e14d61823a0eac253813f1ac2393c1d584a7027e34e450e8c5118ae316c72c8c5718a2356c1448c5b17462b9c58183ab1ace129c3148ed49cb3356c6a28ae705ca0a2458187311da9393e0ea85090b66393c56486cb1aa62e84439873105c9357e08e83ab094e04fc64b8d5f18a2075464b8c95192632342848e591c9e351a6afcd651abd3c8662f82fd1e4204cc6158c2f109a3e3c7c58d6c9f1f3e3c3cc4eaf81de3aba7d7cc7b1a22336c3a781d906f23b340fb4fad9766094a7d5c8311bca2a9a7d4ce1b00993e9e581866c9f4b25a46cb81f11af2165c1864fa3956a1ff45ef4fa180c610fc5938e4c9f3f28042a78325091a0a6c47e826300ca2f145dd8bb09f3b19342a74f9b8a9e193447e4f9991ee2c8a7cbc83313593e565e782669f271e0411d4f918a36365c38f4f699c3e3da26abcba51756355c08e88391656192406d8a6f01de261a67bc67509e60ef4069825d03420c6401486a513a2236c42682fd0f3233dc7c7c5030b7a1a1c3a0843a9f1b03e4275899113fa2dcc6984f8b9dca3e266928e509e43317c79082fd077a04cc42687990a061a1c21d84c31a520d927c3c81d08793e16309827c9f07301c70f8d89165a058c55a899b0f8235e46d089689f031724760cec10d213dfe7158b1d18ce18ea6abc3ab159221543d28d569efb30541fb80fc9ef7337471289669ef3314c74c81d49eef3374712814714cd359664b8c95192632341d58d391ace28741728d4510aa35945734f7580d236644984f739c2a04d444e892a9d7703bc75d4f719d62261a7b7c53107b935866a785b3023a142469c81d5143a314462b8c5b1a8a39645da8d609edb2e44378892a9ed739844bb4f699232354269fcbf91c4a2f9c6da84fb1a7d3d9e2698de714e93d867128dbd1ec13d9646886db02513d8e7228d1105b602445854f61932636cc3224f5f9bb225dc7308d5c9cef0f6473b8d5c9ebb38545f4861503453d6e508888c9eb30ae43894f5799ba1b1c0ad89669eab305c2354f539c2e23627a8c1a7155d3d3e6658e2519ba2d844f085c1114e2c2a7a6ce2519ba259c20685c09ae70f344ba4ed986ca3b6412e81a1063200a43528cff1ae53d2e5ba8eec9e9310f440e83509d4f3a9c4ba4f4787e60dea7a2cee712513a0666581a51e453c5e52b8e2519ba2c4c7408f169e873a940054f418a12393c3654f3f85463cf66b78b609e7733446478c91034a3c8c1e08b61068a12e44778b6f1b961a5c6a84edb89963b6c1e14f259c423c9279cc3f301793cde6e989ed0e093cd66e38b6a9a6b14442458699126a34d2799ce2d04ad3cc64f188ed154d3cbe3ee82909e5b20cc08a4d439a8616f2795c325001230ca794c9990b793c8e66e8f229e4f342c68786769e4b244446f4f239c4a18a44b34eab9a6e12cc3158eaa9e4333e42798e5504513c7e71a8b6a9e3b301461987450c9a07b278dc5b903dd3c6634388b504ed3b8677089cc9e2f2c4c52b858a9d033a043634f15930e22442e44d33816e125c69987129e27203c6f74d378b2a1eac288848b0d3224d469b4f119dca19d427983bd098634a41b24d638b1e3b162968cc50285) (ReplayFast.packedGroup 6 0xf0c6b480db0c913a360ea8e8d0d953d067a081d49ea33d440ea519983aa0c7c1d5519783aa14242d9519585ca21cc35785289aa70b9443988551aa5464e17286af027d355620a803f1146258a76bc41506ca3b5c6aa4f85882a00fc76b87bc9d6f3adc20a4ebd9d7a10526acc3650ab63564570805e9e5b0d942798d549a7734ec1b24d319a620d2c1b24c5d98ba0a940b94ed984ee3cb476c4eb185fa22347c28eb09da70bf47698132a3231b2c08e87a4a31f00cc365518d892e02dc34c88c49def3bdc24b4f599eb202da8c5c7ef0ab5462640180771ef22cfc24d518790062cfc05d4f719ee20e944014ef980ee3be47bc4f2f939a3cbc1144d41939a235c6a0862a9dc73b8c4e65185944a08a272ace550451460e01f84f30f79460601f899912c5301640e8ae518092f7e40e865717bd3fbe40e8b0f1fdd35e640e84f51af145fe40e88f4a2fb207422a517b903a2c7a8bcc81d120545de32687451809368e32683e51b4545d632681071af145ce3268b10a2e319343bb516f8c9a01e28b6c64d058145ae32682729e27057c7894cc782be144c663516982be1cca8b3c15f16d945960af8a32a2c7057c353516182be1db28afc5310246331a6e5c53110ce372a8aec5310201456e2988682a2b314c44ae51578a6200f28aac53106fd454e29884a4a2a314c42554def879a01fc6f74b81879a1bb45c0514f879a0a828a6c3cd12ad452e1e680c2976303644928bb0a29303641868d78a28f03643a6514581b206d28a1c0d904bd30ce55589811865450655580d7180944fe55585e31b4544f65558a0917bd44ee5558578a2732aac1fd513795560a3289acaab15fd44ce5558166a2632aac3a4512f95560d52896c5d9050237ba895c5d908ca2e02894c5d9039a372a893c5d9118544962ec8a4ea0cb0fcc1bd906499330fcc4378c98a2470fcc44c8b80a2430fcc101511f87e6070a88ec3f314c1446e1f98790a2330fcc24c51178e3a23ec6024fed8e3a0ee47f651158e3a0a6c5d851138e3a0df47f74b7f8e3a231c5bf51118e3a244a887c71d156d443638e83aca2171c744fa51098e3a1c8a883c71d0d1d441638e8450a2071c7443e51018e3a159287fc71d0be543f638e870ca1f719641a78c04a1f3196400a8da2a1ef196433e8bb0a1eb196438a8b7e9f5b19644f88faca1e719644cd8d78a1e319645a850ef8cb22212876c6590ed543ae32c8a86a1d321cc2538528a1cf21cc5648d529f1b2b9c3a3842303013e9e57387471f4e3e32872c8cb151637ba871c8cb0c1a331a870c8cb05ba326286fc8cb0e72372a86ec8cb122d436e46581cea1b3232c3ad4c3796e230da74ec7d31d39435e2638c04a1ab07fc6d150d396aa368a868c35b1b45433e1388bdea19b15545ef50cb87d23fb2864c1551f59431e29e8faca18b23c47d650c38c723eb2860c6511f5942fe5158bb0a17b065c5d850bb8af62ec285cc0511fdd42de2248feea16b22946bc50b38bda35e2858c06b1af142be3728deea15b11746f750ab961a4192854c6c51931429e5318c98a14b02145c050a3929e2b4a850c20714c9427e4a080baa13b04741d5509b894e04fa6b4cb2b1ad135362b48d4ca13328746a6c4671a993e0e7288ee49f4b3e947c14f4f9c8a3d3a735cccb1cd53cfe5898e451a2224147a74f319c323cc2641ce3519053a0670c8ded1bce3a043148f3e9ecb38647b24d6d9c9235b27b6ce151ed92f0e70a8bc29ec7333c7b14f7d9c8a3df279bce191e6d3cd671a8f34a12f38dc4e050959c6e1452849ce371191424671a8004a11f38e4067508d9c8a2c2a845ce45084d4226725824a9c5f38bc28550879c5e22fa842ce2f1371420e70c8abaa103386c3d4507f9c2a171a83ece1514d941ee70a86cea0f338544b7507797c627da83ace410e0541ce718864ea0e3390418b506f9c362c12836ce1b0ecd41ae71c8576a0d338e414950679c4204da832cbb5123d418e70a892aa0c338844e9505f9c4208ca82ece210c2d416e70c88d0a0b339242c85057983e090a82ace350aad414e7018204a0a3392443f504f9c6a2432826ce3502dd412e71a835ea09338fc49650479c3211e2822ce19013d410e71f858aa08338fc594503f9c6e268281ece3707e940ee71b85f4a07338dc10650379c5610ca81ace2b163940ce7158254a06338ac02d502f9c321c12816ce2b0c752e065c084e8a057392459850299c4205ea813ce4b08e5409672085a2a047390449e50219c921b4a80fce4901c1407670d8b4ca03738fc5a150199c3204a280bce3f042d405671f8602a02738fc20250119c6a079a807ce49072940367248786a01738ac04d50099c5611da803ce2b15454016715829ea00738bc25650019c8a03f27ffce450bd53ff672589e89ff738fc3ce4ff99c2a0a9a7fbce2b0d013fd6722889e9fe7301c4b44ff19c2a28e27f7cb8112413fb65da895a9fd738542c24fe99c2a1a227f3ce15034530de61b88ce9fcb38bc3584fe39c5e216a6edcddb00f53f8671587e89fbf39140274fdd9c2a076276ecdbd1db93f6e6728e3b14313d1e5da855f1bf211fc0d286291d02247c7a383c09a8f33746a34fd999ce38f44294e959c4a3a527bbccd71eed3eb65fc8fac9f2b387c7ca4f239bf23c8a7abce251ead312e7108c4a9aa3387c6a84f099c6a3c22763ce351d8d))) (q (q (ReplayFast.packedGroup 6 0x332493c839124f5495e62c8f0d1aae3ac492b92411d323a5c6ad8fbb18aa49c47448eb8a4e32e3c786919724e2465c5c78f0d24d61a5c6648e1f232e48545c78d8916e636f475d8ba108d236047a0847f24ca1fe43bf87f1164a34dc882910f22623eb48e491c71b4a36a46d98e230232049475791cd21ce44f44888a1b1d1630fc93083cf1e0230cc7148f391252308c6108fd11a9241747708ddd1a0e46148228f291c722ae484b8d58a4cb11fc6c084690d2e332470f8d31171e36246de90631ff2291446691c715e205741a8854b11fa34dc6bc8bdf21e23eb48b68c11187e469c3c491d912e61f3493190e71bfa286c745855f24c20f3c7808ebf1e7224a49328c25222d499687c8da91d5e0e446a4905d1e4e37746838ee11c9e278c932526b9a9e321c7a084ed136204d48e383511f0e418a938d271171e13b44d88135238e49ac1a852719e82321c6a784691d1235a46d891c906a245e4938527b9aa237741e78f391a9149e666486971bfa286c8da92779e06393a912d199244949d66d891c2a4e73e5c76c812b1df149c67c3926fa38649b64219062a4d73e1c831526991da093c7e48ef8a4cf338c7625265a30a4602931cdb320314986745855f24bf448c1e7525d8c2a426292dd063108649666d891c2a4af3a2475c8e5b1a02465a92ac1c92385494e8cc8e8ea4a3418c52291c6a49f3b4484f9187249648dc7e4524d95e205ac6d891c10162470a925ced1213e461c0068fc8a48b46649225249999237fc74d52479e82465c5d08d4ea48b354c91e90e6a48733346ff8e7ca327426c5a4918f1742464a920cb7716f648fe59391a8a47b2e847464d319f3234c47cb909f1d7548ee4e591f2a47337248f95237972e3614858523590c22e642354d358b2a34d2919d1851d7948c68488f3509a238ca917d215175e48bc76d4cfd99fa3b847448d371ad248be0b58fb2a45b4274914ce891d7131566288fbd18aa2ddc5bd91a899f3460467c9184a457428467c8cfd1e5d47a672791e9244540fe469903e975f30bc61590a31a42349477b521da43a2d245d78bad174e48ac9148c54a45746645d68ba7244948a68749195190e463a913ce1100ea1794826521798022fec9089186a44b439c6a98c871d1948565d78bad242a48945d38c871a9e323c5d79197242a485a912cc551e81488e6e8902e9a8b2e9c6a7921d175e2eb48c78e8f1a8a31547698e8d0cc23b0a910d21d175a463c87390e91d1a351490fcec11da6486a5dbd21d175a2e9c5db87d11cea3c04007892920f635746398c790e16463c8708d5318fe32047274c5598b6485a905d20b1d193e9e7d38c550e8e1d940c04c55989e31546ad521d9ace22f47a88ec11e433c8490dc6611e294866283855f20f235c472752179d2e395a90ace5b175a2e9c84e92092321484e6fb91b4a3d32b048f45211830e2f74511520f9bee332415b82a9241b46d472e8f7aa4174664904cc871d1d481e9038baf175a2e9c8cc8e8d1922323c6438fbb1d1e3a5a903cbaf174e396c6a792059916322474b8fbaa40722f45d6918f21362ebc7d38f8d1cb6395c7464efd9c56376477e4e6f9766380c7374f059c3e37647824e4d964e018c7264f618cde38545f98f611e9224aa7afccd31c3e3d7a78bccd91c7e3c5a79dce1f1bee3cea84cc0630a9227f4573842321313536031854913fa1d1c0258d4ca40336f471284090c8947fe6c6864d0fc21dc28fecd8d01b227ac3b851fb9b1a2aac3198770a0a72ecc2ec830920a547e66c6871d00aa1dc27f9cd8b0cb21f047f951f79b1a19642168770a0ef3424465854120ed47d65d988cb132e414a8f9cd8b03c23fca702cd8d049a1dc261acc35015e38128f8cbb31142414a8f7cbb30206414a8f6cbb309e2414a7d5c2451c32205c2af8faa9adb36ec6b64e8599a6387c6ff8c7b1bb238543b1855113523a1417751eb9902385c1964f5399023d4a8f4cc811c2e04c2670ce2919c206da8f3cbcf1c3e11128f2cbcf1c3e1fda8f1cbcf1c3e2cb273fcbf51c4a39fa8f0ce29025d477e71380eaa3bb389c4c44eed98023bb2799cc011e65476e5fd8e3b12a147665fd8e3b0761475e714822aa3ab38f45fe8560a3a738f45fe8664a3a3388c41b51cf9c7633943344b9d9c2e2e744c151cd9c2e2e7417c51cb9b7a38943f951c99b7a389403251c79b7a389422051c5979e387c59651c3979e387c32551c19b7a389413151bf9b7a389432251bd9c3a26da8ddce2519ba1702721ce2519ba299a75ace431d6946e671e8ce70d5546de71e8ce7094546d66ec8e1f12ed3a8e70f8ea29d37387c6ec8e9aa367387c6ec82eea363387c6ec85ce9cf7336c70a8e7aa35f38ec6728284a35b38ec672817c9c5b339471d881499c7338c7168ceb10d546ae6718e2d19d60b5a719ce33173e2bba8d4c0630a9227f43b2909899bf361c46588091bad35de5cf8d769c13389c66f8e089c1b389c66f8e0c9c0f389c66f8e069c17389c66f8e0a9e9730047a551a797c620740cc882ca34b2f8c555857f1059468e5f186590cfe20b28d0cbe3145e20b282bcbe3053a20b26d3cda70cb2277c82b519f9b4e14bc82b4ddb9b4e188c82b4c07980e14c432f8ddaa33b301c1e6827b1bb5466e60388cb100e376a67bc98703e633dc37187c69d5f261c75781f29acf261c67b8d669ad3) (ReplayFast.packedGroup 6 0x34548e7533b960233246a883cf1e7237f41c88d1d1a913c0e50d8cc90abe1a5c7818fd6a6db36149b653399a7638f409e861b1db2356446e832104f23f929c2cd4b1e1a4d649c28e891d7242749c18f0d1d123ae49a98c7b0e16333475d93551a7634c46ab8c871d3231641229339048a3c347448eb917f24d4c63d870b199a3aec9aa8d3b06ae41f499d8e9116ca003c7588bcf17ca36c46b78d0118a62c9c7d58d81172a23b412791cd18ba0f146bc90f322ea0d440b19259238a088405884950e42433c61c91c0a67334048cb8e5b26ba3eec6ad8d81172a157c40b935b26ca41e46b487c516ca07dc73990dd1cd23b347e98eb126724dfc99c8ccd048a1c2c40b9079001e35bc74493651ad24d6c2af8b951b024d5469d937b06a245e46bc8fb3078a3abc62e8df51ba648629bdcdb117ca38e45ca8d811b122fe49aa8d3b237e2ef49b6937b18ba307c6128dd321aa393c8bc8df526e54dee71c93551a764db462e8dd31c9e37d47578fb302c643cc3e190faa6ff47346ba855113da4df49bf8af122624dec145833d21894dee69b8c7b199a1c2c83c937b0f894dfe6d88be5172a2fe48df91c1051634c48c0937f02d634dc770937922462ccc8c25385990e4da47ed8eb8a707439c8748c55232d4e068c08675230a33b46aa537fa302392c6d88be526f634dc8e29377267a39045f187b91f963502699cd3705e21eac78f8f351b8a3484699537d9a1a342469191cf0c414dee8c08ee126f2448c5999184a6f346041949184a6ef2f9492c8e1d230a4dd61949122a6733334122870b102e41e43e28f390abe388c2048eaf1bea0e6499c9218a6e73ecc7575371983e3094868536f8366394261ccc3923414db61e28d7921661b5c77a8f1f1b92445a9b5d19518aa48929b4cd4f213a465c7478c54a62737f498953678faa47029b2c817199a37f476a5363a38a4d863909116a6bf33346d28db11cfa3b6a9aed2411d2d4d6e12288171f5635c483c4d4b9e1a352a9acce9918b23c346ab935726b2396c5d18e891f1a3ae46ad8c51232d4d667868d5726ae321c747909d1fb63ae29abd2411f4d4d567499214a6a71d0421d8ed11ee2461c7cb8ebb1a76485475c8f0d1d113f6e7868e88986b01246f68dd31fb630d29a8c3211fcd4d3e70e8c5ea46f003491b534d9e324d2e46e8fe6a69316747f3534794d217c4803534591aa4d0e60d91f2a6830cf4860533f9cca3b1a72fc70b19ae37dc3b18e711cbe41ea99ecbcf02d6433411091c2a677335c3858fd31cbe41f299ccddd1a914cde6fc8fd31e7a3cda99ac919236548e660d92389cef335c7e6836f1ced4cce7ea82791c653e963908fa4a6633f2484f532f9b6e2fc424a91c4a5ff37c497f532d9b6e470a995cbf1016a4712994c9191ed217bc83c53279b72211c8e25325811e4062991ca9720314c866bc90c6a63f0f047bd531da3ea1f4298dc59f07ee3caa98cc1650bf63f2a98bd1f5068d4c565fd8c01051d36566ca8d9321994c4e48c8f6aa6233c1c007530f9b6646fa919c51f24654c364308d831f594c2e73091b4a61324647af53079ca23d62982c20f12723caa781cf031aa14c0e5f68db11db939be44b8c7d1cdd4b4e6e092d2a60337948fa52ff85523dea97ec78520f94b0676892c1213d4bee7b79078a5f335bc91152f7a0ca0f0297ad0530a2d4bce73491f0a5e323747f852ef982e1ae4974cdc125d14b6696c8e9ea58f2e649634d9f97322f9c5fc8af10d7230748608d9f1b2e433409291bea5db397c72152eba4b202c48df52e98f1e3a72973ca691e694b966b98fb0a5c746fc970ca4520c54b7e5c982b51ff14b767739032a5b737dc6a352d99f663b6a96bcbe925ab04d483152d38196305474e52d18b3e0fdc95052cf812206441c192a8a59b2f9c6d991c8a5973d3480e52c99a223f42963cd8310c24302962c6151ed94b0e4f68fc8a5833c642878ecea57f35ec9534e5d99960e0c10991bb1cba4a2295ecfc720b94aee6be92b9972e4a4295bc1d11f21347e68f91cea56b38ec2f290c11b063f22959c1471a892f5610792a0a2c3458451f4feb8fd640027f4cfe917aa3faa958cc171d654abe35c92aea03f084c80f4dc7896a371c74e52af9af62e6486052ad983a3a72955ce8d1742494a954cd331eb2309c72852a797322b5486052a597ce26c48e352a38bee0e7c950ce511ca54a7e60b8ffea53b3b7c208529b826a3fa26a6cf8d16ee2dec5be8d4ca533003491b5297a3323c5476052959caa3ada949cbf1092a3ffa948c5c321614a3e8fa8b6520f14a36841928ba2da23f2944c2b72361479e6db91e6a50f324464790dea50b35fc82d52839bfe46c2940c7f917d243344668fe6a4ff2d2c8145209991632246e55205a1d248146a94ea799ea3952785cba7175a3a346a74c5788124702629cc5318ae3c2c86f4e919d7235a46298c571e1637f448c8ed51ebe35746578e90a03f407c7538fcaa4fb427493e8c551cb643a48c88a93241149f68cb8f4121ce321c5498d4ea12f333c3618fde9fa31b0c8464f8992723e22619c287143643a47d351cd9df23e5c3a08d3b08763aec7688ecea0d33c7c848906909a20e048818e32a0d33c7c84884d120d149966b791eea4d73a346a752718bca0bec68d8ec69ef3465c7a08c871a9d35d66ba8f78a4f71d740d68a1b1bfa)) (q (ReplayFast.packedGroup 6 0x38f63ae8f249fa336149c84f5d98422a3c62e81f5222d42966658df905521d747bd925b9e7a393a67ccb8f151e31746c283c5272235e459292d721792ee66e88ccb1bf233746ec869719623c04915525da4ba3c3475893531aae3a6462c8bb9164e2e3c6288cf919924cec92d84ed1e823a2475c4cf9a45231f46e88e03164e2e3c6c48b7726aa47340bf8ebb1a7636f46ab8be918b233e462884ed1e823a2475c4cf9a4b633e499d877f0fe22c947c38dd91bfa1a5c885910d226232c479993890fa20f3c7808eaf21b639cc68789290eba393c8228c9d1aea2c5c6c28d5921e6389c85e81351d023b64671808104823b145f18e31227a0c9c7f14cf9964e2e3c62892d71e823a2475c4bb99ab64d746808cfca457345c68e90aca633344498c4e8182560ac48914ef3a38a302c9c05229a4524da292ed25d1d623c3475d935326aa34ec7798e8124562c9c5c78c5124b613b47a08e891d713bce7588f0d17d2495c7258ef3164e2e3c628925b09da4e72779d33b14361a5c6648d511e02332434b8dfd1e1a3aec74c8c5912520b144e290a718fa37445938b8f143635443e88ef31ce62ee469b8cf915e21fe463e8b8f1b1236f45f48e1b193a3fe48318e31148a23348df90cd1b2e2f8c8588e270fad33e68f88a8f270631725dccc7d143635447798dd1164e2e3c5dc93551a62286c6a88ea9066e380c63e8dd90fa2343c9c58ef31ba22c9c5c78be91c3632747fc87f100c244c48b893891d5e1d7467c84f7214933e63ae8d1d1e492ee68f892231c762a3c71c8c5d1b0a0f146bc90b50dae3c7c77a939aa4bb3c3474c8d5718b2356c9ae8d0119fb396c659d229232d48ae99d938d999232be50d93738d2e3542658ca1b1aa13a0675d8e9918b21f4478090e115a2374463e889723d94e767498f40a6773a246b453839b0a42761e290b0a73737248a04d0f9a1e342487150a5964e41148528e391c52401468d8e27078a317468b9054a70b352c786938527363a2475c909d27063c3499d939d1c564cec7e98b611f8a35bc005915522a63a940d28ccb1bf218a45c88ba317d2385475d8f0d26aa34ec6988d571d3231649a98e811c3e32c47e98b611ade37e43148e891d722e4475d93551a76355c74c8c51164e157c8cb8d811cb64dcc593839918ca3abc7278fb31ba6058c9c88c5ca6e74d749b981a508fe3f4c005915519963c9c9aa8d3b1bf22d847e28b27195e157c0b58fb31d5e34747924caf9a6e157c70f915b1d4a34c46579387271a1fc48978fb31d5e3474792538d9b022e445f48d3b1a623f9c7fc88dd1086206c76c938d1c821254390938108523ba468886c307263f7a657cb270abe4d5465787f1225e3ecc7578d1d1e4932be6c08b9117d234ec698938b1fce3fe446e884310363b649c68e41092a1c849c0938f1dd210a2658cdcb1f2632c4657922b19663abc67e8fb302d6058c8978d370fe249745dc881b19f24e5462e939121323d747188321072e3b647748d1116263f42740d33b1fa6002c7868e891d3231646b48c391a02372a9cecfd300163a6462c939d26aa47347e983c1223e2d847e28d6f0f7e4374005915b22b23b9c8aa8ea522a239a40d28ccb1bf218a47448b911d7634ec6988c8718b24d4c593855f08fe05fc7a38c391b1236047988e811fae393c99b8e3d1ad238e46ba8b170e6e37747928eaf1f6605ac0b1912f1a6e43cc3f887071c4e07d468f8b3318de46746868d231a4e473c6b191b8a33b3b848ce8e4b20264e028cecccb1dc219d48ce8e31273e447c6658e311fc24e6476c91b901563d8a9cfcfe11dc64e648c08ab11db146765c88bf917d23f9c7fc88dd119a206c76c8fa31aaa163c9cc8be32339347e79390a5025622bc67191b91a3e3b129cecd011b954e6e64393691fb63ae2809c81b067a404a7b1cf631dd14e669648cf120e94e5e5939098a72b374c127902ea727346c82a53879c5638c44998321072e460476c9387199634443618fdf070633c467a8d64a7230f14879538f9a220e4c7e5538da3ca058c8798ee10f864e029c5ce3112660c841cb91811db24b249c3cee91dc54d4646e9350a4bb418c7fc8e13149a0e5c33b8ed90d863ba299dcf0d17222e8c75d93551a763ac4234933b1d6211a45c88ba317d23c346ab8e9924ba2fa492b8eb11e1a3a2475c8d571d324e1c9ae8e5b1a02465a9c3ce891ad233242348be918b23eec6ad855f0d2e3a2c1e78f39270e4e2475783911bfa34746a4533ba39a2fa47868d571d3249746808e891ad233245808eb917d2355c74c8c59232e396c9ae8d5b0abe11fc34b926124e64cec46e8eaf20c63d249c4525da4b62c9c84c86150392418c92e9258a4b72fa492d8a450162418c93a925d9f3a0182659c39119654de65c88ba317d21fe49bc925d20c54e266d49200a70f36045c88be906a2152c7c38d7921e23eb47fc83c5187624cc8ec53799b0236245c88bf917d21fe486090b120c63fe461d83c50f862334499839723b243348d383e09e4b0e646a44cb3996632bc792537397d23aec69d8c591f76356c5c78f47027a3b6446e83211fce1dfc885910d1e664ce29bdd1c526ff1254390911720ad30e66288a1b1e753a468508cf51e5d34560b590b1238a389c7209034a4b72e3c6d88be9237e0d448bc8f8724b54df64f688af02224df467189dd1d8a) (ReplayFast.packedGroup 6 0x58c89791471a6e440488190ef14921d443388d3d20523d946108d9127524a3c6f58d0f1cd62f8c6898d1119ea3e7c7708ee924663ffc7fa894d1c6209aa9eac8a923994ebe99d869724254f4e9ab93d3275e3ac45c78be91afa4d4c63e8e031d764d5469d8d310bd24b5c3fc87f1164a018469b912f21e645b471393b31d5e0aa46f893d5193a326c42e93b118c631846968c6318ce4ebc7588d7d0bd22e3c96b806122da4ecc7578df105522c948798e270fe244bc3bf910d221204d45f48b731d764d5469d93531c56159c99d8db7238647147b29083057e390471c8a831796475c9db902d11e63ce468e8f249a5b47349c887c318ba4ee499d8d2d1bb20e641548ccb152e4ed42ba8f271dc24e02696cf9112ca35646968e65277625fc68b90549a5b127468e8f24a76335f49d98eaf1be20e648798ccb26aa4ec46f883990552389c6658ebb1b6e47147b290831c82269c71c8a831c2e47346ac88d3206e12f44798f1b224a3b7c88f8e812376417468d903f1a5a46da9d8d33b1bb2484c780922aa7ab35f49d98eaf1be20aa466592ff16c23f149ea8c631a3a3c929ead3b31d5e4f547138ccb26aa36dc9d591c51eca420c7578e41134e38e454192ff239a356400588d327614f56907933aa7a73d047448eb8a7a3416c80493cf9c2e38a48915271885e49c29e6cedb27970a1c6fb8ed4a7931a5c6ec8c7b199a15443358fdd16ca003c73a8e851cfa3a8c6f08d0f21453bde8e28c0d21f5463680c908315062e72851c5fb1a4234947cf8e512146394c8c68ef70f562bc4774810d23814f1e6fb8f6aa78b159c832933923994f0e8e692730ace497c90953c1971e2fa46c48163164a470c8e28843181e3f9c8bb9117219e2d6c82b53bf8036468a9decd171bdd4eee7328f08a76b399468793b51dc219d29dccdb7238a269c7b253b79c62163c67c53b59c722a5c8268e111aa94ece6d685bf21054ec67739036a75f2e3c7b08f411d123ae27b0c13513623d82697d1b70b0e34bc72153ad98fa375454791f4a75736dc7d985bf225e292484153a99c7234ec71d8a8f18ba24dc6ac8e3311a642447139032a74f41a46ac53a5932616fc94650698aa2234c7ee8f5d9702003a945cdb31f864a2c7b24cf9a0063b62946cdb3251a46fa684cbe71b66264c7e1835111fa45e48b691c52106406472089651c7240c44698d58a4bb31f466688bb20f21f1479c8d7d1a3a49747a08e891d713e7e67a8f2f214149766d989931f864e8c47e8eaf22da0e646a48e1721054e169c2925d1e1a4e8292ed385245a49746808f0d26a63e7c6658df91aae3aec74c8c5926aa48a467e8d3b1ba231f4398935726ba3eec6ad881711762ee4852928f20f24cec7578e3b112e118c54787c516ca003c0fb8a551b56317488e8e6d223e39cc6b78e691d9a45a46c28e4f205e3dec7e68f571c2e2bec6368e391c46229c7ec938b239a0f146844f9f9e1a4d4c7588d571d763a6462c9355245233f469d8dd118fa4d5c9ae8ccd06723eec6ad881711764d949479079267638ec547800f18ba35bc7cf9229151e31746c28db11c76355c67e924126aa2f9c67c8df51d5e102452a8fb31402058c8978f9d2202445487788fd271247043ea8bc1205234f46c88c251eba2e1478f88c120d13d765478c5d1b0a3d7485a4cf9951e31746c28e3b1ba2393c67c8e170eba3abc2048a551f6628048808f5d1a793f861668fe120f14e8e6d88be51f663e6c90053a1974246747448c551d72464472d4f6398f60d5c35a8d5ca73331ec16693871fc33dbc6fc800b1ef53d6672980231eb14e1e2a88d5ca5f74bec005538b8aa21cdc8428ffd1a223f7c51689dd1a1a338a84ac9ed05f63dfa918c5fd18da40c27cfcd851b62355c67e924124524d545f38dbd078a33e46fa8eaf081229547d98a0102c63e748809103222a43bc87988fd1dea3e7c9c48bc1205234f46c88c4124623caa67ccdb11ba2488c7278e391c2e1d74757840914aa34267d98a0102c6440487790291b223c7a916cf0d1966315491690e8996732cc873525da70a49748ce8f0d1742315472d91911d123ae292ed3851a023c3492e93531aae332c6fc8be91d763a6462c935519fa48a469d924126ba374463e87311f76356c5c78bb9267634249148bb926762e3c3988dd126aa34ec6658df917d233e47448eb91e822f1c5e28bc1212a2ee499d8b8f0e6231f46e893551a62332c6fc8be923ea225c5478c5d1b0a0f149c890b102c62c9469b8fb317863abc19082a907323b647bd82b100163a948aa915b1e4e4e1c9c55095833e1efc7bd82a91d5e3ecc52a8dab1402058c89791012206443c3f88d3d20522f0c6108d8f272243cc62e8d7707fa1a8c84a8d59032a2bec8234cf9971e48a463e8d5719fa49049aa8ccb19f247d43df8f7b05523abc7d98a01225e44543f892d69a1347340bf90a51d5e3ecc52a8dab1402058c8979101222a1fc496b8bc517822f0c69e90291c62363c8798e271eba47d4829819f0f7e20ec2d787b70596393c8178f7b1eae1f5c7628afb18d231b447688a71a12338c7ec9084a2df304461f833d0f12477c8b791a0a6f311a457887f917222e945f4937924a14e7e6319046a0272e445f490631ff223344998d639b0236245fc90f11f5a4e447d18d27987e47628cecba11e1a4e7268fc9332535)))) (q (q (q (ReplayFast.packedGroup 6 0x2e9c6d18417034a332423f8ba71a762e943bf910b221a3ccc9df88e91e9a483c9e283c0a77f35ec5ca8b2521e6389c3788fad1c762fa45fc8d89174a1dfc8858f3300c245b43f89137220a1a5c6648d0916e62e845d38e19277e0cf40658c5d22e2167446e88cd278644f471589330f862a5c8d18f91173a38dc89d800b0f7e2d847808e651f8a453474d8d1b20ba3b1c0b4908ea27746ec7258bd71c823a6c3e883cf1d52399479c87b31a3641747638a05211d45c68a180a500c245c48b68be91b122c9487587f1227644e489b877f221e441c88290fd16e644cc49987c3152e3e445ce91771846308461691bd23a243fc5e983271ac600e44ea900b200240926b1d01b2126409c0dc8eb2a1ff450c052806122e21dfc87f8b250fe244f410591a310da0b648058039203544ce886869719924f0c8ef8ab1180644ca9dfd0f31a6e34c49df86971992159c90983cf1d7e448c79383291dc235aa9dfd1cd0f863aac33a8cf11aa9368e7fc8da31a6e105c34b8cc911d234c467d8cf51a3234747cf8ee120c235ac162878912663c0477491cd0bf63a6a6d1d2ff16c23f1468c905ca0d73c347448c591f7634246b48be90de22e546c48b731ab64e8475d8ba71a7635ec5fc906b0d2e332423f81a51bee368c6508c63241941ae758925720d6418c7fc8a45119a4c3c1a8854b17be35e47d68c11187e4efa991cc3f234e0f848ec51339e562254899506b8fe23dac89893889b471a5c6648be90de22e546c48d7b17f22e9c6d188dd119a4f0c8358b951af62c9403093231ac541ae7fc90131266211480c83fd115242d46bc913d07c2349c8634da39b461a5c6648be90de22e546c48d7b174a2fe45d390630efe1fc45928061221644347d690f322da3ccc8419019150645848b980cb017e2a5c11a8f2b22664f0a6d1c69719922fa43788b9516e635ec5d08ba71ed6418c46e93c3202621143ff918ca64745b4991513382ae3f8a8b9cd8922c225cc8b990f121d644cc8ec8c3d1876368c375906b0f8645da835d1df20d6303c8155161983e30946d14d0b9a163434793916116f134265f486f1172a36246bd8bf91b6e34247d98163225e43ac7d690f30fe229248319013203223344b9925d1f4534266db8be90de22e545b98d7b17423dac83188432386280489791051492463292ecc1123bd3dae6bd8ba10efe0184882916d23194f4e7868d0127a549565f28db724a949fe6d683bf24fd4c0644b84b126013f6e7ed9212a75f46d47edc33523614c066ae8f5f26022d928f5cc5f1a9202e48f553d3a7a6321c6a791971fb63ae29e9cd57270a3a6462c922919fa4d747dd8d5b27a6316474c8d5719fa4d746ad8fbb26a648a49aa8ebb275e316474c8d5719fa4d746ad88bb199a3eec6be93532452380c7b58c591d32355c67e935d1ab622ec6668fbb26a648a49aa8ebb24ba19ac8e68d091c36327464d84b110ee4bf45f38db31afa34ec69893531f8626c49458af102ba0d449468e39152e22a469b910d22f22f245e58c5d24b2471499782bf1c821c8427f87952702400c2148ed91dd234443618fdf0c4e399478452fd9e823a2475c4d099afa48a49aa8d3b1a122f9c6d98ccd18fa264c7e189b1251605741a8928d115244348bc8bc91796317492c91c51baa2a3c15f84ff0f2a47d48018b6525fa3b62684cf411d123ae292ed35318fa4d5475d925d1c3612c49d18eaf073234245f38db3117633346be8d3b1a623f0c4d8928b15e205741a8928d150634dc88691791c2e2f245e58d5924b2471415f9069239a2a5c997872109fe1e549c0900308523b647748abd1eba39ea684cf411d123ae292ecebb24ba4d4c63e8ccd117641e40078eef1afa3aec9aa85511a123d047448eb8a4bb4d548e688bb199a35f49a98c7d1a7649746f2928f151e3174454928b1e823a2475c525da6aa47349a98c7d199a22ec83c800f1afa4d5492e93d507de388c5f38db31a76264c7e1928d02ba0d4447e8e1717922f2c4b2910d22f245b45c08d5924b2471480c8e29157a0afc27f8cf8a7ab3d047448eb89ed74cec34b82871ed6326c9ea8dd917ce33344d893a51d5e37cc73e8f0124554f567a08e891d713dae5f38c7d1ed637cc7578409274a3d047448eb8a75f3ac49d782870cd6319c631933b239a4f546db8c7d019222ec6668d7d26aa34ec8818db7019233346be8c7d1a7629547d98fb50b7e22e45008f65220238e445483f11a7a31746ac8e47275a2d943df86fd0b5e41f481e83570f0a34ba881ceaf055237c497f800b0f7e2d847348f6f275a3f1483e8c5d1e4a38c43c288a9078a377476c8f6523e2124434f88451c76440c8bd90ef200a3bd499953d59e823a2475c53afa452032462c8e991aae33f49ae8d5b117633347dd935318fa3aec83c800f1cea4ebc9aa9229019231f466688bb20f207dc73492ff1d5e35f46ab8cfd24823ecc5009115199a032463e88bb20f207dc73492ff1d5e3ecc8978a491b6e4d5469d8b65275a31749d58f6527aa15446db8c7d199a22ec0649079001e3bbc5b29355178a2f047358de51be247d47578a551f6628040b1912f2202440c8778a491a7a40a47b28c211b224ea2735c0fb17822f142a88e2b1b6e2f9463e8ccd1176032483c81f71cd2003c7778b651c2a380c9aa8d311ef6351c1548e4b1d5e29547d9816b1402) (ReplayFast.packedGroup 6 0x3fe48318d930f860e5c46690cd22ee468261ecf971f322ebc7214eeb8e8210ec7688ed30cc24e1484f8f971f324d4c7758d3b242a3c5475c8c3d1be23a7c9178e42987b10ec7688ed30cc23c5490a8edb1d72427c7cb8f99187a3a849178e42987b10ec7688ed30cc23c547608c3d1c3636dc5f28ccb1afa2dd484f8f7b0f7e480c9b68c8724a64d5c5c791a30ff205ac85891c3238a210c1088fe6a3473e5c7cc8baf1c85480e665843b1da23b4c3308f151d8230f470d8f7b00163b9c3df8db71f1630c46158bfb17fe35f45ba909f1f2e3e647679203190e4a1c9299357143e38dc8d152039996386c7bd800b1dce1efc6db843b1da23b4c3308f151d823e2c6188c2b17f62ffc6be8f971f3235146449209275a480c7e48a1f27824baa933cf5b1b7a36cc5f3926716ea32346498d4f1e2a3b049298e8d26ae2e3c7b052679a762eb46188f151d82482c9ab866f171e499c80c9083150644148318a45119a4c3c0ae83511af22f7c6089116a20b2f9c3bf87f1220a44c49008b9ca1fb2f9c971c7f915e24b8a933cbe714921a7c8988f8725c544ee6488be9027a44ec2f29266a20f37dc6658c91191e06949ae8f7b1ab63cbe00586971e023f6a850c69708fe06945f48df719963e5c7cc90a10ace3f6c1e78e751d7e2d847938f7b19423a049ba8f1911ba418c3fc8baf1e5d443e4998ff9202e450c052508f878a3f3c8a6d14900dd4e466fb8ccb1afa2dd470c8f970e8210ec69d8c8d1926325464b8ce519d2357c6a78eb91e2a3b049298e8d26ae4d748358b8f0bd2356c592806121e61a5c8b68e2727663a7c75092cb1cea3f1478392131fb6318c8e68f252722377c6ee90551f9144ee718892f2699482e9058e5aa6db2fec7688d4519124eb49018fc9171e22a49b64e37971e2f940b590b12782471460791df228220128d1d09f1f2e3e645d78e42a2e308bc30d9064a78b38e4732909f1f2e10ec8c58d1b126e3f246cec5e51d954f065c78be502d60bc485891c3238a389c0fa82211c8243ec9c093c1140636747bf8e3920214bae7cc8baf1c8530f684f8f971f322eb46188da3264533be44b885d1e9a37549794da39b6e2f946be8d8916ee2dcc136816b210640648e28fb315062e7450587ff228247ec77b8c0f21f22f648585323975e390a97bc8e925ee3d32721ccfb1f3d3bae6658d7d16ea386484f8f9708763b446468c93192a325c6738ce91abe353c75c8f151d823b6c746925317ca36dc9ae93571ab641ac5c785e90fe22c9403093ab225e43cc8b68e9f1d424ee47b290831be23b3c71c8a831c2e4b2c8c58eeb207d398e9aa8d3b1d26357a840c287117631ec6668e7d1daa39d400789bb1fba0d5c8404d599c364062965c9bb16c24b2a835cbe9171e04d42f49062a5ab2fa45c792d4a5974b2c7bd53d3983e309487c5385a70a4f4c680906aa1e331ec2a8876326163f746f28de716ca3994826530b98f615443b1930b1fb94a365f38db3251a420c0588a49225e470a9d3cdad077e420a9dfd255225e1fc45f292c4a2431fe413690b127433fe41fe90189b9b37349094fdb9bee3f6a835d3531e1a3a2475c91971cb62e9474c935d20d64d5c63d8ccd274231646ad847f1f7635ec5d38ebb22421a5c14393c71d622a4c9df8be7050e1a5c63d8ccd0aa23f740078e751cfa37cc7578409251a385c5af93a6a77f47349df8eaf082e333475783911be639f41e78f391a3a3c92890cf0d1d123ae48cb8e5b174a3a649ae906b26ae4e8462c8d5b08fe3eec5ca8d7b174e4d4c6b48be51b6e44847868e891ad236dc75c91971cb62e9474c935d20d64d5c62c8fbb172a356c9d08ebb174e34ec6988d7b26a643c40448d591f6605ac0b1912f1a6e43cc5248e271cc6051c0d28cdd18f6333423f85510cd641f43e28b65001e07dc7778e691ce2390c6f18d0f1dc24c8c70b8c6d1b46416a991ce73223a11fc62c906526ea35ac09e821d24cd398e8e693910f8631747318e17045e4c8c82d4e639a6e051c0d28c7b199a11fc7318c7b199a11fc0058f6f22aa41e483e8c6506ae3c9c77093809cc739c47218de51bce398c1ab85e520fa1f145b290651cca046c8264e639a6e398c6778cf31caa3552731cee1270135660a381a5199a3abc20b8df125fe2d847e28d1d1e4943c60a38e891ad236dc666847f172a35ec5d3935321e2051c0d28ccd082e37c497f8b611f8a347479250f19d5e3ecc5008163225e43c47d690f31492389c841901916be38e44b98d591cc647343e18a9723b230a488b51219d622a4c9d18eaf0722105c1cc9121239a3ccc9c88c3d152e498c524912f22624baa9dfcd7b17ce2a4c6d98b951b122fe49c483510a9623f46bc91610f8643ea9e3c147278d3cce5f281630a964baa61ecb951b122e8c5fc90f11f5a47646148c3d264347dc87c512198f633342a8866b1fba1f145b28ebf223a44849ba8e811ce63c9c6719321196e344433b8d251d694c865ca89dd0c42389c71d9320a6470fc46ac4da39c7240ca9bacb3326e9398e63d85510cd6234c83e8e63206541ae78693a118b2356c23f8fbb172a36247448ebb174e34ec6bd8bf90de22fa46848d6919921a5c8358da51b6636b46dd8eb11d5e105c6d187f9218242c48318ff911ba23349e190cd12660e5c1e287c32645368e20b81a50d2e33245f486f1172a)) (q (ReplayFast.packedGroup 6 0x3b4c330535da6ba2df474b5207a40e3b0478a8ed30cc1499e9c2909f1f2e499c5d38d291a754f266668661185630bc90a8f151d723b0476d93910d2e22ec9858da51bee4f247ad53c79cb64f1c5d38ba11e2a34ec7608c931d193a465f291c4a64f2f949934d07a2363ce4891905d1a0e3382933d35324ce31ec666874108763b4476986611afa2dd49c2909f1f2e398c7cc93c71d22386c6948d3b1f16485478a8eb91d824e4462688bb277a10ec7688ed30cc23c5470d8c7b213e3e5c7cc93cb26ee48bc721537788763b447698661242a31ec45d8eb9199a3a7c7508df125fe002c5b08f6f1f8a41e46318d1d1e494ef67ad8dbd1b662f9c0c193bd117610ec7688ed30cc23c5476092151f1631ec666909f1f2e3e6471c937707e211bc454918b1f9230145f38db31b7a35f46c48b77233e3ecc0b59322a33f30c4615919f02d64c8a602cedb0d2e0a1c76a90791bca1f145b28e65275a3c2c117912309263c242f28d6aa6ef38e45f38db31176485475c843b1da23b4c3308f15185e30ac63d8ccd213e3e5c7cc8ecf0aa219ac9e4907d1db61f145b2800f1dde4ddc46990311c8247140b59322a6ef10ec7688ecf1c723e2c84f8f971f32462c9e2893723023f2499182fb02d640cc6369376a77b4ef46d988bb242a3ae421d8ed11da6198478a8c2f185631ec6668d7d1f2e3e642a8866b279241f476d87c516ca301490a8eb91f2e3e647028e9f1f6605ac9914c05a31630147d98b5f225e292482d4c059cca3c5476092151d723e2c7cb8f991d3e30147cf816b26453e7e5f38db3238a3e2c5fd8bff19e233ec67a8f9f230a2ebc75e82f1181e3f52602cfc9275a49c47859181082e4c8c0b59376a77b3b3c9de8f971f3205ac5d78e42a77b4ef46188c2b1b122ddc7d99327238a467c3908fcf180a1b5a9decedb1bb21a5c1438ed520f237846f987c516ca003c6878e9f223a39cc73a8ea31c824ef46be83c51f9e1b5c037917b228a4f429decfc9277a38c4991826d01c6416c9e7900aa77b4ef413680e320b6385c5af9123231638a46828abd2012338c7138ec50bca35aa9decbaf1c853a469a992670e8210ec7688ed30cc235f49c2909f1f2e398c7cc8e911eb64ef49318be71b6636f46be8d8916ee2dd470c8c8d1926325464b8d5f1a9e4d7475c8f151ab63b047468fc313620d442a588fd274a45e49e991ff1d3e43e477b9080a4c734ec9318b751e2a3b049c892151d7230c45d68be71f2e3e6421d83f11152462c7e491a117ce36cc6de8d7d1b122ddc5b993a31e664a348fb8b9d21f2480c50551a19db646846ec92151d722f9c6d98ccd1c0637549918af124023a7c6f98e7d1e0248aa8d0cf0b234208bc34b8ccd1be60e4473e83cf1e7234746a451a19d3e4e245789322a4c7498c1368baf1c854ef63a0843b1da23b4c9c2909f1f2e398c7488f5b17ce36cc6de92670cc235f46c48b7716ea3e649a98ecf1a5234ec6158c2f1862485478a8eb91d824e449e48edb27463ccc9de866b117631ec66693a3251a3a7c70b8a83073241a48c553bda3ee498c87c92031491381645d8ccd073244ea8cfd1c50e42301488b919f1c0a434a89dc66b18f6273c8345361986208fc9b0852aa79733349e553c7a79a34ec5d68f151d82482a9e6cc8d1d86494a840cedb1be64202901d12f1ded4f262a88ccd117631ec3358fdd001e39d45f393c91cfa10246f98e9e9d234d4c9338c7b199a1d0421d8ed11da619845ba9385213e3a4461892151e2a3b049c888bb24063e5c7cc8bad186210ec7688ed30cc23c5490a8ccd0aa222ec63d866b1fba003c73a8eeb1db6368c5d78e42a4073b3c90188bb1d8248546188bad18f633347cb8f99087622a47e493cd242a30c45d68c7b01923754547928f050e3b6c6d19322a79b3c2c0a393231b464f32901d2031db637dc34b82871daa4f1c0648d449d234e1484f8f971a5234ea901cd7d17ca36dc80c849114924d86897936123894e4661e8f0b1922323c9c84c3d991632249c8d35d1ab53bae34b8fdaa77335f43f88b2500c244bc879916d2771499e9339385213e3e5c5d38d291a75404e34f88451f0e404a933c74108763b4476986611afa36245ba8b73270a427c7cb8e6324ce1d0421d8ed11da619846be8b75270a427c9a98ccb1dd637646fb9391175a3c54760920b26ae2e3c61e8e1b143e480c7c58df71bb2332c66e8d7d16ea3e5c7cc8ed1220e35146458c8918fa4d746ad86971fb61f4473a93ad1a1e2d847e48f7b0b32438c6898e91175e33d485881f5230a3af2901cecf240633746be8c7d227642c41e28fc91baa2a3c8f78d1d277944ee7cb8f99175e390a901cf0b1922323c0d2935d1ef6356c00583c108fe1a5c8a88f0122aa45649098f2718c6419490187f92162389c3e183c51f9244ec7c58f9727023e62901cf971f322ebc7214c3d971e2fa421d8ed11da6198478a8ec1186230ac6be8d8916ea427c61e8b8f17d230c46158ed11afa36245ba909f191632249ae8d5b24061a5c5c78be9199635f42b38fdb079e3aa425e91a10ff209b48588ff920c6389c71888dd1e3204ac74090331c2e38e47c851a19f2e3e645d78e42a4073b3c90187f9224242c47fc90631b261f0c1cb88cd219a45dc8d05203a13e3e5c7cc8baf1c8530f67858c91191e4d746ad90a11d9e30f43fc91212162) (ReplayFast.packedGroup 6 0x2f5c60a8c13086a3c72702cdab1c09302e19c82451a894e661b78ccd1d424e62737cdd11cdd3af66de8b8f17d205ac6d8933d238a46146058ebc9e873d0c8dd4e0594aa3e529c2cd2927093cce276846924d5499e44e881b21ed4d465f49350a69b2fa4718858f2699481e3f8912f164a36248e191c5044245046058c0f227a366c8795385a70a427c7cb874108763b4469d9267240d47ae74f8ea122323ce48f5528591524a127e3cfc71a914ace06492b29fb340645419082a43b332c6fc8e9f1d424bfc9c8cb611ade3f148238ddd1c7949be5f48163164a49ba9a9cc032701499e9c2909f1f2e1d0421d8ed11da619849e392671cc64d4c69d8b7508763b4476986611e2a3b049c8921d242a3ae45d68ba7213e3e5c7ec8b7508763b4476986611e2a3b049c8921d242a30c46158bfb17fa427c7cb8f9917d22e3c7998e05171e2fa421d8ed11da6198478a8ec1243a485471c8c051eb643f470d8d05274a10ec7688f151d82487471c8d051b7a2e3c5f492151f2e3e6450d8edb26f64c8a87ec43b1da22fa45c78f971f324c8c3fc90fd1ff2365c8044e059c0a4204499910f0ad63d6c9bb8edb23421fe40b58fe7108623348e191e526fe3652840ced11da6198478a8ec1243a2e3c8408fc9049e3e2c7cb8f992646423c6cb90b10f864e02847cf971f323b4476986611e2a3b0490e93231ba62e3c90a908f171e2fa47688ed30cc23c54760921d175a2e9c7cb8f9926c24c8c87e937b1b7a41ba847d0fd1db6386c6fe8cc914361a5c8da92790fa2157c9d68d449c0b2e3c5f4843b1da23b4c3308c051eb638146de8b8f17d23c5490a8f971f32286c76d8db126f64c8a702ce05242a3ae478a8da51b2e36c46d4908f1db63a7c7e48cc90d2e46d43ae8dd323fd381621d8ed11da619845f48b8f180a3d6c78a92151f2e3e647028e1b274938165c790fd26453cce5c78b7508763b4476986611e2a3b049c8921d1f1619d484f8f971f323b3c7998e1b1c0a386c0bf92151d7210ec7688ed30cc23c5471c917b1eb615ac71b843b1da23b4c3308f15242a3ae47cb8f9927a237f46fa8e9f245e390a9e8ce3908764f447cb8f99175e390a702ce051c363c54760921d02fe2e3c5fd8bff1f2e3e647128df922f623b44f68fc91b0a4f3c1c78f9f1b3240441788baf1c853e7e5c7921517f62ff47cf8ccb17d21fe40b58a791fce40544218e4b2386351c7978eda9f3f3e5c7cc8baf1c854f3e6c28f8b0cea2eb45d3906f02824f3c6bc4e059eb615ac70288ed13da3f249918d85279e42c2702ced11da6198478a92151d723e5c7cc8d051c0a37f46fa8e9f245e390a702cf971f324f445d78e429e672dd47688ed30cc23c5476093911f2e3e647998e3913da3f247028d8517f62ffc6cc901105e24c8a702cb8f1da243f47cb8f99175e390a799cb751da23b4c3308f151d824e440bf8b8f17d2485479987f921fa3fe48318da51b2e38c446e90b11e32389c0959033097a3aa478d8ec91c0a3d6c6d88f9e9e673e5c7cc8baf1c853f669ab8ccd18f6205c45d8fd91e6610ec7688ed30cc23c547608fd916ea4e4445d881718f6333490a8eb91f2e3e649e485511fba1f145b2800f1ce643746b78e75251a38e447689ed1f9236147e78f571eb64d7c7cd8b809f9f3e2c5fd8bff26460bc48088dc927013cce83c93651d9e1f140078edb1e7235bc73a8be5251a38e47998ccd18f641e40fb8e6916ca485475c8ed11fc23f4c7508d451f664eb40b18fc921de3f3a799cf5b26be4d847998fa91f363a7c6fa875d1c9e37746e88e3d07223c2a799d2151d723ccc9d190ef1d3e3f3c6fa875d26f94d9e204936724014df67e48dd31c9d2e0674f8df517013e6e9d187d51f352e064768d6f223a31343ae83991d02393c5c08dd126f93e6e5f284091f663e6c8e04fd9867209147854f57962e23b440b8ccd117631ec2a88fdd03ee45a47668e69001e35bc5b28e730f8a447c736911d1ede31346fc82cd273239dc7e98f57114e35147ec8dd123da393c2318c6d27154a3640b92151d7219847cc843b1da23eac6a28339244637d474f8fb302d646865d78e42a103361484751ff9e0224a482253a5a74a36f45c78be91f2e3e649bd9322a74b3b6c6fe8cc90d2e46d47818f011a8a24a491152639a36412a9bdcc31185605ac9bd933ca0130ff485853639c723e5c21d839d0be2462c7e48afb1ba64112602cf151d8248545fd8bff180a45ec50d8c631db64d8c6028df91ba6411c0cf838d275a39a47e98f0aa6c73f241e28d8526c635e46cc86d721214d8e61883c51fa23614859816326c5341690a8eb91e2a38da9e7c1f519e2355271bcdb11b523b6c74f8f030eba35146e89278a7a336f40bf8b8f17d23b0490a8f8b186230ac5fd8bff1f2e3e640b593d102fe3e5c7cc8c7d24464be44948a8f1e023b9c7e48d851c6e3e7a9e8cf0b0abe3c0c7eb8edb1252067c99e8ee71cca3bcc9388e371b0a3f228a2cc7d112e4be28bdd2151d723c547cb8f991da2467c6a28dd11772429474f922f1c853e7e76d8cc90d2e46d2702cc051fa6488c6a2519f8abe3f4c79e8fd6a5f3374497c91ee980b1cc43148f0aa1fb2fa476986611e2a48543fc816b21fa418c7ad884323863b6c9bbcc39177235129dec74108763b449038d3b192a325c7dd935d278e3b4c33053cda79a))) (q (q (ReplayFast.packedGroup 6 0x4d747dd8cb31e1a3aec5ba93571ab63e2c9c292671d624d5469d8f45267637f450d8697199246d47808929221e47347cf85c3172e1fc4592913121e6365c8768e589f3f4f447a08e891d7137a65208ff0a4333e9488b4e879b7a1dfc3f88b2522624f4c76e8f2a9f4b170c5cb8c1b1f494bd663e8dd1151e4bd4743539d979a4e72887cbe92452374488793d11e823a2475c510f9c561fc459291311fa231746ba8f37208a386c3ae93891d5d3f465cb800d1b0a43ca7a2cf491e823a2475c4d9f82fe3a0451a8e4ea6972fa4090934aa4cf48a46658df91ba2380c93392290e622fa46e893551a762e5c6cf8f45239a170c7e8937f1e823a2475c4d9fa4521cc46658df926aa367c75782a925fe2d847e28d1d1c79499e99d8dd914361a5c8da8f0124553f466658df917d234c45bb8b750fe22c948978fd121e63ecc62e8d971d5e47143ae92ff0e422d846b7904724ce093c9c04f45a4521cc46fc8be91ba24d545cb8b7716ea38ac0bf90a51d5e36ac52a8fb3140244bc88091150fe222e45e08bc3205238c40908d8f24e642d4713800d18ba35d479b8f452065367e5bb8b751f66280489791150fe24b529b8cad111da45129e8c4ed25a943b65f489b109da46fa7a4cdb117d226c427691bf1e924b527b0cf0d19f932ce7868cb316ea4ddc9ab8f611de24e127b0cf611d723c347444f6198b23a649bb935d1ab63aec78693551a7635f49c28b971f163d049b4906b0bd23d847018b2500c23ac4879916d1996170c00693b3239a31747578dd51be243b499d8dd91dd63c0491551a18b8635e2885cf01245544de68d9054a2732fa47fc90630776210c8678f9d238543b66f882a91a762e5c6be906b164a43cc0068c5d1baa170c1ed8ccb00c245b487687f1227244dc897877f221a442c88481350bd22fa46988b731b6e470c8e28f651fb2420c15f8e3923ae2f2c8d08b971482023c80190231e96305c800849f051d46869c080f51e9a4eec3df53779e1a33f278ecee71efd3e2e7c58d291a763e5c84f8f1d26ee3c347448eb9232e34947c58d291a763e5c84f8c591d32396c9ae8d5b1f76321c7868e891d724da46ab93851d5646849e89357245e3ac45f38817199a09142af8eab05e2220426b8af10ea611fc6438e891d724da46c08d8917f2355c7c58d291a763e5c84f93711b122e647558bf9102e3334122855f05e211fc6c08c871f1634a469d8db12102367c5de910f1c964a448e692191bca37ac6f48dd318ba00347cf8cc525de3aac26b8e31099a48d48048c171a463502977d07b001e399c6b78fab1e6230d49774f9fa6b61cdc7cf52199d5636c40b592191bea3ecc7575219902e09142af8e4f243224a47c48f6f279d443e7558af11d2a47047288125221e3b926cfceab15e24c0c6cf8f82a6e335a46fe927b0d2e3c0c93c8e7d1d5e498471c8dd31cea10249c48da91c52317400791c1177a4dc40068f1f1e6a41ec6c88dc91dca38c47289211188a31046218fb71086400c8bb853f1dd946867558af1190e3e2c6948d3b1f2e427c7868e891d724da462c8e991cb64d747dd8d5b270a355c5da90e7257647348bd9357199a46847558af11c36051c9578eb11b662f9c76e8f82a34338dc6b491071d6236cc5f3927d255e3b747c153779a4a4ddc6668f8b1a5234ec7cb909f1d5605ac3a98af1233a46847868cfd1aae3a249148eb91c0630f463c83391e8222ec40b936520f24cec5b2800f17ca35bc8478eb1136236c48e091bf17824d846f18e011bea343c75790fd14aa381469e850d18824c1a7cfc817048a4d6c83c8e391aea2d946998d0f1dc14f3e266907a9f13330465e90811f12348c804522f902e09142af93851bf23f4c5b08d6f1c9e374c91b8c5ca373473458b844723714f466c0938517323e5c84f8be9246e42c49488c5d239a05fc8378e1b08d24cdc758506f8ff22e648374e3782d6321c7868e891d724da46c08d8917f22ed45f28db71f664dc48e18eaf1b46387420b839115263ac497f8df116c23f1468c905ca2f71fe46c08b990de22fa4858906fa182257c7fc53619ba2393c3ae8fb31d5d423e6e890a51f663aba8d0caf102d64ddc6668f8b1a5234ec7cb909f1d3231649c2919d245a3c3467e8d571d1248a49ae8eb9187a31e47dd8f4111764aec7e191cd1d6219ac06493cb20f24cec0fb8fb31cd24bfc75753779d564ddc7c58d291a763e5c84f919d1e1a33f46ab922926ae380c6e88c3d23424cec6ec8dfd0d2e33247458f0124554dfe5c982b5178546867c58d291a763e5c84f919d1e1a3a2475c8f4117d24e145c98c591d3233f49ae8fbb1aae48a461e8dd102d61fe45e192d51f660ad470d84ed1d5e4734758817f21494dde75587f91f1634a469d8f97213e3a6462c922d1e1a33f46ab8e8926ba4d5c75c8fbb20d63d02887cc1d21994e966fa93a4a5df38e439b8f1f1b8a4aa27c4d0811d5635047c48ee51a2e348468e92ef255238047278f1307193e267558af11ca23e2474a508199f643f2804d00919f63502804c20f1f12394a991c339102e37448f691f51ede067c83f8c6998d2393a9bdc02325414e963ae8e4e9a0b2d947328d1b20a943f63d58ee09e3b3bc49c2cd01270934d65f58d3512f24b442c98f1ca6932fa47ff8bd717ba4d227a1cf43211930165f48d3512f21e249688f1d9ffe) (ReplayFast.packedGroup 6 0x4f2676d8bc12792102474f4fe39d723c549e592fb1db63ecc74f5361999a31e475c86611e2a2204578816b1c3603247ad8db317ce4c3c90080b1148a06c474f8c451db62f049b08e31088e3f8c78c4feb982e2fac7f54e0f8c6a383c8254f899cc63c3484f874108763b447698661278e2dd43fc93571f12423c7318f0d213e2dd43a0843b1da23b4c33093c7192a3e649c28b971f16323469d8bad186248549108d7d25764a647678fc921620f6c5f4866115e21fe49708dd51d723c547018ccb1d763b6c6ec8eeb1bee3c0491552e19eb619bc970930ea11f353c78a8ec1248a41ac7464ebb999635f48588e2717d205ac3fc8db71f664cb46d191c51d3e210c70d8a1f1c824bfc7f39381001638c42178f1c9e5f3e5c84f93851e1a46749aa922918b23a649bb935d1ab63cbc9168ebb211e3ac419c881718f234c47c58ccd11764d9483c935326753b965cb90b11cef0f6c9c0508f99ae423c73b91cc9d773e5c84f919d26ee2dd49ab8f0d24523cbc916935518b23a649ae8d5b270a32cc3fc8f8b17d23aec7588ee517d22e5c3fc8e1b21221fe45cb8e1b25e23b645788be927123abc9ce933b035a1d7493350919dee4732772cee5239a4dfc7a08e891d713b96578816b0ff22fa46e88ee517d22e5c92c8fb32696387475790911db13b9699d92790eba3abc9c484ed1d263d0277bc2b51ff1499e0bf8cc91d020f3c65852f197d20484978539d9b62418c9ce91be9d773e5c84f8ebb24cd3cbe7cb909f26ee3c346598b751e5e4d5c5788ef7233a3c349aa938519664aec8e68c591d324ddc9ae8d5b24523edc99d8ee51e693bde77b8eb0a79337643358ccd117641e45b2800f1cea1a5c9218d0f21463a8a797cf97213e3c343fc906b1e823a2475c4cb399664ef47cb909f18b23a647b09011a6ba3eea7cfcb970b864c1a659ccb31f3e2e9c6948d3a9f3f32cc7cb909f23393e767ce916d22d62dcc6db8f9ea41b333414386971bee4832949cc17107a4a4a983d2ef1f6532ce659909f1f2e4c1c659909f1f2e3e645d78e42a60f34a469d539b801a4e6a87ec2870cd63b6c8a38ecea64722ec6668ef118f2427c9478dd51f92492c9cd51478b8635f45cb8be5243242ca64bd21722921f6a64ac74108763b4461e8d451a76325464b9305a6ba356a8d0cd7d172e4682990c35122f23ecc9904e599afa2e5c248869f1cb235e28d6cbaf1c8531166d98bed238532ce6598c591d323d849ae8d5b188a3c349aa91ad188a3c349148cb318b23a647b0935d1ab63aec9aa8d3b1a6e3e2c9c29305228e4cea8d6d1cd199a3c349148ebb26aa34ec6988f8b270a423c758833918f2205c45d907926ca4d4c99d508f8b860ce463c8817172e22ec7f090791c46003c6b7908f27964cea847cdf91ba2393c70b93a51d5e423c5008163220243cc52a8dab1b1e40a273bc33918f2205c6fc8e771bf2374419c8c79102e154406e88bb20f24a3c5b2800f03ee43746b78e691e6e3f3469591ac9cef39dc87d93231a562d9400790dd1ade488c79b88ed1de246b2982c33918f24d928a3cdd1067231e440b8d311e1a451c7158cd71bf20ce463c881711764bec83c8eaf001e3ecc6b7816324463f446ba51479d624d4c6668817228e43ea932cdd1186a225c93253539b6237445b2800f23ea35bc9d28eaf1f663e6c0b18fd118ba03d47c151479b62205c69880dd117641e40078d6f274a3abc7d98f9b1402451c8c0935322ee19c49828ee29ea71c6c7a94de38d2a3ffa9b0ce75001e4abe45d8fdc9f0733d46b5517799e635aa982cbe71c6213342238ee91db2305c9828fea9f6f31e406493ca988b48b46228ebb1e1a316474c8f6126ba356c9c28cb31f163edc9148c791c3645dc9148c791afa4d5469d8d31172e2ddc5ba8be51b6e3b948e685c31f4a43cc8ba8845217e386c07d8f65270238e44548f82a2ef4f2c99d4fb79d62264c93e8e891d7143ee45d907a978306b46f993ae9dcb3b943358db718f2386c6be8b97178a2f0497d8eaf1f6629545008163220243cc81483db184a43ea622cd7d1d763c349aa8d3b1a62316474c8f6126ba356c9c28b9719663e2c9148c791e6a47342e190f30a963bdc75880c9188a35f45cb85c321e621145f28db71f4a406471c8a9711523e0c9c04c45a7964cea7c1cc5d01ea37548f78f071e113cd678692291afa4e145cb8d891e6a31e406493cb1f064cea79aceb11b7a36cc77b815d06a2152c6bc93d307b6445a77bcfc31d263d02990cd7d1b122ddc1a8854b22f24f4c77b93209f073b94064866b18f235f49d592fb1d5d3b967a08e891d714bee66b88bb25f64bfa659ccb31dca3e2484f4ee5a33a32ca743cd811b122e645d38b251d0e1ae47d64f899f2e2e9c6948d3aa5bf170c96f917500c130d60bf88ed1fad3dae6fb8fdb1cea4b2a804cbe91b0236245cc8bf90de236dc8048db716e61fc47b5912f1f6540268318843119a470c89cd13925df43cc0b14cb399664bbc84f8f971f322ebc72152ef9966427c7cb8d291a7542466fa875d1b3d45065cb9175216a2c2440f8c1b22814e6e5cb8d85216a35e436b939b212139661ed9116a1db4e248c64f9f9f664632887c39f0bee3caa80bc4e51486405a7a2c75d1bf2427c7e48dd31da23b3c0bf89ed208a067c1c68e6522c6412c6ef8ea11c7932ce62c8e991ec2)) (q (ReplayFast.packedGroup 6 0x46e2864ceb11b624c0c873855f048a205c8628c2d239a432487d87c5001e4dd46b78c35230a4602876cd690d2e0a1c9068eb121da36047cb9355172e2dcc5da8db3152643148d082870d2e333428393551a6243246f385331f05379e87d87c5001e399c73a854d1cfa3a8c5e08de51bce06ec7578d6b2402152c9868fad18ba38ec682842f09fa41046549122a343468477c50eda1ce091493d8f0324c23a2c75783cf1cea36a488d800f218a43ec8648f8304d20e1467a8ce0a343468432d869f06a243b2906c1a5028e4832616cdb11b022fe45cb8d890b8643cc859917502c6152c33d9327238a470c24a82210162433c8e08c1d243230b469c50c981ba3e0a862cd8117f22e5c6c4828b15aa431486490c32262458488791c8a60736c46c08bf9172e362454993211f3a4c0c8df90c901621ae49968a0102c64f4c7954f25828e06946668ef11b022fe47318f9726aa2e5c6438f251a563e5c5fc8d81034a051c7928ccd0a0e4d546988b97176a341c6c08f97172e4cbc60b8e311b6e36045fc8d31172e362406e84471db21fac8a3808b219e3fac75982210a3e4cb49c08a0102c64f4c98d532f9df2170c977932e9a0f341c6c08b9701ba13348a38ee91dc645da683cef90b863e947cf91751d5e3b8c20b83991be24bfc1e0938104d245c46834d2ba1f62d940fb8e6521ba39a497f8f7b1eee3abc6f28de71f3e4c1c8e68e27001a31746828d2b235e10bc68d904e9dc7022456a90c8a2ef45dc7719180a28f36045cb8f9d22ea022473b4f259b6e33346c4866b18c63be48d08f9f1d5e37c497f8b611f8a3c946c69147183e43527e8cf2f1e1a321c9b48e891d71488612293649d273a4c8cb4d4b9afa42c289ccf0d1e5e323c64891391e5e352c9ac8be91e1a398c9aa9385172e3e2c9108fd117f2360474490090abe4b7c75884691d0e4d2c77b8ed9239a49d49338d689fa33cbc7868c8726d23a2475c51399ab64d7472d8e93232d499e34b9266a4eb2e5c5f49063119a210c6c48db1227249d2743cd81172e2c947438fd121e636946d88c5d0b8635a46e991cd1aea286c34b8cc923fe4eba96fc55f1d1236045f48e631f2e4e145cb8df9187218a47e981a51ad22d846b78fc525be058c5928fb326963abc76c83991c7a37748528d9f192a3be45de881b0c523d2a96fcb971fa243cc62e85c31ba635d482350099e1a3a2475c91971cb636045fc8be926aa4e145cb8d8916ea321c7c58f6121ce40246b492df239a2f7c7868e89270a40246b4935517d2360496f91cd0ace332434b847f1cc62e5c6488ca1194e32949398ca126aa332434b8d8108fe34c47318b9711d24f0c9a58b251f5a43cc56a83db270149ce7588db31d0e4d2c7fc8ed924e638c48954bdfa20e3ac46d98e8720c62914466930f06a2152c5ef8d7901fe3eb2895d12b1a161edc0d491ab210d4b7e5cb92dea71f3a949c74f4b856a2e5c2e191490fb61cfc8ba806126963d2c2b78c1b17d23f9c709840b00de37e49aa8d311cc6324c7cf8eaf0d164e0486b93391dea42ac62e8d6f1ba6093c8234cb39a32347483352219de24e127c4cdf719a23dec97b800b18d63c049094f61a32e4da437890e69e5f3cbc9de8f97213e316474c8fbb1ec24d7277bcb971ded32560bf8ff9056a3be29c4cbe727114bd69d6819f02fe4bd46f38f369e5f1d0421d8ed11da6198479793c716ea32547c492211966302c6948dfd19a6205c3a0843b1da234ec6a28c791da9302e7c492211e5e1d0421d8ed1181634a469d537ba55236d48e48edd26f532ce7c48b751e5e1d0421d8ed11da619849e38c9524424e146598f8b199a22ec6468e631f321984578874108763b4470d82cd0d6a0ce46058f5b1a762f9c6af8f151db636c48df89b125e236049538f82991b32346a28d291a75323640b866102d6323463c8dd11a7641e490a800f1e2a3ae46b78edb274a3ecc74f52f19a9e3b0c74652218e8210ec7688ed30cc23cbc9e38b7526ae2fa47318f0d270a2e5c65984d70ff23bc491093851de21d0421d8ed11da6198479793c716ea4d5c7c48c951cc63c34659817f25e2339c6fe8cc90d2e354478089291e6e493a673cef1213e2e5c0b587f90e8210ec7688ce7172e05ac3fc8741087632346e88d3b242a3c5475c8edb1f664d2c74f8ce51e31339e6a28d3b1abe3ae478a8edb1f664d2c9278e9f1e32374c67252219d9e0ad42e1937f242e42c469d8d81191a353c78a8ec11d1933966fa875d0732367a978cb750cc24f1c64a817f1c562fa46278c4d213e2e5c57887f90e8210ec70d92f11e3204ac1588ce519921a5c9338d510eba1f441e78e6d244243846738ceb210e38c47fc4ce59c362fa47318661172e05ac3fc874108763b446728e1b17d2398c330816b0ff232343988d3b1eb6485478a8edb24da49d2672cd451a7633946748d5f1d723c5476d8fb3246e418c74f8f45108649d47ad52219c36398c3308c8d0e6234ec7ad921527122eb674f8eb89f133cbc7318b750e8210ec7688ed30cc24f1c64a8f9919663e246948d3b17fa2ffc5d68bfb180230ac6178c31242a3514910874108763b44786938525763b3c63c8e031d723b4c3308f1521fa427c5cb816b1f163bc466688bb26c241e40078e751fc63d6c6d98be726464f245f38db31b7a05ac926924f1b464cf43ea80f51de5) (q (ReplayFast.packedGroup 6 0x30bc6158e631f323e2c72c8edb0d2e48347ad8db31f061d0421d8ed11da63cbc89c909f1f2e398c6488c8f0cc24f1c9ae8d5b16ea3f949ab8c931a76485478a93851f16396476d920d1eb636cc6be8ef1172e060c8a4874108763b447698f2f2272427c7cb8e631922323c33093c726ba356c5ba8fe526ae324c69d92151e2a4e147c58e591db648347ad81831b6636f46188d7d18563e646c48b7716e62ed400683db175e09b45788fd92032420c9b38b9d011e282c3ff8da723f643425d7cbaf1c8545268a491751af21f6c47e869f242e4b340df90189f073e0c29980dd21f61f1400781f71cce3afc73a91690a9a490c5e08ea31d3e17ec20490a31a4646b47938efb249e32b42179048a1af3b3c2e191490fb6207c60d90d6a6d74dac2af8245102e496c40b82451de233343308f15242a30c45fd8bff213e3e5c7cc8ed1266e3d6c5db8edb273645047e48b8713da3eac4948f6f21f638c490b84d72359450640b82450abe3bc4666847f242a3ae46188c0117f6427c7cb8f991b62450492589ed1f564d6c4948a35196a3dbc8aa915d26ea43ec06e84cd088e3b9475a8f9b1d3e0e441cc8676a4b73b3c2e1925b1b0e361493c8fc91db63c8c7ad9219242e38c424290fb1de6003c1278d6f1f55496e84f8f971f322e5c9488baf1c853c8e0d28f231bf2496a5dbc817048a157c666847f0d2e37f47b48f03079e2edc45791229f07427c7cb8f831f31396621d8ed11862198478a921521fa35f47788ccd18022fec84f8f971f322e5c5da8db71cb24acc6de91412642492c6228ee50a66037421790fb001e3bbc68a8baf1c854ace6188e591b6e10ec76886611e2a485487e8d7d199a11fc75c8ba7213e3e5c7cc8bb51eb64acc0d291771da24acc6188e591b6e35f47788ccd08fe427c64891710166416c70b8c971c62182487d8f190f8a04ac88e8e6d1d0226747178d0d2355325e6be8b971da2325c6db8d7d186230bc6158bfb17fa427c7cb8f99172e36245bb83db235a05ac26b8a791f66471498a9015222e435c5ed8c17053247f481380a921a145c66188f971f322ed46d18baf1c8545de8bb80dd21f61f140fb91711cd2462c97f8fd91d3e41b473b8fb2988b36dc6be8b7303063e6c7ec9083237e2e740588c45141539de8bc81409fcb2fa47979139213e3e5c3a0843b1da23b4c3308f8b1ace3d445a493c71fc94536520856b1ff14cde7e98b611ade37e4314855f172e05fc99b919f1c9e3f2471c8d87001a45327e5c9051f9545de5cb9177175e39dc8584fe59922323c9ae8d5b0e8210ec7688ed30cc2324c84f8f971a763c547608c87174e48547318bb5270a3f949c28ef10e8210ec7688ed30cc2324c84f8f971a763c547608c91191e4d746ad9215174e2e5c5ba8bb5190e34c47788c311da23e947788f151d82321c5d38bfb17fe427c5cb8bb526aa485475c8c31213e3e5c7cc90a11afa3bc484f8f971f322e5c5da90b1249e0f6c75d50a1975e390a9aad36b0c5205fc8cf933726a93e9676782b50b863e9490b911706ed34c676d8c3926d635f46988c91191e4d746ad90a11c36441a7f2cf5b1fca3bc46188ba7176a321c76890ed26d649d42af909f17fe30c45fd939b1f9236c46de8ef108fe3e5c7cc8b971da205fc8e68b8722863bcc4f18c35125228d49ba91ad02d64cf475e91c517c638445428c069fcb3b6c7f2909f1f2e3e645cb8db30cde4b8c5d78e429fcb4dac23f855f0d2e286c6648cb1079e448c7148ef118022ff484f8f971f322e5c7688fe51e3204ac76782b50b86450c90b84d716122ebc8ba91771b0e278c93c4fe5824223749a58fe5221a1dfa93acecf056a170c90b9219a4320dda603ce41180d450e520856b242e3fe48a187da9de736c46de9177175e05ac779933ca39b2ffc6188bfb27363f244f6817f1b7a3bc46008f971f322e5c8a08e2707b647349a592751e32386c2b5812b1fae3b944948b2f25b9473688b877e9dcb45dc7728baea1db36f46be866f24ea3e767ce80609a633b3c15a85c3192d4d5671c8fc9249636148a6d14d1fa93f4671191be988b44bc62251399e5e3c3474491391922323c9bb935d1ab63f445f38be51d6248346b44fd1a27233349c28ef11e5e3c347e88e891d72465c6c08c91191e4ddc9ae8d5b0a0e398c7cb93551a623e2c33a90ed15e2038c17891cd1c3e1a5c143920d1d62480477c85c32576439c2af8245262649e493d8f0324c23a2c6628ded1ba63abc71c8e290fa20f3c73a8c5d1b524d9c86c911b001e218470690fb1e3e38c46e48ff71c82466c6aa8269070a33d467051cda1da44e46668f2f1e1a3f447448eb9232e36046488c8f26ee4d746ad93551a624e145cb8bb51f1635a494891cd0cd643146668f0d1cc6051c9178e3721cd43167588db126064314873855f048a43247c15201850e1a5c70f8af1199a141c9aa8d312402439c122927b1e06498475788ed065236a49b38d6aa4032bc46668db3152648048df8eaf1c46105c6f98bc1079e3ce465950c981ba30d46b890faa1db44e466693851e5e3c347e88e891d72465c6488c8f26ee4d746ad85071cc64d546988f8b21da34dc66685071e1a4d546988bb5270a43246668d8126aa06940a38f2521ce157c40b8df91fa63d1c8cf800b16c20f047b78d6f1f8a447c87d8e4f1366377471e8eaf1f3e) (ReplayFast.packedGroup 6 0x33dc5c7920720d533de09a85e91f7a2f94593923f187a49540e481d1245228048978f0d22261fc45248ecf253616947c84ed7a2723ca467a9184a43f2f945d081351e2a3b048cc9205171e418c3fc87f1164a3aac89792071b26365c8798d4317ca2f3c6078c1123ca08847d152078ff23aac5f28d431806481a5d2cba51756487c90550999d123b4c7ad50bda17a396c768921b22722ea484c816b1d563b5a84ccb27199649547d980631f7242646e5909b0016466497f8cf71d8142f689c90bd02d63aac76b50bd9da23b4c3308e5b1b6e2f947d991c521f2390489c8bcf1b6e35f48fc8ed11da619846658ba11eca3c547508e9f1c723b0497f925300163b9c90490bd18c645e276bcf2919ea46128bccc6d206e283481850bd99964bfc5b08fc51be232ca6e7cf5b1d1143e67468f151d81486e7468ec11da6486a9ddcdf1090e4eec24e905ca3f32ddc13684910d3e21147558d431806303460791f91af22f6487c4f43a59e3d0a679d1831f0a19d472a851f19e63502801c2fb1efe12f41a391251cca41366a48ddf209944367159109221a475e8eb8e310b1e400c78c4e299da24ee46af8eb91fca427c6db8e1f1f7a4d5c9208d091c523ef49ab8d091fca3b449dc8d5f1d72373c76893571a1242f4768913922f23b5c76986609daf4d5c9208e1b1b6e2f9492a8fb32386210c91f8b8f20c61dfc9379114a17b3b4c7ad8e889b9f490484f91391da619849df8dcf1f7a4d5c6848db717ca387c7d991c52386387442190bd1c82332c6be8b8f1c5641ac2f48e9f164a018497f90eb21e645b40058e27181e40648a98ee723be38e40848f8514063b5a85ecf9d143e39046658d7d171e3ef49208f151d423a7c85e91151d8237c497f8f871af21244746800b16c239a49a68e27181e353c7738fc51f0a30f463e88971efe47c471c8ddd20b6385c6a44dcf9eb63a22714cb27247e30f492a81c924523b4c500912f1eb619848809115199629243f886150bd207447f490831f2242e47188d8f1afe38e47148fc905f640a47508e9f1be24b2c8a58eef1b9e40ca814c8b920514efe500912f0fe241ac88a4f9d9afa2e3c5f28f9d20c5342668493bf247d45e6920912f22f242f452487f126ae386c84f8db71c562f9470f813525aa4a6c593923f1c6230f40e881c921063e4485c8d7f1c7238a47e482fb1b3a31dc6ad935d190a40fc84f8fc9097a0d1c8938e65203940fe8198dcf158e452c73289bb2039367617d8d9d097a0d1c8938e73207d36768198dcf158e452c73989bb207d40766ce901ca07f40742f28ec4a4df3a8474f8df117ca36dc8e28e411996386c7158e1f171e4b546be926f00c243ac879916d1c4e303c80c91df1c7204247c28a0310ba4b2c8a58eef1daf3dfc6e790349abf36dc7158be52272357c8cb8f411cb62e845d5935726d217a46458c3d18fa2c9c5c792d51afa49bc3f8806121d643cc897916d1c4e471484190191fb239046078e171c72477c0848f8514063dfc1a388f321b639cc76f8d1b112e280c76287d71a1a344c6718ed72316108481f4fe5a272316474c919d1e1a3ac47f28e2b1b8e332c6ab8db717ca324c67e92291e824d5c9ae8c3d1f762e3c96a8d7d24de1fc403093ab21d643cc897916d1d5e389c8e2901925fe39046078e390016477c77381091efe280c7c253b99f2e427c62c8e99245a3c347588ccb277238ac7cb909f233a3a6462c91391e1a3ac46e38fe51aae38ac6db8f97213e3a6462c8be519fa48a47a0935726ba30f42f481351f762dcc5c792d51afa49bc3bf87f100c24eac8799109221a44bc8b68eaf1c4e47148e18f6521063f6497f8e41057e38e45e591d700164edc78e53b99df24ee46498e891d714ee69dc8e891d714ee66ab8be519fa3d049ab935d1f762e3c9dc92d49927355c67e8f410bd24d5a7f2ce891d71371e6e38e891d71371e70d8d571b6e2f9467e92291e824d5c9ae885d1f762e3c96a8d7d24de1fc403090eb21e644bc8b691c51eca33b660791df02123e167c2918319da395289ccd0122714a465cc8d812521307660e8dc69abb0dbc19c8c791ba203744768d5d1ae240ba651cc7b0a660d5c83e4b8d890a2a5c7c88b8d20154e1e2a88c7b270e328c7ee4bd597ea3b745ea91c89b5338e40848eca986f2b3418e8c36a323264c95b530198f2334c9804c5598aa464472d4c579b52315a8c8d19117424da2782c8ed1c322c0478253c78bd24b5a97bcbf3172e3604234906f21614d9e6d493669f1323a47c48c6325ed4c0e5f39302a77b3a246b44e939d26439a9b2cc7926c94af697f8df125793cbe63c881706724a3a9b2c33926c94f2e63c80c9279544e669291391e5e427c9de8f969e5f3cbc6478c9122723eec9ae8f0d19f944e6797874108763b4476986612272427c7cb93c716ea3f949ab8c931a763c546488c8f26ba356c90a8e63270a2f9c5f28f5b241a3b6a9c2d3851de23cbc3a0843b1da23b4c3309139213e3e5c9e38b751fca4d5c6668c931a763c547608c91191e4d746ad921518622e9c7318f991ace3d445a48b97176a321c7c5936b270a3bc4797874108763b4489c909f1f2e324c69d8c3118022fec5cb8d7d21ae1d0421d8ed1270a44e47978c91191e3b4c330909f1f2e4f1c9ae8d5b192634ec6188f15242a2dd47f2935721fa3bc4666847f1d72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x452c45c8b4b1fde124434f91012222444c7f68f87141e15746258d1f23a93fbe9d98f911b1e49fc3b08f871fde169494d514b9bee332c74f8ea1056e4b2c8a58e751b994e9e6dd8f64a26b3ef49ab92271da244d49d39135244e3b447a08eb921323b4476986611e823ef49ab8b8f1afa36247158be922723dac7688ed30cc23d049078e211892427c63e8fbd187a2ecc6458ccb19ba2e3c6be9241217e445478a91750efe3b6c713934d1bb237dc34b85671dd61f441e78ea91cea3c0486d8e731a1e446473684bd16c2327c6ec8c9b2455327e7bd84f7114e442c64f8ec519c604ac74090851ea640ca624ceb91e1a3a22907cfbd187a3d046658cdd1da23b4c3308eb91e2a3a7c76d8df11bb2159c775920f1e02326c9154f6b9ed636b46248bf9233a1bc478a909f1db63e5c8398df7199612f47778ea9221141ce83986f117f236b45c78d7d1b1238ac5f490cf0ff209b486090631ff2406405f88cd12e6433461f8c11278d433e3788bf91b5a2e3c6be8d8917d23ca475590cf1d5616547138f9717f236b46be8d8916e638ac3bf87f1164a01848758fad22da420c7ec901922e638e407380cb046a477c7888c11231646147d1851d03762334193910d2059433e9a6906311ba233478c8d431c4e30448c290cf037627248b6902d1c724062839d0b121e642d46bc85951d562c944228553218e19d49a690631ff2406405f88dd119a41cc78c913d1826305475b8f110dba009c8f04c499da619846a78e8d1e2a3b029d3cb27247e30f47a08ed31d7219845e88f6b21312f4676986610c2a2fa45e88d4f0de235ec7b693a722da01825e8ce8d1e2a3b029e3d1d923be432e8be83e0a3c33f6480c918b1c7218448165109a5960fbc7ed4f6b9e823ae478a8f6b1db544d67158fbd26ae2fa49138ed1174217a409a91351f7a4d5c89c906b0ff23aac7948cf5230944d6593923f187a074491493691da63d6c75c86611e2a3b6c7b58dad11722d2c89a84910d3e440488491131fda3e1c69e8af5253618948f051359f224ecc6c790290ec244d4865881d0215432e7c38fef008a432c9e3929b089a2f443128523041631248ea4f6b99963a7c75082b71ed5489e76892271da244e494b8ed12772357c75c8e2921322e9485e8e291da24ee46af8eb91b9e38a476893b91fca427c769921b1da23b4c3308e5b1abe3ae489c90f902d644bc7558f9d1b6e386c6be8a49203238e48418e171fb219d43f88ed11da619845bb91391e522e8483593ab1e2a3a8474f93cd1d823cb48cc92532316426c6458c891936327442e8f8d2306356c5c183991f924eec8c24f9d9d1a3c5476050f99cb643e46db8be52386210c7d98e1b24de3e7287cd0f9179e36dc6be8fb317ca47148fc8b771c362e8478a8ea11d3e3b048cc92532136322c6448c9b193a21747c68d5b1be236dc5f291c3057e210c70e91c51c823ecc6658d7d210640647ec8e17179638e48598bdd17b2400c6be8b7716e636dc7158bcf1c6205948868cf31706023c8118c03181a434c8fb8abf0f4e475a811c6f30f2637c48118f7d2002376c72590d3237636347e35003a0063f24084830f230633cc33a8e551a2212fc7a19080a16738e47208d7d16e638ac859910d19da39047138c0f1efe3e1425e834717064494732904d1f9133b685890031f9204248c18eab0ce942ce6be86df19da42ca87cce8d1e2a3b0290dcf5b19f9373e6e78e5b1da2486c769866121f205ac75586751c3638ac89c8ba11e2a3b049298c8b191221747dd9183175244bc52487f1140244245938b7f23320cbc0e481d121363e4485c8d4d167247845588fe8a4373b4490d92551f722ea47264dcf9da6373a94bd0e7245a427c7698e930cc23d6c94b90e91f7a47c470d90e71f7a4d5c920921f21f147c69ab90f921d23ef492090e7232e3ae47688ed30cc244e45d0921f1aa6481444e8c3d23e205ac7558ed6a3e331f46658fb31d423a7c6f892ff0732002c3df8b611cd24eb47e28fc923e236148ac915522a22e3c3fc90b1269a389c0fa8c7d19163e1444b8fc10fae34346718cb71a260ac433b8eb70b7639528f8ceab0cea460c44b91f11bba346462f5227a44e3b446848e5b260e3b4472d8ff31cb63b4489c9377232e3b4c84f8ecf1d72198494b8e8f21f13fce90d8cfd17422e947f98a0102c644bc3f88a491da6198478a8ec124a6322c6448fbb1e1a3b3c5d48be521ea4a5c19781c903a2444c84d8f8d0bd24a6c2d292b69fe72ea492a8fb91c994c1e84c8eb9232d489e873922d1d9e3b4c74986611eb64a5c8748fbd26ae489c8748fbd2482439c8cb8eb91da23b4c33091391742354c902930702d63aac76b5307971e332c84f8fb31d3e4c1c3fc92d51c364bfc3df93ad19dd4c1e7948eab19ea4612913ce8d1e2a3b02677d3831f913a3e6be8ccb1b6e2e847478c7d19de05ac5008163225e3aac8808a490cea3d9471c88a9152e3f248c18dd5151e21748f791f51e0e1efc91392ff1d6e3a7c39087c30b7e295481493071b222f747f94cef98fa35f46658db717ca2f3c8e28fb323f21c847508e9f1eca37c44548a971f9233bc7c24d099f7a4d5c9208d0919ee45e46db8be5227235f45c793bf1e824cb48e28eb91086481c7f390bf1d1245d478682111d9d45e65938c3d1a9e3b4c33090f899ef3ef46848db72272) (ReplayFast.packedGroup 6 0x9146fe8fa71cfa3ac473a8ecf001e4f3a794ccf519f63ca28a5cedb232e396c8a58c3d26d148168cc90e921ce4814808923c9957354c8748c3ca0932e8c5d48ea6985f335c6179049195632b4976907a985f191c3fa8f6f197733fc943866b0a0e41fc65d90fa9caf14cc2588c5498b733fc7695193a6ae4aac8c98c5118b6353472b4c2b8f5630ac6178d211a4a4a82694c7ab1a4234946944ec3991e322476192aa9c5f34347174ddf9a6e308a796d18b12323cb28a5cedb2296465c6488c8f1cb64c12753d20b187a353c7468b7b9922323c982526b8a6612c49355247964e482c8088c3d24d5462e0b58d3718454e7e67f8dd124124e7c9115185964e404461e8c549a8338046ff90e71db6465a808cc91191e4042611ccfb19ea3b82719c089254d34a66948c77985630bc95051ab97de0cac6dc91c4a55f19ac9575137938a44da74dccff1bca31fc74d90de984b21846c18f1ea2432e3c89052bd99960aa495e50c98d6a205c8644f23999618a47914e6f9c7e2b44737516f9266257c8b74ed5850e333476a4faf9c2a39147d7514d97e62e4c8a652c9999e0e4c9644e5d855237fc72e53459b86075c9a24fb99722364a9b3cbe726cd4cd66fe8cd326694e5e7dc9396a3f730948fd4d0d9a1a31dc8d54ce39a1a31dc6714bff97fe308c7194f299e5235048c24ee19e523b848c24c5da3163172883ca971f214b8e5f392e2a653334c9944efd9c3e3bf2918c40124614a3e63c928e9c8f332c723530186ae4c02797cdd11e5d49965688c7d24c945165689144a617334c985519f8c52467a7decfbd220d4d6e283935a9fc3335c7f0531399a64c4a72fc1471cbd3dce5f48f729b27360c6c9511599ae44526cacbf71b294d066c193409dd73324775534b97264d2a98cccd526314b4e4d192d29cfb334c73e4c5797ce315a96dccd125b53f6e6688fda9a972e3c6a552ff99964bfa902cd67240949665f69258a42733449094c5598aa491a6b3cd6716f548fe7de923e987b3ef461e51959d4e46526a4c72125953e4e6648ccd1f254aae9558e5aa52b44e46788cf525294a268a593691e2a3b6a8a5cba11e2a3b6c7a0518fa74248ec0fa92689e533ca489cccff227135de2fd8d769d2b36d40d98e949acf43a45d18ba91ace321c8c74eaba6a23c62973c4b525cd424e41e8ffe9c8f069463d870b1fc141766da91c09aef2c0485f51d39e7a411a5cec99f1f913c860d58ffe9a87306c6a14f2d984e3b6a9a3c485268d34a66948ea71e59464e7909192a14f34a48534c999a5232628c7cf21231d42a669490a8a1c334a487051959a523cb26b3cd67232930a66948588984f36c45f691c4a65736e4995523996c648e282bca571fdd36565c783971ff13f2e6888fcaa5d330549744f179bf23c5a979c2a92375350e6e1832b07b647ca6cccc0f18223662702cbe51c0945ae6a68fba9b27206c9a04d9997ca36240b591c523ca36646c9822123e62e1486651158396351a5d8cdc9182625ac09691f2a7431f0c91d517587b6361429b8dc91e3d45b645d8e7aa17f37f48d951018d3a10d47fa4bf197e247125eec7c302d62f9439091c51b32365c8f98bdd21614b2e0eb9342a4830adc62f501383064b3291dcc131b8648ea5e8cbe5065638127f7cdfb0ede351a9abcfbd26ad3a5e72d90991d72465a7d3cf41232e32446478e5b16f63e9c74b920d1ab539565d58ba11752465c9b48e5b1f4e4f2c61e4fa197562ea445c93b31b1e35f493f8fa0a307460c67a8e54a35331ec63c918716fb467478692289ea3316474c8d5b26ba3c3467e4d6796923c8645e8ec11e42359c7a84b7b96f62ddc5938b7d235144d69138ed11f7a4d5c89a8fef17a23fbc89a92271da23d0475c90991da23ef49ab90131e823ef492092cb1b5a2ecc8808c7d19ba3b4476986611d722e3c6be8be9217e3a2478a916d22ea3c3476d909f1d9e37646fb83c51f92375454793a11c3647bc68e8d171bdd4b2e7de9241187a3d0475c92cb0d2e37dc5d9910118fa332c7688ed30cc22e3c6be8bb1217e44547448e9f1d42172c34d841b22d645b48ba8f0d213e3b3c1e28fc91baa2a3c6a192f3078a1f0c5c793511c4e35f45b98be920c644847fc88cd1b2a38c4499839707fa1a8c5f187d720ae3e441658c271852385c5ce912523a635dc82e8e472125350e3e191391d56350a965ced11da6198478a8edaa027404c6658ed11da619847a08eb9171e35f489c8f291d123c5474f8ea11e1a3b0476d8df1056e4b2c84f8ecf1d1a452c73a8fc51e0e353c909928918c6352482e8ddf1bba340c85a86f1171e2fa47948e270f860f147e491111ff224cc8c28f851d564ad49c950b5a1623aac8c24bd1964e48fc61e8bd11e823b4c75c866121323d0475c8f1522963b6a8b9cc591d324042809cdad1da619847a08eb9171e35f46c48be91d123c547868ec11d9e3a346a78bf90de2404c80c8a97115245cc87990b51af22c941f090c720c647644668c3f227945ce6be8dad0de2404c80c8a971fb2420c5fc8b8f17d24e843f88b2500c245cc7d651118ff23aac6a153a1971e35f49d05101a22a1dfa979ce1b25e64bfa7f7d1351f7a4d5c5f492271da22e842f481351fde3ef49ab906b0ff23aac89c8f2919ea46127f7cb27247e30f40e8922926d23b4c7ad8f0d1d7219847678f151db6)) (q (ReplayFast.packedGroup 6 0x45948b3d167205e41447d88919013a41c2981cd0101ea3c244e285171d923a029bfcda12712377c9bf93031a924a5293ecddf268a4a529bfcd0127123c347448eb91ef2377c3fc8be926fd327e4f18c9e985b179470550c99a4234946ef834325524d1494a53039a02316474c8f0d26ee4d749de8e8926ae356c75c936526d14e269488ddea5ef34044f18d2908763b4474b935720fe2dea972cfef0ede4b945b04c43825a4a52958cd01000e3b243e789e31f46157c7eb4bf59a4234946ef8979182e2fd49588fff18863d6610793cca6df348469292a926de3d6283fc55f0a0e3f5c4948a351ede44241ab8c7b20fd4426781905f1a022c9c694843b1da23b4c330910909ae2bc45da8c8725ee4e24694843b1da23b4c33092d8a71333349b491971b022e549c48ccd164e34a421d8ed11da634846928c2322122ed4981910902d63eca981ceaf1e1a3d6c8c38cad260643245f38c2ca193460c8738ecf0abe43229c4cd69277a3a7c84c8f0d27124d9c84f91871c3649f45de91830abe205c8fc85c3179e3f5c4948f6f21f644f47188f551e5147e6694843b1da244245788e8921323c349b38ecf2192460a5e7cd29087633ec67a8ee11c720d0c1278d331f914bde5938d2908763b44769866125b23404694843b1da23b4c330910902d6321c9b491971cb64d5c9378d691f663abc7868f5b25ee461a937ce9f213211a49c44f619a02362488487f926d2465c5fc8b951cb64d5c7b08be9219a233483153bb948e2cec9e64b839da6198496c5015a0362ef480a524ba13e3b447e4924b230e371461253cd9ca2394a69acc4f189a380c8534c7789da4a92611cc7718453d667ac8c2297ab2f54611537ba6f6308a604cc23181234d2602cc23181230126d1cc091b454aa69548c22a5474a8c61152d1a5a2308a967d2cf1845394e7298c22a6634cc468f52bf81124afa7b3c2131ecd4eae64d90ac9f3b3a7c6b44de19b8a37828edcdb517e64722992c08926494ab635c8dc19b824ab2730ce611cf1432e42e91929f1f46c47ed8f8ea3bb25cc1fe80bf23ba432c8ed52e78be24b9a7afc5511ebd308e3d58c22a25f05fc9d250f99caa3e9a90dc73123253f965c98a411ff1373e2cd8fbea60b316474c937726094b0e84f92c31d9d42f665793651e023c425e2cbc523912e969cb8ba5247d2f165e291c0a4c739949318d1b1c5315648274d5f995a3d6a9dccc7901924bea687cb8f113a4b5a6bccc3d1af14bce66592f2a427374440b8339205d49e63ae92789ea70b347a94de9972622746f453918eba0aa49c892fea4ef1d7450d81ad24ee484a634cdd118f2335c6a3800b16c23dbc6b78c691a1d4a5e8848af11f85470e884816b17ca470a96cceb9221205ac96c51e19da6465c3308eb925b33c5496c4eb7a21205ac5f28db92385314666c8df91c3231446a38b611f8a44240b58e051d5e1d741548cb298a331447498c2317ca44240b587ab259e34646dc8e89252a3ae41958bd118aa3e54757855f1c3a4af2886d10915e22f9c6d98a93218230ec8e4502d9922323c7564fa39922323c6e550e398ea31c48714f11989a313c8534d2999f633d46948ee0a1d737546e98d52a78f2dcc8cb8e5b230945ae5938c91191e45aa9c1cf15221205ac75c8edb1c0a3a7a9c4d10915e24e2298ecc7d112e4c728f6cdd11da22c9c5c78ecf056a461c9c191eca19f37e46658dd11c06376434b8cb10fa2347468b90e4a3db225c63e8ed11da6314456891f523da067c867909f1f92093c9cf8dfd1bf23d6c9de50cf9a3e3c345dc93bca21334dc6114d3d917216fc69e507399b643227cbcb611ae64142947ccd70cd6375406488bb251d2f1e7868e889ff73fec5e390149ea7335c6a34e8195a24e7a88ccccd2231327e35a8ad12325446640b88bb18f2343e19c9078a4c739949314e6f920a39ba9a6cbed23153126593914aa2032fac8804c41a0b23104807520f9e02484a7b5cf5b1d5d373684c8d68a27338643148d60a35333fc8d45183a30644e289accff22692e9667f8ba49f4333fc7d04b7d99fe2df27a8ccff1ea13a5e67f8e96a13333fc84c522799fe489a9bbccff26ed30e667f8c38a33b33fc8ce535999fe4d62916ccff24594a1e67f9286a41333fc904512999fe44a2756ccff1d593b4e67f8ed29b9733fc6e550df99fe437a92bccff24ad3c3667f8f0c9a3f33fc7584f3b99fe3cea8eacf2f1879312e75c8f789f5f22ec8c38ecf0cd63eba7c3d0a51d3d341617d8d049fdb375407a928ea22734748724fad8a7205fc7009144a10b26c45f38fc32382439c6d2817f228937864cf900c9e5f396c9ab88bb1cb6439c7979356a63b37446588ad1263939b663d9220a23b31ec666847f06ae328c29987c516ca07dc76a911d1cda39cc6f089dd198e338c2cc878d027a41946369084a16b19ac85a513d90f614cc87d535b999a31ec9ad518ba31636c48e24c358abe30d2863ceb91af32dec62a539399c63b127c2d15922a209043eb86c119c5444667f92870f7e3f4a8f4cc870e6237e46e892ff23d142d666693869a1b33fc6864d0388d23a9a6eec305254934366458c8922514a8667f8c91191e44a2791c55f1e454bb61959294a0bf33fc6808c91191e3ab479c8d1d1a320e441cc841720bd32b66c0828b254d48f66f28d04a79f33fc2838287176a) (ReplayFast.packedGroup 6 0x3b4c3308f151d82466484d8d211a4a308c68c8d171a3633c47008151195a41447d88e411c9602747948c0917d6460c981876f177a340468b8e0102a234647158dd3195a3ec46908d2518464144720809d1e5230248c193031c9634a421d8ed11da6198478a8ec11bbe25e43fc8cf519e23c048ad9071199232bc7d192ab20960e5c9a44bbd938a3c2482785e5055e382c8c38bbd24ae4d645be4cad9a2e346c67887cf0b9a455c7328f09209e15647054c499c5634a421d8d251a42312465692a9200e431c78690c9213e39049a350c99a02401c6908d252192460c65692a91c0231242428e2b1a5210ec7688ed30cc23c547608ddf12f2347468c8d171e1a427c7e48dd302a23f548038d211a4a432465692a91c0238ac6ef89791a32345c6e98151209246bc7d88e4b013a4a4a7ead049235e3ec48a582131c9637647ea8f29182e2fd47ff8f5b17ee33748568f1324123e8c1c6919312320b346cd50c79a0233f47448c3d218d46be6808d211a2e346c3e785cd2412399486e8f09209e0dcc8d7514b9a0234a421d8ed11da6198478a914aa00f401c6908d25195a4aa477f8b27189238ac694843b1c822e7c6b48e891e1a4d1c84f50079a02348469290c9230632b49548eff1a5210ec7688b271da6198478a8e011c32377c3fc8d191a36401c71c839d22fe35a476d8e89232e3c3472d909f1f7e4d8c57d881718ce40e494893570126209c7bc9369229a3b245da939f1ac242629b1ce391a4234948649183195a4aa47008c491c5634a421d8d171a3633c47e493631ba624a45ff819ea00f43248c18b270b8612146ef80e3200d4d1e7e48dd320912e7e6ef8bdd252941267008d191a2e346c678815120a21f3c5ff85cca2ff377c5ee929497ff455c7328f09209e0dcc7054cad9bbe4d1494a4effa192460c77f8e411a4234941098f291846302277fcd012192460c7ea8a1b1bfa2c9c62484851bbe29e4694843b1a32345c8d98f010f9e41448108e3900ae05447258c5d1f92427c7868e891d723bfc6218f290706347c6568f7909ca0c1480d4eff964e170c2428ddf01c6401a7eac4851a4234946ef897917c233547948c1725a2310c7ff4c499bbe48dc6248a692192460c2f88d211a4a377c17885371faa3bfc5ff8a7322fe41249548e011a022c9c694843b1da229a42f88d211a4a377c17885371faa3b4c3308f151d82466484d8b9f20924aa42428a7909ae038c68c8d17268e40147208c431e524a5466a8dc9184a3a9c5d58ffb1ea24e5c725909f141e40847768f190f9e4e3c90853059a024c12624d0c92306312494a4effa192460c77f929518933404694843b1da217c46ef82f11da6198478a923922ea1c846244eff9dfe3404694843b1da243248c18ddf0a6e3b4c3308f151d82121453c8c1b1cc2386c1228339258e405c7468d4e9837348469290c9230641249548a690be2121460d92949dff43248c18eff1a5210ec7688a690be2377c17885371da6198478a8ec1090a4b9c6808dfd1bb2386c694843b1da2377c53c8d1d1a2e2ed444e8ffb060a464c9ab8e4b1c06374474b90e524694b9e9738c251b924a5291ac7bf25b54b9e6809237248d3bfe6808d2908763b442f88d211a4a377c17885371da6198478a8ec1090a29e496390171dfe394472992471b0a4b9a60dcd011bfa34a421d8ed11bbe0bc429b8ed30cc23c547608a7909ae346468b8c1b247245d491a8e41164e3a9c99a8ffb1e02392c3e790209cc324646ef929524722ec472093351cc23ca2824cddf268a4a52864cd211a4a377c864834325524d1494a50c99a4234946ef90c925524d1494a4ba59da6198478a8ec12332426c593904917493b0e6808d2908763b4484c8e971d724612681cd211a4a4aa46ef8af126de340a8b5cd01164e4d5c8b58ec3232635346458fba9a0734046da8bf323b62f146814d0d9a02343495091931e66476a864cd0121922c9c694843b1da2377c3fc8e0118b634048648b271a5210ec7688f2d19ae336c9298f290b9a20f46218c5317ea459a796cd011e5a340435a8e0121922c9c68c8d171232334c93e8fb10f9e001c7b78ec91fae4dfc64091289e5b1ad470090c9164e34a421d8ed125ca494c3e780070b9a3b246298d9b1d723b4c84c86611e2a452c9408f2c98b7316c6ef89791a32345c5f090931a022f845938d2908763b446ef87f90f9e17349048fa318a63ae476986611e2a3b048c98b93056a2f0c7fc8ea708d2332c84c5093a0a23ec4720809d1c963ca460b909298b7316c3e780070b9a48247d18f1b18a63ae476986611e2a3b048c98b93056a415c84c8bf31e663fe262dcd011a5210ec7688ddf12f2346468b90511f62390404e8e4b0ede3ca460b883d17ea3ffc5fb8c5b26ae3d6c67e5167a1323ae2940c7212529366e9c48c7f205d494e7008d191a2e49f47d85293a5263ca29c4cd011ede372c9bfcc7118e641e293ecddf12f2392c4918f29182e20f46218beb1ffd43266ef90c925714b9668c8d1725c943266808e2b1a5210ec7688ed30cc23c5476090c91b0e3484692927d255236149bf909f1f924e24700930324a6412c6cd82b5172e36246ef928118364a52825cd171a3633c464f93572096380468c8d1719ea33c44e28517024e456c7649166a097412c8278c2d177b380468c8d1719ea33c411384131d92))) (q (q (ReplayFast.packedGroup 6 0x415c7ad90c69a8f406c7948f591a2e34846929335255238047258d1925a2460c1a18fb1000e3c6c8458ccb1a8d3d666928d2112723d6280dcd011c962ef46248e2b1a5210ec7688d211a4a377c68e8d191a2e33c4667901b213e461c68892491aca38049608d4721164a8c8c18905068639bc7d887cf000e4544752915722b24494964908d1c12338c4ce88a71d8a277462f8b9b18f62e0c8cb93691cb6402c95a4d65a4923124694843b1da2406c8c38ccf1c9638ac6928d2125524dbc9dd91831aca3c6c8458a571f99359667a8cf1033a0cdc6b28fcaa01711a49ab52c19c0234a421d909f18923b448c38e2b1bbe038c68c8d1700162d847528d7325923ec48108f191c720d0c02b8e4123063efc96082792015351e694843b1da2351c9798b832271422e694843b1da242647618e991ad149266248d2908763b4480d91871a222ef484f8fc91c9638ac6908d251bbe0bc46788dfd2492333c68c8d17042640843e78f011d4a422a924d2a926de37149dd84f9230624149248b27271a0f146c287d11d523c7c86c90db1ce60cdc71d8e0925924e4a924cd011bfa37646678d2908763b447698d1d1a2e431c7ad8cdd14ae3d3c6f792db18fe1efc87190dea1174a0c4ce908aa03734047258d251a42346468b8f0d19fa431c8b98e99277a37f49c68f012036340478690c719fa45cc74c93bd0d2e333c9248c3b1a02278c78690c714363c0c79d834326de347a61dd31d16f949266808f0d1d123ae467e91731892333c5de8d290876377c7b88fc9078a36149248d011a5210ec5de8c491ee23f2478690c71a4a34841a1868525524dbc9d08c3b1a3e37446288b7d18724ef2924d2491c82462a924cd011e1a33f48b98d85078a3a2475c8e4b1bbe462c6808f0d19fa45cc8638d251a42346468b93a1173e4aa49de8e011f623c3c924501b8f9e460c9dd92a90426408274ccddf17ba4a528c5d18b1ba24da45ca90b0a3173c348638e4b1a4a348468c8d1718764aa47008fb10f9e001c7808f1b271a415c9de8d1f17ca462a61dcd011e1a33f48b98d85078a34846928ddf07a20bc46e2927709f2310478f8e511876394a5decd01189234a421d8ed11a4a34846e98bbd25523a649d0901b1c964dbc9dd9183049e4cd4794934d1d9a38a29a6d1871e1a4d3468f90c716fa295c7818c512779406e6808d211a4a2ef49548ddf02d6406c71c86f923064c9c6908d25177a4aa480d86f92306008471c8dd3189234a421d8ed11a3a345c84f91871f7e38a42f2851708223c1c76f901523de315475c8fdf182a454c65f8cc32259454e6e9901b1c723124694843b1da2461c71485171a4234945de92a90df2460c010909f1f7e104476f90150bca3c1c8f78c551fbe330475c8e891d9227148a981271c563b4c3308ddf15e24e548238c8118c6010464c8f9327063a7c63a8dd918ae331c66e8f5aa64f3c34863934d16fa278c781932727793b367e58ecd024d4cd66928d210d3a1e3c9e64fcb999e3f2a9d0c8d525294d367868dd3260637e46fe8d1f269a4ef260acd2908763b4476986611e2a3b046ef8af11c36295c64f91db21313f7e694843b1da23b4c3308df51bfa4e0a8f7cad118fa47ba80acd191a360da430d903aa03734846928bbd2552374c6248d2908763b446ef83d11eea32bc82c9277213e461c80d8c491a5210ec7688dd31a4234945de92a91bbe0f447ba8caf20b249dc8c38c23202a34046908d251fbe39447298c491a5210ec7688dd3177a4aa46ef83d1195e416493b91871b7236d46d28e991da6198478a8ec12332426c4bc824f1c5227147838f011d4a3cfc7948beb182a4a547ff93a1072e2c9c8b59335229540568c18c091e5234447ef8e511ca6427c6d28d171a36405471390711c4e34846928bbd255232bc6e98c491bbe33047c28e3b1d3a304494a50718a2e41c48ad904ea02b377c6239294a03727148388e2922b706547df4c47983247ca660cd1d1a2e32f4660912c9fbf3124694843b1da2374c6908d25177a4aa46ef83d11eea32bc82c9277230e427c6dc8db51b4a3a644bc872d252a3efc0ca8e29138a3c1c7808ea51fbe34046e98c491a5210ec7688d211a4a2ef49548ddf07a23dd4657905924ee461c84f872d1f7e065471485171d9227147528c471b5e369474c8e2b1da6198453c8c2318123ca4688915b2036405470d9047273e01045d693689fbf460c79f8f291826440279fcd2908763b447698ccf1a22241479f8fdf1eb642644ce90c7196235a28adce31212e4b02714cd171a3638a47844e999a4234945de92a91ba6377c1e88d291c823a646908d25177a4aa46e98e2b1a5210ec7688ed30cc23c547608ddf15e2347468b8cf519e2271428b8f6f1e02456c6b28dd91bfa4e3489690c719ba33047ad936f1b6a2f9c68691c91c364ca274cce991c72093c0ca918327763dd48388fbf213e49dc65790589d3334045de8dd3189238ac694843b1da2345c67a8d1b19e23c2482785591c16461c113841306c6316474c8ea922ca3ab49c68d64995f370c94a52779e1a3a2475c90c71b4a36d46d78db91a3e3abc9de913924ed41c66908d251bbe345c68d872d1ca24a547298c191b8647cc74e8e271c7641529ddcd251a424eea920cd2908763b4476986611a3a346474f8ea124812ef66808dd3189238ac694843b1da2) (ReplayFast.packedGroup 6 0x377c578816b1b62470494a80b10e423e527fdcd0118aa3c8c629516d9a02419c68b8df919ba34748f490e5197a423480d8bbd189234a421d8ed11bbe29e467d8cf51dc20694154916d1706322439891f5232e3d046298c591c76396c593909f230e3f2444b8d85078a460c87985f126ae34cc7fd8c690706164c79451e99a02332c712908d1c5634a421d8ed11bbe1fe45b2884b033e1f443df8fd31fd20aa41f7916d170647a48cb8f41164e446472d8e9926ae3a2c5f48b8f1ee62f0c8f691829fd334047e98ccb1bf24234694843b1da23b4c3308f151d82377c3fc8f7b1e9a386c89c82cd0e62460c76d9193255624cc74c8fe90c2a48fa833cccb1bf24234694843b1da2347468c8dd122da419c624908d1ba245b463f8ccb1bf234a421d8ed11a4a348462c91871bd6310c9d08f2925524b3c96091ba9bd734046e88c7f1b0e37ac6658cdd211a2ef4694843b1da23b4c3308f151bbe42747158cf1177a43647048e7321b6374463f8c49199637e46908d25184630248c18f4d00160f047b78f6323de313464c8f47233e04f401889b3272547be6808dd1203634a421d8ed11da6198478a8ec11bbe44448f79192a13b3ca468890e321c2437c5da8b271d3235a476d8e891ef23c345ca909f213a3f22833c49d0f7e3f4c7bd8c550b4e419c5c1516d9a5210ec76881a505522e0c62a4c599a02316478690df164e3a649de508d9a02406c6248d2908763b4476986611e2a3b046ef89791a3a345c6ec8dfd199242348b68cdd1bde1a5c2f783ef22223d448c3929b26122ec48728c7f21be31c48718fe117c634448c98f2917d2310c1cb8ffe97633404694843b1da23b4c330908d22da360c6f78697222237646fe8cdd2536315475c8e9f26122ef47a8909f1f920fbc664901b1bbe0f443e887bf176242fc7a691bb1e5239048c192cf0be2371493c529b9a023744904922aa61334046f784d5123234a421d8bbd211a45b434b91111ea2427c7e483ef1b0633746648dfd1bb2406c7688ed30cc23c547608d211a4a377c1e88d1d1a32345c62a91931d723a7c9848d0117d234a421d8bbd211a45b46f786971ea2427c7e48ed11da6198478a8ec11bbe1fe470d8a5723063ee4499929aa6133dec3df8b6121ca35cc2809051255237149d093089bdf3404846916d177a34a421d8ed11da6198478a8ec11bbe1fe46f78a1b12323da48888f511c36295c398909f2306464c7e48fb912662fa494d4f699a0242348b68d8319ba33246fe8dd920362ef4694843b1da23b4c3308f151d82347468b8a1b123244447a8909f1f923da46808d2908762ef4624908d22da286c8888f51213e3f2476891871232360c66e8cc91bfa406c76986611e2a3b046928d211a32345c63f8dd10a02315495591931d724d7474f8d5b18ea31c498e8cc91bb2377c4bc87f91e02457c8d88d111c824d24794531d80161f3c7e6931d1c824e8482892a89ed3439491587d10f7e48248d88fcd18aa464c7208eb9263a3a7a6f7cd01211a45b466e8c49199237f46ec8bbd1a5210ec7688d1d1a2e46d479d87d11cea439463f8dd121522df4871909f230e34447e48bb11e514a6e94d8ea6a63b377c1e891ef1e524b3c6e2930989f249e66d79058a3df25e43fc9349872e4d226c1ccdd199237f46ec8d1d1a32345c15b82a918be0b1424e8f391e0243941e08d5113563dea846cc49199237f480d8d2908763b4476986611e2a3b046ef8af118ae42348c18d83176a4a9470d84ed23de0adc93c8eb91d123c348c393091a0237f46ec8c8b1c0632246e8931d1b9648aa984d19318f60d5c98451ef9bfa3764694843b1da23b4c3308d1d1a2e3abc74f8f0d1d72461c62a8e031ba2225c6f791ee9b07340484691831bbe2bc480d8c4918ae2ef4694843b1da23b4c3308d831a0242348c18c491a5210ec7688ed30cc23c5476082b71ed2340462482b71bfa34a421d8ed11da6198478a8ec12332426c6ef8d1d1a324de46808be7203634a421d8ed11da6198478a8ec11bbe2bc43fc82c5093a3c049c6928724123a9c7998b9124a14de66a390611d4e32049bc4f69993e3da468082b71bfa34a421d8ed11da6198478a8ec11a3a34646a38c5f1d4e13dc1c88bb3232646a49894d839d5e3a7c7868eb9213e461c8cb8f411ef23f2472d8d83230a2dec1e29248a4f334048cb8c551cb6374493c8c3ca11b34846928ddf15e2406c62b8be7199237f45de89791bba423415b8ce31cde24cc2b582c526f6471c7809283042606c47208bd71e51338e6808ddf15e2406c6ee8be71bfa34a421d8ed11da6198478a8ec1056e3da4737508d9a5210ec7688ed30cc23abc74f8f0d1d72427c964cd651f913da6162849d1e024e347b492872412464a737cd011a5210ec7688ed30cc23c547608ddf15e2347468c8d4718be3a9c711828b238d35966808ddf232e3de472d828b230a2e549a0516d9a0231245de8d2908763b447698d1f21323d6c74b8ec3213e461c75c90c71f924e3450d83c51b0a39d40078bb11e5249248c190f322da4d5a879cd011b0a0f146ef8fb91ef22e3c8798b251ee5492634b8cc91bbe4c749b48b952161351e68e8d190eba41825d8cddf17624a5280dcd2908763b447698d251a42346468b8e4b20363ca4968933523064aa41a18e011f621f3c0038f011e363d646a38cc9271a)) (q (ReplayFast.packedGroup 6 0x4ef491090bca1bb340470091e31a32345c82887cf000e17347b78ec918a644647d58c549aa334048f1908d1a5210ec7688f0f1d9e43e468f537f93964a526aec32b2529478e680908d1a5210ec7688eb91d123c34767909f1da619846928d211a2e478c6ec8dfd160235749bf8e9f1aa23c3c954935d2132337479d923b1e5217ec8d987d11e024374889800b18fe37446e990e11f92438c68891871c5a307472593bb25b6295c8c14c1d9b8a36bc6908d251bbe0f4460e8e531ca22b346f0900d230638e45758f16a3c734a421d8ed11d723b4c3308f151db6478c6808d2908763b4476986611e2a3b6c5f2908d1d723a247868ecf1d8234846928ddf15e205ac68e8d191a2e05fc1b788e525b237d47d18d011bea34846928ddf02d63ecc8468d2908763b447448f0d1d9e23940bf8be51da6198468e8d191a2e3a84665911123ca340466e908d1a5210ec7688ecf11ca0dbc0bf8be5213e3b4c3308f151d8234846928ddf0ff2347468c8d17058a127479c92091cca43741e081dd23264aac7bd8f4d1c3626ac8c18fe521ca461c65f8cbd1c523f248e78fb91f0a3a9c2be8d0f20a248fc95481c91d6d479662f8cb31c3a1e5c8f28eb725fe39047cb92a89f47426492c8db1184e3874720929506564aa482887cf000e3e8c90491252326317c7998fd0a3c74b645f2908d1a5210ec7688e891e1a3b3c6ef816b1bea478c70e8ff523ca3adc6f180071e364bcc9678e231e513fd68f18d2908763b4484c8e1d1bbe05ac92c523b9b5e41846c58c132529362e99a8beb1a4234946ef83d112f24a546c589cb1b8648ec7fa8fff20b244041938e511ca636fc97490cd177e2e148ee50619a024cd45f58d2908763b4476986611e2a3b048cc909b1bbe25e460b92951396370c9a18fff07b606ac8b5535d9bbe2bc49b78c569aa334a421d8ed11bbe2bc46688cd521323ca47ac8c56a6ff4234694843b1da23a247868ecf26fe3324787537f9a024234694843b1da23a247868ecf1da6198478a8ec11a4234946ef8af125523324741937f211a34a421d8ed11d123c347678b011aa20adc68083cf1e721f448468d2908763b447448f0d1d9e3a0c9ae8d5d1bfa3b4c3308f151d82347468c90611902437c64591931a06360c84c4d51856e35429bfd1832776360c84c8be71b6a2f1469f8ea69d0737f40d68bc11d06351a9aecd01160237f46488c8f12223cc44948f011782372a6aecd01211a34a421d8ed11d123c347678b011bfa3b4c3308d211a4a377c5788cd31e1e4aa46ae8d01211a34a421d8ed11d123c347678b011e760b346908d25211a34a421d8ed11d123c347678cd31e1e4aa45808dfd1bb2427c76986611bbe0f449ae82cd19ba347468b8929033e35bc7b790e526fe31fc6e890a8a6bb3cdc9ae8fc911da2c5c8c18fbf27764e646c18e9ea6bb34041668cd3160237f4694843b1da23b4c3308f151d82366c7eb92ab19024d7493d800f03ee39d47348d5107de3dea93dccd316024dfc85e8d5a9abb42645f38db526de4dec74a8bc518ae386c7288e9f1ca635746808ddf15e2334c694843b1da23b4c3308f151d8234fc753927b217935768c188ed1aba353c83f89111e6240b451a4d4f9a0234a421d8ed11da6198478a8ec11bbe3a346a792ad230e46a415b8f5ea73336bc42c8de09e1f2c046fe8d191a2e1cdc4d490511e1e46ca6cdc7312445388e28f92949bc72f946908d251bbe05ac68c8d1723ca3adc72092a90e6e41428f1cbe51a4234946ef816b23c637d47108be5211a34a421d8ed11d123c347678ed30cc23c547608d211a4a308c68e8d191a2e1cdc6f18df51a3a34643e78007224a3b2462f8d47055234047d18d2908763b4476986611e2a3b0490492ab1c462f946ef8af1213236c48df87171c363ccc6cd93569bc73ec48288e4b013a39047948bbd21321dbc8c18de3180a4e647508ccb18be3ce41e08f7b1fa6486a8f1d2a91b724a5419591e2a54b4dbc82e4de39a32345c8288fb1013a3ca460b8de2a7334234694843b1da23a247868ecf1da619849cc9186977b2f946ef8af102d636c48e080b11f29378e6ef89791a32345c7248fb120a2392c3b792cf1c82460c6f18f28a11b34a421d8ed11da6198478a8ddf02d6347468c908d177a3404952908d203634a421d8ed11da6198478a8ddf15e231a48f68edb22962ecc8cb88171ef2396c63b9356977b422c6fc8bbd1db62e0c5f282a9252a3fa43908b6123ca3f149a74bbd9a024a948468bbd1a5210ec6ef91971cb6461474c914b277a205c7869357213e2e3c67752a59a02423480d8d2908763b4476986611e2a377c57892a51a024234694843b1da23b4c3308f151d82377c68e8d191a2e33746fc906723d2439465e916d1fd22d841e08fc51ff634048b68fe900163dbc8338d171bf2337468e91e921ca32f48468bbd189234a421d8ed119121cc48fa920918b242945939119213e461c5c18fc9112e465c8c18e5b21e64d5a7fdcffb1d723b6c5c18e891d32317c82f8cb31e1a38742f792ab1c2e010484f8fe1247e4d5c7df86150aba42da952d08b18ae31a46b48edb22963a7c1cc8df523da351c5d98dd11e723de451a92a51c364e928f6d08d203631a48a58b271a5210ec5de8d691d123c3484f8fc9078a3b4476986611e2a3b6c6ef9369172a36048584c6997ce) (q (ReplayFast.packedGroup 6 0x4162839ceaf1d064ef261acd0102fe42f47948aeb23c6465c72d91851a5210ec6ef816b1b0e37446e98c5526d2157c4f18c35172a41cc49493571e023b9c8d590b11c4e07d48198fc918de333c84f8e8a9eeb370c9348e4923c64234694843b1da2377c1e88ef91d9e3c349828f751a02478c8cb8e5b230a4234694843b1da23b3c9828ef91b8649a457d91d31ba2374c62a8fc903ea444a7bacfbf1eea34048f191971cb646148468d2908763b4476793051e1a3be46e190bd1e5234846928ddf1a2e1cb47288e53183247cc6cc83db03ea4ef48c48fc919aa286c9b98dd324c61f427bacf75201e4dbc6d28daf1a3e3abc89c9390a3a7392485e8f2923c6377c1e8927720b2392c9b78d1f1bf2336489c91d31f9949a668091e3232e396c8c2908d1a5210ec7688d211a4a377c47692690d0a0e1477c8ecf1b8a3efc8da872d252a39440fa8c471ca546d69828f0d1c9242f47948ddf07a23dd48078e4b26de36946d78db924ee347c75793bd0a0233647e681ad00163c048da50bd9a02478c8cb8e5b230a34846928ddf1a5210ec85e92a920fe463c6808d211a4a42f49548c5323c6465c72d8e191846377c6029357199a4ba46ef89792202304c94a52e99ca2394c97492d31c7647549b4518fa306463c94a507f9a02348469290bd25524cd48f191971cb63864694843b1da23b4c6ef8af120fe31547a08dd1187a2fdc9ab8817067230dc68091e320fe31548cb8e5b17ee4d5c19c8c3d102e3d046908d25217a4aa499a8e45211a3864694843b1da2377c5788cf519e22fac9b28ccd117644647978fed16ca003c44b90d91ade3bbc8a78e0724263f5c83a8da51bf231b45e290371e4130de8c18ccd22323cbc6ee800f1c7635bc9749213274a394c6fc8e511eb61b9c21a8c371d5d3c867678d1e97ef34048f191971cb641fc62a8c3d1e82348469290bd25524cd46298d2908763b4476986611bbe25e40b58c231c2a2fdc9958f21180a48ec8c18ad124ae37e486793911f39495e68091e3232e396c61e908d1a5210ec7688ddf15e2495c767918702fe42149b890991bfa35a283fcd011a42349462991e3232e396c611907f23063c0c680907f23c6465c72d8b7b1a42349485e8e451f5609141c68a351cd245a47fe8f5326b64422781cc0526ad3d4e6fc8f52a0ff34048f191971cb62dec4f1907f1a02478c6439369232e396c5bd855f1a42349485e92a91a5210ec7688ed30cc2377c578816b1c2a2fdc9958f03247635a49de921d1eb611a49bd507fa6ae205c8cf907e9e432fdc60b8f20a17b34048f191971cb646146ef90bd177a321c9b48d81172a42c46cc92949ae334044f191e3232e396c5bd8e01102e41fc66b92e4977b34045de8e0118a6478c8cb8e5b1a4234946118c55187a35c468091e3232e396c62a8c3d217a2ef4629908d1a5210ec7688ddf02d63464568914502fe31946318bf1184e3b3c6d58f0d1a3e4af475751459a02478c62a8ad11c02374498191971cb630f47018f41230a34a421d8ddf1a3a345c8a2902f1252067c1c68f6f21ca39a488c8cb920ae4d5c7a4924f1a3d35c68c18c051ae24d5a85ecd01177a38048f191971cb6347468b90bd23063c3c6ec92391a023c3c5de90bd230639b47008c5323c6465c72d908d1a5210ec7688d191a2e2dec4f18a1b256241447d889a90ede3b3c5fa8d1ea47331547018dd1187a2b448728a1b033e488a787cbbd217a460c73691e3211a34a421d8ed11ad2452c9de8f0d1d9e05fc7878d2908764ef4786909f177a42f48c18e6d1c02314c6ef8dd126063f2491c92949e1f31546808c5323c6465c72d8d2908763b448cf89e321322fd683f8bf503564d5a736cd011c02478c8cb8e5b211a34a421d8ed11da619847368e0123c64234694843b1da233247878ecf23124c1450d914525a23152736cd6922964ef47368f0d26ae3b3c8c3817f1f5a31549b4855f233e3cc4937905f14694b464f18f02a17b34045de8e0118a6478c8cb8e5b211a34a421d8ed11a42349461190bd1a4234949688c531bbe25e460b869517d63ffa85ecc0526ae33347368f0f1d9e4624982935b217939b666691e3211a34a421d8ed122964ef47868ecf230e154463d935b255e31540078d6f242535c69098d7122312ef6629908d1a5210ec7688d211a4a377c4bc873706863b3c8c18f0d25a22ef49de8e6d17ee48a43c4929e9cdb34048f191971cb64d5c8468d2908763b4439b8ecf260a0d0c8c18cd31cda34048f191971cb64d5c6698c530d2a2fd46a84e6d9cda46225decd211a4a4b448f193051e1a314c6ef816b1a3238145de8eaf1a3e0e643ae9139257939b673690bc98a734048f191971cb646148468d211a4a377c1788d2908763904711929513964aa45f58c531c721cdc0a883431df2460c7e492d122ea4884914935698a734046908d25252a272c9548beb1c02303c7118e4123c6465c72d91851a5210ec7688ddf15e21fe468e8d191a2e41443e780070b9a3b24629911318aa3d047018dd1273e3a0490990e51c3644e48c193571bb21e245c78d691fe242645e68e7ea22734048f191971cb646146ef8c8726d236045ca90b0a4534234694843b1da2377c39b815106863be47678fc923063c3492b93051f724ef45dc9228a4434234694843b1da2333486e873723123b3c63d8f0d260a) (ReplayFast.packedGroup 6 0x377c70f8d9b277a3c3484f8ecf02fe059497a8c5526d2157c7eb91e31c3e3dd46ae93bd227240aa7ebcfd71252067c6b78f6f1e023a947738cbb212a4d5c7e48fb924d2460c7ad8df91e7d4bd668091e3232e396c70f8f751aba4ef47868d691c9234a421d8ed11bbe2bc497a8e1b22720ce484c935726de476a97acd011b3631f470f8f751c8239248f191971cb635e485e8f29230a4234694843b1da233ec67a8ee1213e3b3c0bf816525ea3f246c293712306267c9769295277a303c8158d331bf238ec97c537182fe31f46e8937124ca225c98b92309b37340470f8f7523c6465c72d8d79217a3ca48468d2908763b446ef87f9199e4bb49de8f0d20563b3c8c3913902fe366c8cf8929071a31547a08f6f1cd244647e69357162604d45f48de92305387e6808f751c82478c8cb8e5b1af242f47948d2908763b446ec8dfd19aa286c8d983cf1e0224a470c8e1f221234048468d2908763b4470f8ecf23c6465c72d8d79143642f47948cd51bfa3dd472091b31e0224a470c8ea9066e12f419f8e491a4a34840b293192062422463693711e623152884d18722124a9c7018dd122154426884922318a94a9e6808e1b23c6465c72d91851bbe31549b489e31b024a9c8c14e1f9a02478c8cb8e5b1af2286c85e8f2919aa37f47ba8e4123663c044948e19079e3ce470f8e491bbe2bc47868c351a3e4dbc62b4e199a02465c72d8d792272366a7bacd0123c6465c72d8d79217a3ca48468d290876347468b8f751c7238646ec8dfd19aa286c6da8cdd2272366c494819f071a3c048728e691aee374c7e68ef91f922c4c4cf91829b6b34046da8d0123c6465c72d8d791c32286c85e8f2919aa37f46ec8f751c724234694843b1da2347468b909f1d9e17ec6bb87d11e023aa486c8929097a373c34b92ad1ba63cdc82290e5194234d2956c5fb1c7234a421d8cf11f92381c4cf8efd15d6460a6dad0bd1e52386466a8f751c7236d472491e3232e396c6bc908d1a5210ec7688ddf15e240ac68f936f18ae2f9c9568eaf178a3a0c81c91889b9f38e421d8dcea05736d472491e31a5210ec7688ed31bbe2bc47868f5b26de32bc8154dcf82ca42548188fc911a6373a70ccf751c7236d4724908d1a5210ec7688ddf15e205ac70c8ecf1e1a4ef45f68d0123c64234694843b1da23dd471c8db51c323b3c78691971cb64ef46bc8ddf02d637e489c93911c0a3aba5f6cd1f26de2fb47ca80b120b936d66d28db51b5e36e48b14e199c3234048f191971cb635e40bf8f751c7242f479491851bbe05ac89c8d9b12523dbc9528db9252a370c8d58d4319b24d5c73c8f70a54b34048f19139232e396c6bc8f751c7205fc6cd8df91c4a458c9de8daf1e1a427c66c8dc3252938667ba8d2908763b447698e191a0239248f191971cb64614694843b1da2377c578816b254a4a5468091e3232e396c6bc817f1eea38e485e8f29230a34a421d8ed11da634846928ddf15e205ac6e191ab1b324d5c8f988bb26b6381460c8e7b18aa394c0078dd1067239446b7912f1d2a3daa952cbe5252a3e546a180b1230e4a9468f4e19a77a3d6c68091e3232e396c9de8f0d205639249b7909f1c7235e485e8f291c3234a421d8ddf15e2333c81c8ba1178a4da45f98f2f112e2a3c5ce9182995f2f9c5e290399a02478c8cb8e5b1af23d047bc935b24d24d5a956cd011c924dbc6908d251bbe2bc4956502b9a0239249b78d2908763b446908d251bbe2bc48c392ad9d2a2f9c7288bc51ca64ab47bc4d9b9bf2366a66ccd0123c644e485e8f2919b23dd471c91971cb635e46ef83d11a52346468d838d146a39a476f8fcd1c9640ac38c8fbf15f6234c81c4f759a02478c8cb8e5b1af234a421d8ed11da619846ef83d11a323dd48c193bb195e40cc82c8da51b5e36e493b8d0123c6465c72d8d79217a3ca48468d2908763b447698cd51436483c7678e831d5e3d6c79d8bb918a9483e68091e3232e396c6bc8a1b1e1a347c7578c35035a483c1625277a77a35a47ad8e9f22721d741cc92bca2c734048b191e3232e396c6bc908d1a5210ec76892771a02458c8f191971cb635e485e8f291a5210ec7688ed302fe4e5466a8e831d5e3d6c89c8d9aa72b34048f191971cb635e4694843b1da23b4c33093bd1ad23d6c74f91390eba3f5a93bcecf1e1a347c75793bd22721d7450d8fd69b37366c7eb855f18a9458e8f190bd1e524234694843b1da23b4c3308929071a3c048b18e69186a3c347ad8ecf19b244e47bd8d771d4235a261acd0123c6465c72d8d791d5e4ef40d68d46a4573c049154f759a02478c8cb8e5b1af23dd494a52699c92377c578936f08d2476a7bacd011b8640cc7ba9269217a3ca48f191971cb64614694843b1da23b4c3308f151d82377c0b5817f186a49dc84f93951a0242f47948f7515d6370c93491e3232e396c8c28d2908763b447698d211a4a377c1e882f115e236140fa8f1f23e6333c71d8c3f1e2e394c7288e9518823d6c6d78db920e54e567e493951b9a46ac6a18c9f25ee461c97a8c549b9b34a421d8ed11b9a05fc85e8f2923c6345c6fe85fb19aa4c0c8d98c550fa20f3c4f19263221149de9348f75186a370c7248ddf07a205ac786927723a63a2482c875d18d64dbc7578d1f1e0a2f446b453959bf2336489c8b131f9a3cf49ca50339c92377c1e88db526de))))) (q (q (q (ReplayFast.packedGroup 6 0x37dc66e9187056e47ac89a90af1baa4aaa5d5cd0117562ea4694843b1da23b4c3308f151d82466484d8ddf0ff24f1c83593969b0b34048468ddf0ff2361484f8f0d19fa3a4c74491731d723f6496a8d011b0a427c786908d1d263a2475c8fd923c636dc9de8dd91b5a3abc6d292e31a3e337468e8d171ef23d045d9905f215e361c22b8dd69fb334042f486f11ef1478e6808d85213e3c3467e917323c6377c8468e931afa09b46948fd918ba3404846909f1e1a3a4c6ef826d19fa45cc6be90831c2e4b8c68f8b8f218e1fe45f4906b2242418c6d18ef91c264ef44698eeb0d2e159c92f52e39a023c3467e9173171e42347498ddf1b6619bc9714d859a024234694843b1da23b4c3308f151d82377c13687f91f92361459392051afe2e945f98d85164e34846928ddf02d638946d28df71bf6452c9548bef1aba4712712cd851a5210ec7e48d011c4a2e949e38eb9211a34a421d8ed11da6198478a8ec1240a2c9c8638f0d1afe38546908d251bbe05ac13687f918462fa492a8615258a452c9238dd919a22ed42f481d12766418c7c88e9f172622a48c391351d9e3a8415b92ab1c023f6a5f9cec317e636cc337908303a22e247b68ea6974b3404694843b1da22e9299acddf07a24cd49bf8d6c9b0b34a421d8fc91b0a2e3c6ef90b103ea4a52830cd251a4226a42fd90609c03380c780910b0016326c7bd50619e52418495451e19a024234694843b1da23b4c3308f151d8246646ef816b21ce43a492291e111d23ef27bac8e92305461682f83cea3c734048468ddf1d26352c0fa9294a11b34046908d251bbe1fe4694843b211a478c8cb8e5b230a35e47ba92a91c02455c67d817f102e319477c93571a8e34048f191971cb635e467d915714364ef46ef816b1f65351e7578d471e720774828815106863f248c18fb91a1e3de267dcd0122ae478c8cb8e5b230a4234694843b1bbe33ec67a8ee1208a361c6e88dd318aa4da466d9357256234048f191971cb6336c9ab9185208a37449b48b951ba634846928f7525524234694843b1bbe1cdc1a18ef92306364c7e452b1a0a2001c9588ec9230638649988cff17c2340467e8e891d72461464393691b022e545bd8bb51856465421d8ed11a2e34dc5f58be517ce2fa46b49357050e141c79493cf1d2638cc044934121823e9c34b8e3b1d62427c76791871f924e1c98582fb24794cc67dc91c72661336e8f190451ba231545da8dd31a4234947ba92a9211a34a421d8ed119b634846928f75255242f4794873707fe437266dcef91d9e3f2466d8d6523060d0c6b84cdb9a02478c8228dd118aa09148cb8e5b1af242f47948cdb1c2a455c6908d251eea4aa4700908d1a5210ec7688d191a2e347c9e792cf1ce24ef45b08c511ae6390481051c7972a34846928ddf15e20a2c95190c1238e032c08c93cca08b34046908d251eea4aa48f191971cb635e48468d2908763b44822873702a20d0c77c8ecf23063f247918d011a4234947ba92a9208a0d0c8c191e3232e396c8c28ddf0ff22ecc7bc92131a0234846928f75255241141a19183211a34a421d8ed10e6e3b3c8ab91e3232e396c6bc90bd1e52377c5788cdb0672446400781f71ade39a49d28eaf1f9a4d9c68f4f2398aa2ed46b28f231a3d3f369678fcca427343c9ab50459a0234846928f75255238048f191971cb635e48c28ddf0ff241443e780071d9241142af8c551e82484c74093571a1e460a828cd211a4a3dd49548e01217a3ca468c8d1720a202747d851579a0234846928f75255238048f191971cb635e485e8f29211a34a421d8ed11a32345c68d8cf11e1a3b3c39b817f07fe41443e780070b9a455c7738ec91cca40bc6808d2908763b4476991e31a4234947ba92a9211a3c347678737232e396c6bc817f1a32345c70090bd1e520ffc82880071d9238647ad909f1ba2374c62a8fc9176a4ac46b29182a05f41148178c6d0abe40c481b8c5502ca32747078e069eeb34048f191971cb635e48468d2908763b4476986611bbe0f447ba8d5d1c3e3cec6e88ccf1a023cec6e88e031eea39048f191971cb635e485e8f291bb237f466a8a1b245646ca667d3bd1ad23c3484f8ecf199e23b44f68b1711ca44e48c18fc91f7e4eec9cc8f86999f34048f18f3b17663de470f8f751aba465c72d8d79217a3ca48468d2908763b447698ddf07a22bc484f8ecf11da27b458b91831f923efc9dd9399199e37747ad90729e77340470f91e3232e396c8c2908d1a5210ec7688ddf15e24da46c08b951e76386c89c86852182460c19e8d3f2586347a79dd1e318aa2ed470f908d1a5210ec7688ed31e7639247868f5b213e3b3c47689ed2592460a724cd011e76478c8cb8e5b1af231542af93691c3e38e47ba8d5d1c82392485e8f29230a4234694843b1da234846928ddf05e24ef46fe8cd5143646cc7808ea912520cfc19b8e4f1ba6492c68091e3232e396c7ba8d5d277a37f485e8f2919aa35e450d8e4123660f3c79c8c351c92377c578936f18ad492e68f8ecf249623b484493189e7734048f18c551eea35748cb8e5b1af23cec68091e326d2315470f8e39232e396c8c2908d1a5210ec7688ddf05e2427c76788ed13da23948c18fc924963ee472393569e773c349de8a1b1e75387e6808f751aba39048f191971cb635e485e8f29211a34a421d8ed11da6) (ReplayFast.packedGroup 6 0x37646fb8fdb0ec63f245a58fa11b5a34f48148e1b01f636446c79183252a3e4497292a9159a23043878e512686394c7138dc1190638ec9c489c51d8d4cae9238ea724163de45ba8b77172e35f46268c4f26ae42c49878c28a2e73c3467e8e931d1245cc75c8b971afa3de472a90b1261e4ef2614cedb241a4f2c61452099a022eac8468d2908763b4476986611e2a3b048cc90e721d232ac6a9919726ae4f2c3358c7901924bec96c53b99a022eac694843b1da23b4c330919726d2395472d914b1ad24d5c74f866b277135fe5da8d251a4235fc7c88109061e460c95490cb208737ec9724f919a4234946ef826d1f223d9470d80fb1b4a36ec8c192e525514e9e6908d251bbe09b4694843b1c723e4407d9183085e14e47e492a91afe4e9a947cd011756465c9b48e5b151e35e494793569e3734846928ddf04da38e431a8f651b764aa27dbcd0117564234694843b1da23b4c3308f151d8246646ef826d1fb64ecc8748cab1aa63edc9ab53b39afa03ec9d94fdb9bee34a421d8ed11da6198474f9241056e0b147808fda9d973404694843b213e3f2417d8e2b199633745d58ed11da6198478a8ec11a2e346c2f28a031d96271428b8e651ede3c0478d87f52196410c76d8dd91bee3bac7ed8c831e9a482459b8dcb232631c483e50cb975634a421d8ed11da6198478a8ec10396432a821cd211a4a377c0b58fef20864aa4589932b1e512eae680908d1756439c8cb8e931a5210ec7688ed30cc23c5476092051bbe1fe45f4922527a23d6c6c28df71be24b626c2cd011b0a34a421d8ed11da6198478a8ec1233242345d58be91aa648949028b8f1a4234946ef87f91ee6460c07a8e9327a23d6c96b8e1b170e42c46cb8da121d63c3484f90e7232e3ae41e88d171a3633c482a8cc120a54156113851720aa3c2471c829702e21f8c7df8ecf1c164aa474c93ad2742403c76d849d10b249025f4cd01170e42345d58d2908763b4476986611e2a3b049028b8f1bbe36048584b879a024234694843b1da23b4c3308f151d822eac9028b871c4e2fa47498f0d213e2e3c6c291991bbe1fe468b8e1526964ae47788f191d9e47845d08f73178632ac6a990eb230638c40d582b1025603d489b8f2922b23e043618e2ea3c334048468bab1d263c34694843b1da23b4c3308f151d8248145c38ddf1c2a4ae47678be9244a47848374e159a024234694843b1da23b4c3308f151d822eac9028b8717d23a4c786909f171e362487391971b0a38d46ef87f9230e38543e18e9926a23b6c78c8d27244a3a345fc90631a024234694843b1da23b4c3308f151d8246645d590e916f611fc6648e93103611a48c18f5b027a06946fb8f88a0c7418c8608ff91b2a23341f08c3f21993856680908d17563a4c7868d2908763b448c38ed30cc23c547609205171e439c8cb8d851c2a46646908d251bbe1fe46118ecf22fa2e845da92d727a232ac6a992271c363d6c9d68edb0fa23baa8becd01211a2eac7498f0d1a5210ec7688ecf1da6198478a8ec1240a2e1c5f48b8f1b12361471a8ddf0ff248945fc91e120c63fe446683e1219a45f492e4c3f987e469a693cd01211a34a421d8ed11da6198478a8ec1175648147138b8f1b0a46646ef87f91a2e346c5d092d71aa643ac70d8a8f18fa414c28b9054a3c334048468d2908763b4476986611e2a3b048cc8bab21d2439c7468b7b244a2ecc7498d191c36206c23491831eb647841cc841725793fe65fc8be90ff23fe483190c1119a43348b78d26975734046c28e351c2a42346ef87f917563f64694843b1da23b4c3308f151bbe4b146a5930f1db634045d58d2908763b4476986611e2a3b046d186f11d4e287c8c18eb90cde42646ef92c51a96389c7448f0d213e361470a87f91bee1a5c89a92bb26963b3c78c9061085e159c5978efca26b34045d58d2908763b4476986611e2a3b046d186f124163a9c50f91831d7219bc84c8e1b258a2e3c7448f0d213e38548468d211a4a377c3fc8c23230e44d423f8fbd17263aac7674fd9a78e3f647bc8ba5176635ec5ca90c11a962fa48bd8ff91ec230448b791d8a61f377c6cc92949b4734045f492c5171e3ae47448f0d213e2eac694843b1da23b4c3308f151bbe2bc43fc8d1d1a2e3fe46d190631c623b6c46e8a451bb2332478c930f213233746fb8fe5230e425c75c8e891e1a34a421d8ed11fca461c5f48ddf15e24b145c787f920c629149879099213e237478c88cd1c263b4c3308f151756368c76d8d4b1afa36246c28e351c2a38fc5c98bf92182433460891d8a12f460c49987891d9e3ca468885fb212e0cdc3138ea9225a438c74d51d9987e47640fd83e1234a45f46ca91de972734046fb8cc9211a34a421d8ed11da6198478a8ec11a4234946118ea7241644d40d2813d1f113f966808d2908763b4476986611e2a2eac6ef92c51b463b6c75c8be915e22e3c3fc9063148a4c3c84c8df71ff238c46a58e271d123c346c28e151d824aec8bd8fe51d9e3a9c8c190610ace1a5c2178efca58b34045d58d2908763b4476986611e2a3b046ef87f9174a491c5f492c4975734046c28e15211a34a421d8ed11da6198478a8ec11a4234946ef8af10ea605ac13687f91846347468b8bb50bd22eac75c8e891e1a2e4c6ef87f920d52e4e5938ba524aa3f0c96b8fa11db63b0c5c98e9f1bb2)) (q (ReplayFast.packedGroup 6 0x3b4c3308f151d82466490290e9195648946a99357173e31e4694843b1da23b4c3308f151bca326c76a8c7c973f2e7c76d91c11a022eac694843b1da23b4c3308f151d8246648468d671db630cc6ec90e926ae31e445d8ccd1c063ae46ef8af11a3a345c7808e75001e42b463c8e031a5210ec7688ed30cc23c5468e8d171b4a36c476d8dd927563b52856d0ad20f235046f98e1b26de3a7c10d91caa38339f49218df326ba3a7a611cd011b1e2eac8468d2908763b4476986611e2a3b048cc8ddf1846439c90290e91d2632ac9128d53232e4d5c7868f5b1c06333433588bb238234048468c231d263c3484f8d2908763b4476986611e2a3b048cc8d53175643a49ab8c79199a363c7ad90e7232e489465592051bbe345c2a892af001e39d49af8e2b246e3f248758a8f1a09470692789b117ce43ac8e08da51b624d7c76d8dd9221547066908d251bbe2bc48e091bf2546386c7f691829c5738ac694843b1da2377c57889b117ce4704725936f1eb23ca41ff8fae984734046c78bab1a5210ec7688ed30cc23c547608d211a4a308c6258f1b1eb636cc94b92471d4e482c7bc8b7516ee36246be9357217643dc66688bb0ffe36f43358ccd1d72313c6268d7d16e64a5c6d98d2908763b4476986611e2a377c1368ef1172e493c8588e27261e3b6c34b93671d3e46345e08df31c360f3c7808ed520be31e48534dbda30e154463d92af001e39d46de8e2126ba3a1496c4dbd9d7236f4694843b1da23b4c3308f151bbe05ac74f91fb178244fc76d8c27181a4a5278dcd011b1e312c5d58d2908763b446ef875304da345c68d8cfd1d12431c9ab8eb9164e333433588bb1ef24da46be8c791e3634045d58cfd26ae31e4863866b199a2c9c6ef816b04da15449578b65001e39d47d98d01218e2c9c6be8bab19fa4d5c45d8ccd213e38ac6ef826d1a522f041cc93bd227636dc7df8f6516724f148c14fb39d5e3ecc9d993bd2412460a78dd187249e2e5c78d8dd52162389c987904f277a27147b78f0120f22f0470d8fa11d5d4d9e6ef8af126ce4d748c18dff135218d406e8efca4131a5c9804c4b9a023c3468f8e89252e312a6c7cd8f24124ddc68091731b1e48246658bab1a5210ec768909f230e4a3c8b98d2908763b448c38d8f24123b4c3308f151bbe05ac68e8d191d2234048b98d2908763b448c38d8f17563b4c3308f151d8237dc9858d8f1d723f6c8e191731a5210ec7689187213e48246658bb51f6e16fc8c193a71afe3b2a8e1cd0122e634a421d8ed1230e427c6c7920919963b4c3308f151d82377c3a9826d174a491c0e88bb51f424e9c07d8d7f1d96460a985cea724161a5c98593569d233b6c96c8db71d22470c1548df11c46357470e8c5f1e523f146888165259e3d3a947d1971ef24a3c72d8fc91af24d5c45d93cb1c2e25942df8fbf277241a46db8e1d238541a663d866b20d14f2e9d38d7ea61722ec9854d8f9a0245cc66e908d1a5210ec7688ed30cc23c547608ddf0ea605ac68e8d171b1e34045d5908d1a5210ec7688ed30cc23c547609199279634045bb8b7522e62eac694843b1da23b4c3308f151d8234846928c231afa4ddc76791871d323954753920b1ef231346278c2926ad4f2e87390e91d2632ac6a9919726ae3c349e58c7d1d9d363e5939205174a491c86393c724aa3c3475c8edb1d9e461c6ec8df71caa361c6c790af1e72490445c927e98fb3a6476d4e55999634a421d8ed11da6198478a8ddf04da2ed472a8eb91db636ec7b28a971cba410a72acd0119962eac694843b1da23b4c3308ddf04da34648cb93691caa396c63e914b1ad24d5c06490431eca36b474f839925f5397686591829b7737dc6658d2908763b4476986611a4234946118dbb1b5a4aa47508e9f2482397479c8f290782310c7a68c092305410e6928d211c7211bc54b92a92086460a9bbcd011756377c0b58d191e1a4ddc9828e8926ae3ae47bc93691caa31e406493bd1b6e3ecc8e18eaf1c3a4bee97d8c63257945ce680908d1a5210ec7688ed30cc23c547608ddf22e62f1c680917319964234694843b1da23b4c3308f151d822ed46a48d0122e62eac8468d2908763b4476986611e2a3b048cc8ddf245a34046ef8b97176a2eac694843b1da24aec6be8ecf21623c345be8f5126ee4d5c9e5930f277948b687390e91956354c916919726ae3b3c9e58edb17ba4a526a4cb27240a2e947a893c703a23b3c6a48edb1bb237dc9a28d011bee4f1c75c8ccb1a5210ec7688ed30cc234846928ddf01c609b46dd8dad25523a8474f92411cba3ce479483c118863dec7a68e1b171a460a9a2d34525292f1e91292471ef24aec75c8ecf178d4d1666e8d211a4a377c68e8d191a2e4d1495491e71b42361c96590e51c82310c2e68f29259e40828f3cddf04da3d948418e39152e386c97291829a9334049e38eb919964234694843b1da23b4c3308d211a4a377c0b5826d1a3a36dc94a93450e42352495491e71b4237ec70e894b210647ac7508e1b263d45ce6808bab211a377c8b98d01175634a421d8ed11da6198478a8ec11a4234946118ddf24124cac904909f1a7a2e5c6ef8d7d21620f6c94a4d3d9a02332c66e8bab211a34a421d8ed11da6198478a8ec12332426c6908d251bbe1d4c0b5826d1a2e346c5939205174a45ac9e381d124aa3ae49d38edb1afe) (ReplayFast.packedGroup 6 0x42c4713910d1eb63a5c863935706ae31ec6648dd91a4a34846268c4f050e22ec7ee87c5001e326473a911d1cfa490c5f18d111b4a4aa46c58f28a2d745ac7618357152636cc5f392cd26f640645ea8e4b1bfe38e47948d11203d44366bd8d211a4a377c578910ca1d334046af8d8f241a2ecc5d5908d1a5210ec7688ed30cc23c54760919921ce48148748e93248a465c6c0935716f63d6c75c8cd30a0e2f9c8e3918319461f140078e7520be490c9ae4d5f9a02363c9068d1f17662eac8468d2908763b4476986611e2a3b048cc8ddf1992357c8c1918717324d9c6c78d2908763b449068d1f230e2e646af91831da634846928ddf15e235ec67e910d1eb533f66808d8f1a5210ec7689187173233245d58ddf1a2e346c67e8e89218e4d5c75c8b27050e22ec72b90b12522493c7138ecf01ba10bc83d8b65001e399473a904f1bca39f29b3d0e7240a43a47499245232e36048589291249e4d5c5bd8f5b0a6611fc75c8e271d9e0a1c34b80dd26ce41ec74f905f0f8944365498db317ce443476e93cc9a3f34048468d211a4a377c5788f0d1a3e467467e8e93152636cc5f390111af63b745ca910d2799357e680908d1a5210ec7688d5f230e3c3468f92a31d25357e680908d1a5210ec7688ed30cc23c547608ddf257e48146af8e92a41b34046c78bb317564234694843b1da23b4c3308f151d8246646ef920d21f23ae47448f0d230e3ce4680920d1a5210ec7688bab21f23ae47448f0d230e33446fb8cdd1bb2363c5d98ed30cc23c547608d1d1a42345c6788c912326432c8708fef03ee3dbc8728e691e2231fc88a90df1626323a870ccd11bee33746ec8bab1a5210ec7688ed30cc23c547608d1d1a42345c678919321963fbc8728c7f21c231c463990e320fa21ec83b4f39a3064afc87492451e724d5a647d07721c532466808bab21f23ae47448f0d19a237dc6c78d2908763b446ef8c91191e06947a6800b1e02372c5938eeb1f1f4a447674fef99a237dc67a8cf10fa21efc4178f4d222a3fbc1f78b131f1d48366688df719ba37646c78bb3175634a421d8ed11da6198478a8ec1241a337c5b287bf1ce2464c63d8f7b1a0234a421d920d1b1e39c48ce909f1f922ecc7688ed30cc23c54760908d248a35ec5d08f411d72377c13680890212308c80c4f7ba306072c7a6835709ee41f2738cd011b1e2ecc6ec8cdd1bee483466f87bf19a22eac694843b1da23b4c3308f151d82466484d8ddf1ce233446fb81a51e9939c68c181a51ce23dec8b593591c362e5484f93411f91337e8468d1d1a2e337c872520d9a02363c5d58d2908763b4476986611e2a3b048cc909b241a34045d58f751de2340484f912d18fe361c6688df71b1e2ecc5d18bab211a34a421d8ed11da6198478a8ec12332426c6ef826d1a323e346808d8f17664234694843b1da23b4c3308f151d8246646ad909f225a361c694843b1da236ec6808bab21f238d46688df71a5210ec7688d251a4238e472e8ecf0aa21d8c17d8e5f1d96460c04792a913523a142f78efc9b7736ec6ef826d203233446fb8d2908763b4476986611c3649046808d8f0112460c1ab8bbb1c362eac87c909f1c6a33446fb8d2908763b446908d251bbe09b471492e52552416c2f28ddf1a52346c70b83bf16be2e947df90b11c4e3b1c81d89c5084245448ac9392a077346c68c903b253a3b1a82dd05b08de3b3c72f8ecaa4834904750931e9ab743a479c92449f1b4d5c8c98f8d21d232446ad869708fe308c8218d01175634a421d8ed11da6198478a8ec11b1e2ecc8c981a5211a46649ab90e919a237dc68c8fdb1dd61f441e78f011cea399476f800b24e23dec6ac9183194e38e459c8fbf189a313c46990a9194240f2821cecf2086406482d8e1b0112385c8c192bd1a02385c5d58d2908763b4476986611e2a3b046c78bb323260694846919926ae43a46ac83c116be419430d8fbea57b4af474f4f759d7243e2906cf0d233a431c9069358a087410c54b8f74984734a421d8ed11b753ce69068b7a9b7736b46dd8fdb1d9d39768218a97028e397298fcf39263d38a66ef826d1a5238e414b905b16be3efa896cd0119a237dc66e8dd91b1e2ecc8468d2908763b4476986611e2a3b046ef826d1a3a345c89690e50a2e12743df8e291c7249046ac8e71248a35ec6d6901920b602245af9183052e3efa6accd011b1e2ecc5d5908d1a5210ec7688ed30cc23c5476091992136377c136916b26ae464c6c090e9034a36b46ac8f7aa61f4c3c8584d8f9a022eac8468d2908763b446ef826d1b1e308c9e38c231b1e34a421d8ed11da6198478a8ddf02d63ae474490991e1a3b3c9408d011b1e34a421d8ed11d7242646558db318463a247868ecf213e3b4c3308f151d8234846928ddf15e209b468c8fc325762e9492381d12322264c94291071c7211bc5ea90831f92460c9548f291b0e32b44918f66a5033b6c9408c26a78f4f1c8cb8f7926d22e9472d90e71c0635f46bc935718f24a5c68f8ecf2576461c8458dd90d2e0a1c9809183152e3d946d28e7d1daa326c8854fc39a023a247868bab1a5210ec7688ed30cc23c547608ddf15e2461c7e18ea724164d5c63d92a3230649ac76a8df31bfe4d769ae8e9ea54734846928ddf15e24a8c8094cab9a02308c694843b1da23ae47448f0d1d9e363c84c8bab211a))) (q (q (ReplayFast.packedGroup 4 0x3b3c33590b51b1e42346bd8d211a4a377c1368d29087638e480c8089230610bc29c8fc9266a4aa285ad0b51a02051c66b8cf519e2037483d8c2f001e1dbc777914f20ea40d285ad183257e02248c390c1203242d471d93111b5136666ef908d02d6366492a8ba49b33363c8468d7b1bbe2e548588d9925294c3e6c7908d1af6377c0b59255261e2e92846cd011742363c8468d2908763b4476986611e2a3b046ef90e7240a465c6c08b9521623b6c6cc9294974334046c78ba1175634a421d8ed11da6377c136920d21d235ec8cc91832546022484c8f5b1d2e3ae486393571e823b0c71c90191b4a36b473e91851d5d3b0e6808ddf1b1e43a48cc9183011235ec90692a31d862e548608e3b1a5210ec68f909f26823f248588e271da23b4c7ad90c70d2e2eac74b93571176357c1368d1b1d8e0bec66990f09d8f3b1c76789c5152e3c0480c8da51cf946666808d8f21d235ec6af920d1a3e427c5d08bab1a5210ec7688ed31bbe346c8cc8b99221a42647ad8ec31d2e3ae486390b1252248dc9ab8f411c4e3b3c7e48cd30a0e328c21785e5267e2d928cccd011b1e43a46bd8d5f241a2eac694843b1da23b4c3308f151d82466484d8d211a4a377c578826d1a2e33248b58d011b1e43a46bd8d5f241a2ecc5d58d2908763b447698ddf172a) (ReplayFast.packedGroup 3 0x3b6c8cb8e5b26ae335c0a38da52162141c7448f0d164e377c00587bf1ede399489e8d01211a2e846cc914b1a5210ec7688ed30cc2363c5d992891ad22eac78a8edb232e396c9ab8cd7028e36947448f0d164e2e546bd8ddf04da346c95f8089230e430480c8e3b152e36a289ed183227a328c3358f8f230d3dde0d28f769b4b34a421d8ed11da619846d28dad1d3e105c345931f196542c66c78ba11b32452c8468d7b164e2e546ef90b11e521f0c94a4f299a023ca45d08d99229634a421d8ed11da619846c78bb325122eac78a8edb232e396c9ab85071ad23a24786909f211a35ec5938b951bbe42c4713826d1a36)) (q (ReplayFast.packedGroup 2 0x2ecc5d58d2908763b4476986611e2a366476d9289232e396c9ab8f771a0242345d08d99229634a421d8ed11da619846c78bb3251235a45d58f151db6465c72d935719ae051c6d290b11af6377c1368b13259e4c948c14f779eee34048468ba11b32452c694843b1da23b4c3308d8f17664a246b48bab1e2a) (q (ReplayFast.packedGroup 1 0x42366808d8f211a35ec5d08d2908763b447698ddf02d609b4863914b1eb636dc5499259221a420c5c58ba4a21b363c8468b95221934066808ba11b1e) (ReplayFast.packedGroup 0 0x211a34045d08d8f1a5210ec7688b27172a443484c930f1ad1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000000000000040080000000000000000440000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000040080000000000000000440000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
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
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b51 : plus l z d 51 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j0.mp) (eq.mp a))
  have b53 : plus l z d 53 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 53 = true ↔ _s 52 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j2.mpr trivial)
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b121 : plus l z d 121 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  exact peel_all [8,34,47,58,66,102,106,175,186,243] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b51,b53,b87,b93,b121]) rfl
