import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 55990941)) (.fork (leaf 4210975) (leaf 4489665))) (.fork (.fork (leaf 59930162520133) (leaf 124807791796355)) (leaf 4210959))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 50467438656)) (leaf 4506061)) (.fork (.fork (leaf 34636696870935) (leaf 48934106112023)) (leaf 440690401997)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 53188935)) (leaf 132507057627309)) (.fork (.fork (leaf 16480603444543774819) (leaf 4440571)) (leaf 53582199))) (.fork (.fork (.fork (leaf 4227393) (leaf 127008962797667)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 53332555767837) (leaf 132506252353737)) (leaf 43085619283))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 1138976170883411369896294056012)) (leaf 70926889525345)) (.fork (.fork (leaf 136905372803241) (leaf 76424849481731)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4571553)) (leaf 40669405231)) (.fork (.fork (leaf 131403384741935) (leaf 4268551)) (leaf 4473223)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 1183547452611514839356069363806)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 4210971) (leaf 140204578889967)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 56367819) (leaf 16084238292916330507)) (leaf 866625127531766708720460546126)) (.fork (.fork (leaf 138004481728715) (leaf 4407695)) (leaf 53401953))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 4 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 121506840682651)) (leaf 55530505150469)) (.fork (.fork (leaf 55531042021381) (leaf 131403384938543)) (leaf 30238650343447))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 48933972287513)) (leaf 54876693)) (.fork (.fork (leaf 4522451) (leaf 141304358904033)) (leaf 127008828055651)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 66528306077785)) (leaf 4309317)) (.fork (.fork (leaf 47834058006599) (leaf 469148033815)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 648721082183211673325238550535)) (leaf 120407194820635)) (.fork (.fork (leaf 4588027) (leaf 57432909)) (leaf 4358465))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 732911281978507899821858521096)) (leaf 100615985488007)) (.fork (.fork (leaf 135805190037703) (leaf 4243829)) (leaf 4505997))) (.fork (.fork (.fork (leaf 42817151055) (leaf 1138976170883411369896697168012)) (leaf 87420906365063)) (.fork (.fork (leaf 4489725) (leaf 138005287166179)) (leaf 96217938927759)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 1134023806189564056888371396682)) (leaf 105015105904807)) (.fork (.fork (leaf 4276505) (leaf 99509359386645)) (leaf 54335955))) (.fork (.fork (.fork (leaf 55941783) (leaf 4506059)) (leaf 445254361817)) (.fork (.fork (leaf 132506789388457) (leaf 980510172086854270676569718796)) (leaf 124802288148579))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4440565)) (leaf 55073325)) (.fork (.fork (leaf 122) (leaf 139103322218709)) (leaf 103915996995637))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 4407687)) (leaf 52229017165851)) (.fork (.fork (leaf 54909465) (leaf 121510330736797)) (leaf 4538755)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 950815326183454880137596502112)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 625)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 4374829) (leaf 135805324288227)) (leaf 4530727)) (.fork (.fork (leaf 29138736029701) (leaf 455321920243)) (leaf 136903761928345))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 62129856700463)) (leaf 665)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 118209782145159)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 66527500738633)) (leaf 105015105675311)) (.fork (.fork (leaf 45636067449) (leaf 43433863536647)) (leaf 66526963769417)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 472235418401)) (leaf 5014110)) (.fork (.fork (leaf 113811198697607) (leaf 4571575)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 476933612333) (leaf 1238016210762704572061983604852)) (leaf 4456879)) (.fork (.fork (leaf 100617059360903) (leaf 85218258296859)) (leaf 80823165411331))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 13 6 (by decide))⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 451160662759)) (leaf 91818818592899)) (.fork (.fork (leaf 109411004637315) (leaf 56154801)) (leaf 139105067163771))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 460154348287)) (leaf 4440531)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4366867)) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4260121)) (leaf 139103053652125)) (.fork (.fork (leaf 53205321) (leaf 673482905652448238364382052364)) (leaf 4268551))) (.fork (.fork (.fork (leaf 4407727) (leaf 4456951)) (leaf 58384685)) (.fork (.fork (leaf 68727597867061) (leaf 1129071441495734758279226654792)) (leaf 1158778375661147563935220793428))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4440469)) (leaf 4342093)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 87421577420827)) (leaf 4440493))) (.fork (.fork (.fork (leaf 4424193) (leaf 4342045)) (leaf 4440573)) (.fork (.fork (leaf 55761537) (leaf 4506057)) (leaf 34637770711055)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 137997233119339)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 4587981) (leaf 133606435217507)) (leaf 4325657))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 451026428647)) (leaf 140204578889919)) (.fork (.fork (leaf 1030033819615609698666218127392) (leaf 585)) (leaf 127005875364007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 17 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 35738221977645)) (.fork (leaf 30238247673863) (leaf 55089711))) (.fork (.fork (leaf 450892194535) (leaf 55237185)) (leaf 53942691))) (.fork (.fork (.fork (leaf 139105066770555) (leaf 134702322327605)) (leaf 57645927)) (.fork (.fork (leaf 99515801968661) (leaf 117110136348821)) (leaf 4522419)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 57252663)) (leaf 80814775779332)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 43435608825863)) (leaf 4456945))) (.fork (.fork (.fork (leaf 4260137) (leaf 137997233135739)) (leaf 140202833862815)) (.fork (.fork (leaf 4432411) (leaf 141304224768237)) (leaf 138005152948451))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 136904298930389)) (leaf 48933703852101)) (.fork (.fork (leaf 44964896879) (leaf 69827243663455)) (leaf 4227333))) (.fork (.fork (.fork (leaf 4506029) (leaf 4465183)) (leaf 35736342749201)) (.fork (.fork (leaf 68727060930605) (leaf 693292363247137775041065943048)) (leaf 4227441)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 66528440148023)) (leaf 68726792233005)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 15971647750865510403)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 4587983) (leaf 43891023967)) (leaf 436126442177)) (.fork (.fork (leaf 105015642808479) (leaf 7129)) (leaf 4555183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(monoC true 7 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 4243813)) (leaf 101716973494325)) (.fork (.fork (leaf 134702591025205) (leaf 67627415068771)) (leaf 137996964552795))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 85218258280459)) (leaf 58384717)) (.fork (.fork (leaf 134706081079523) (leaf 812149115899509319876720754696)) (leaf 172)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 476665144109)) (leaf 4522421)) (.fork (.fork (leaf 4571573) (leaf 4292891)) (leaf 58384669))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 673482904471784551806394269704)) (leaf 46843117578)) (.fork (.fork (leaf 631) (leaf 99517815234611)) (leaf 132505178579089))))) (.fork (.fork (.fork (.fork (.fork (leaf 732911281978543932467369525256) (leaf 4243757)) (leaf 123710025162959)) (.fork (.fork (leaf 42682916941) (leaf 119311307448473)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4276597) (leaf 57596769)) (leaf 136905775440087)) (.fork (.fork (leaf 66527500738601) (leaf 4588033)) (leaf 124805778268291)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 47782756376)) (leaf 62129453998121)) (.fork (.fork (leaf 70925010313297) (leaf 4522395)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 466060649233)) (leaf 4407799)) (.fork (.fork (leaf 655) (leaf 1030033818471898054197563752480)) (leaf 114912858316945))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 39192829977)) (leaf 130)) (.fork (.fork (leaf 47832447049751) (leaf 911196409186092210183895384112)) (leaf 112705109843981))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 112706183602245)) (leaf 464718308107)) (.fork (.fork (leaf 58384725) (leaf 130306155323589)) (leaf 4489627)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 56335047)) (leaf 138004481663099)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 53328528744465)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 4588005) (leaf 4440541)) (leaf 136904298930377)) (.fork (.fork (leaf 123709085556881) (leaf 437468783299)) (leaf 102814740209691))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4342033)) (leaf 473846227747)) (.fork (.fork (leaf 69827243728991) (leaf 140202833862863)) (leaf 56138415))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 43433863553039)) (leaf 57730333810761)) (.fork (.fork (leaf 44535523123217) (leaf 140202699514015)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 99513654517813)) (leaf 53331750395977)) (.fork (.fork (leaf 100617059377319) (leaf 827006209981051255601953849414)) (leaf 56351433))) (.fork (.fork (.fork (leaf 4374809) (leaf 762606125262424593148619816980)) (leaf 461765157637)) (.fork (.fork (leaf 70927023611969) (leaf 871577492225609516479219892256)) (leaf 138004481728683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 4522489)) (leaf 105015105871919)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 1143928535577249675704961974350)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 673) (leaf 96216999387271)) (leaf 98416693764227)) (.fork (.fork (leaf 53330676293663) (leaf 4260135)) (leaf 452771472107)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 132506789404873)) (leaf 114912724033613)) (.fork (.fork (leaf 469013799703) (leaf 53331750395921)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 70927023743041)) (leaf 47833655336967)) (.fork (.fork (leaf 4506031) (leaf 56515293)) (leaf 100615582834823))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 69825364353055)) (leaf 4243763)) (.fork (.fork (leaf 67626206978075) (leaf 123709085556937)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 4292893) (leaf 102814740275227)) (leaf 127008023060679)) (.fork (.fork (leaf 128106594902153) (leaf 29139004465157)) (leaf 57731139051561)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 226)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 575) (leaf 58384737)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4440523) (leaf 58384753)) (leaf 48933703852103)) (.fork (.fork (leaf 583) (leaf 4292895)) (leaf 4407751))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 871577492225609515379708264480)) (.fork (leaf 88521223397517) (leaf 4407779))) (.fork (.fork (leaf 55530505183301) (leaf 4588003)) (leaf 653))) (.fork (.fork (.fork (leaf 154) (leaf 116008879808643)) (leaf 138005018599603)) (.fork (.fork (leaf 140203907735727) (leaf 4243781)) (leaf 136905641074869)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4334095)) (leaf 56531679)) (.fork (.fork (leaf 120407060602907) (leaf 4342039)) (leaf 4227445))) (.fork (.fork (.fork (leaf 88520417992845) (leaf 4309289)) (leaf 639)) (.fork (.fork (leaf 99509359501333) (leaf 58384705)) (leaf 53746059))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 1228113899115955198964373520496)) (leaf 4358505)) (.fork (.fork (leaf 136901614280873) (leaf 1257824460501553204927940493436)) (leaf 112707257376845))) (.fork (.fork (.fork (leaf 4522401) (leaf 4210947)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 141304358969569) (leaf 4555261)) (leaf 18143888220177)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 29140078338053)) (leaf 141304358772929)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 70927023808609)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 55974555)) (leaf 4210999)) (.fork (.fork (leaf 56482521) (leaf 732911281978543932467369508872)) (leaf 4243789))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(monoC true 6 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16084282273381965851) (leaf 47830433718279)) (leaf 4506001)) (.fork (.fork (leaf 4538769) (leaf 1163730740281207899548793618518)) (leaf 42336097181701))) (.fork (.fork (.fork (leaf 467537224469) (leaf 136905775325399)) (leaf 137997233119347)) (.fork (.fork (leaf 117111747322053) (leaf 86322064891931)) (leaf 1148880900271092483463989821520)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 1242968575345848894931856703606)) (leaf 55401045)) (.fork (.fork (leaf 453979579121) (leaf 141304224686305)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 435992208065) (leaf 138004750229731)) (leaf 45631544647683)) (.fork (.fork (leaf 52212482138) (leaf 4571567)) (leaf 114909770817679))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 95119232573485)) (leaf 635)) (.fork (.fork (leaf 17043571204103) (leaf 123705863954585)) (leaf 727958917284696619459446849542))) (.fork (.fork (.fork (leaf 53598585) (leaf 4555249)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 57629541)) (leaf 4210983)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4407707)) (leaf 4227353)) (.fork (.fork (leaf 457201197817) (leaf 34636696870927)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 43756789853) (leaf 140203773255855)) (leaf 931005867666333555936184696888)) (.fork (.fork (leaf 458543538941) (leaf 30239724199943)) (leaf 131405532487823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 57826173)) (leaf 4424105)) (.fork (.fork (leaf 139105067229307) (leaf 52642485)) (leaf 4596271))) (.fork (.fork (.fork (leaf 452503003883) (leaf 53328528793617)) (leaf 132507192058031)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 53025075)) (leaf 114912858317003)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 16512123694669062235)) (leaf 72019286728707)) (.fork (.fork (leaf 58384665) (leaf 92919001325703)) (leaf 16476099295160590435))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 4211039)) (leaf 53332555767885)) (.fork (.fork (leaf 129207986053219) (leaf 4358455)) (leaf 18144022454295))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 102814874558491)) (leaf 4440461)) (.fork (.fork (leaf 96210421899303) (leaf 5218508)) (leaf 67627280851043))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 1005271996146404661023355322390)) (leaf 70926620958785)) (.fork (.fork (leaf 443643552467) (leaf 643)) (leaf 4456919)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 51132995575837)) (leaf 54303183)) (.fork (.fork (leaf 70926621024345) (leaf 85221748859011)) (leaf 114912455598217))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 57809787)) (leaf 123709622509769)) (.fork (.fork (leaf 96218744217647) (leaf 458677773053)) (leaf 16512158879041675419))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4456913)) (leaf 1223161534459014884902752075886)) (.fork (.fork (leaf 4407791) (leaf 35738356146207)) (leaf 4596271))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 679)) (leaf 44535388905541)) (.fork (.fork (leaf 4456839) (leaf 69823216607263)) (leaf 130307497681093)))) (.fork (.fork (.fork (.fork (leaf 443912020691) (leaf 66527500509225)) (leaf 434515632827)) (.fork (.fork (leaf 4358513) (leaf 445120127705)) (leaf 4506085))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 478275953455)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 57416523) (leaf 132507057823917)) (leaf 47834057990151))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 24740957921293)) (leaf 57449295)) (.fork (.fork (leaf 88521357598865) (leaf 46574649350)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 16476112489837125755)) (leaf 69827243532351)) (.fork (.fork (leaf 641) (leaf 120406926254107)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 1247918824308831417896466317432)) (leaf 70925010313305)) (.fork (.fork (leaf 136905641205941) (leaf 1247920940039705221737177874552)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 4571523) (leaf 4473337)) (leaf 70927023743073)) (.fork (.fork (leaf 99517816021045) (leaf 138003542139035)) (leaf 131403384971311))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 8 16 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 442032743119)) (.fork (leaf 48856629288) (leaf 4555257))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 53332690001999)) (leaf 134705544077493))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 4972590)) (leaf 99509627953173)) (.fork (.fork (leaf 48051224604) (leaf 5021876)) (leaf 38655893521)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 141304224751857)) (leaf 4424161)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 454113813233)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 58384681) (leaf 72019286777859)) (leaf 439079592649)) (.fork (.fork (leaf 120406926319643) (leaf 135805726941411)) (leaf 471966950177))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 51129237069837)) (leaf 458812007165)) (.fork (.fork (leaf 442301211343) (leaf 66528037642341)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 693292364427837482149534138376)) (leaf 57088803)) (.fork (.fork (leaf 56187573) (leaf 66528037642313)) (leaf 88521357615255)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 139104933028021)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 124802288099427) (leaf 457335431929)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 441898509007)) (leaf 469282267927)) (.fork (.fork (leaf 62127843385361) (leaf 1262776220732490710621275799678)) (leaf 757673105447744466510940487698))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(incC true 27 55 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨⟨(incC true 7 14 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 1193447346517305449837751713954)) (leaf 593)) (.fork (.fork (leaf 40132468775) (leaf 136904835670185)) (leaf 1049843277800734667185996464168))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 62129722662957)) (leaf 140204578857083)) (.fork (.fork (leaf 55269957) (leaf 56302275)) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 141304358985967)) (leaf 615)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 4424089)) (leaf 4407803))) (.fork (.fork (.fork (leaf 57285435) (leaf 123709085573325)) (leaf 4276521)) (.fork (.fork (leaf 110511187435657) (leaf 89619258433539)) (leaf 58384695))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 51272843340)) (leaf 437603017411)) (.fork (.fork (leaf 53565813) (leaf 4243741)) (leaf 4456865))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 123709622395033)) (leaf 58006419)) (.fork (.fork (leaf 4473319) (leaf 4465183)) (leaf 4243715)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 114909770817673)) (leaf 4407703)) (.fork (.fork (leaf 4571529) (leaf 64328745918563)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 881482221023039860632889884708)) (leaf 4399639)) (.fork (.fork (leaf 53959077) (leaf 103916265447477)) (leaf 62128917192721))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 7 (by decide)),(monoC true 20 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 91818415939715)) (leaf 140204713140347)) (.fork (.fork (leaf 4391269) (leaf 57072417)) (leaf 4571547))) (.fork (.fork (.fork (leaf 52828443) (leaf 4342021)) (leaf 129208120270947)) (.fork (.fork (leaf 140204578660475) (leaf 1064700371882249584611597336622)) (leaf 57731139264581)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 5014111)) (leaf 4210967)) (.fork (.fork (leaf 4276503) (leaf 67627817787491)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 53385567)) (leaf 4325661)) (.fork (.fork (leaf 58384693) (leaf 66528305913909)) (leaf 46732801155093))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 792339658304644129070137147424)) (leaf 4424149)) (.fork (.fork (leaf 53017886822) (leaf 438945358537)) (leaf 671))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 42951385169)) (leaf 138001394393243)) (.fork (.fork (leaf 124805644050563) (leaf 53762445)) (leaf 138001260044443)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4505987)) (leaf 99517413531813)) (.fork (.fork (leaf 141304358985951) (leaf 123708011454617)) (leaf 5218911))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 78624276406403)) (leaf 140200686117039)) (.fork (.fork (leaf 70926621089897) (leaf 33538661785629)) (leaf 4227345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 58384765)) (leaf 4432411)) (.fork (.fork (leaf 70926889525313) (leaf 4489633)) (leaf 599))) (.fork (.fork (.fork (leaf 54139323) (leaf 1143923699357457876775989264462)) (leaf 134702322458677)) (.fork (.fork (leaf 57105189) (leaf 140204310323383)) (leaf 5021748)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4473271)) (leaf 122606352326811)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 58219437)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 4588009) (leaf 119311441666247)) (leaf 87421443301511)) (.fork (.fork (leaf 76425118900227) (leaf 140200551833759)) (leaf 4325687))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 767577834835439091427274178582)) (leaf 80823433846787)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 58384671)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 56679153) (leaf 29139004497941)) (leaf 4407783)) (.fork (.fork (leaf 88521223381137) (leaf 125909316690019)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4473299)) (leaf 53778831)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 138005018534011)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 4538779) (leaf 139105067032699)) (leaf 88520954929301)) (.fork (.fork (leaf 4522457) (leaf 112705378295877)) (leaf 57730333745223))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 106115288703145)) (.fork (leaf 59928820162629) (leaf 55531042086981))) (.fork (.fork (leaf 48453926946) (leaf 50064736314)) (leaf 101717107974313))) (.fork (.fork (.fork (leaf 58384713) (leaf 128108474425541)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 125908377215173)) (leaf 827006209390692394298373619726)))) (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 53328528777233)) (leaf 86322065793051)) (.fork (.fork (leaf 130307497500845) (leaf 4358445)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 4563499) (leaf 54712833)) (leaf 53332690018385)) (.fork (.fork (leaf 4522497) (leaf 137997098901595)) (leaf 66524279119913))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342111) (leaf 64328208916533)) (leaf 85214231748619)) (.fork (.fork (leaf 56122029) (leaf 4489645)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 475188568873)) (leaf 139103322218701)) (.fork (.fork (leaf 66526426865689) (leaf 4211031)) (leaf 53002939)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 440556167885)) (leaf 66526426767385)) (.fork (.fork (leaf 128107132035269) (leaf 96211495673871)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 132506789388489)) (leaf 629)) (.fork (.fork (leaf 4538777) (leaf 54499815)) (leaf 66528306044981))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 466194883345)) (leaf 4473315)) (.fork (.fork (leaf 4506083) (leaf 66526963769429)) (leaf 1109271653573455062324326301760))) (.fork (.fork (.fork (leaf 4506095) (leaf 141304358969585)) (leaf 132505178546321)) (.fork (.fork (leaf 70926889607261) (leaf 4473303)) (leaf 55024167)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 62127843418185)) (leaf 4424165)) (.fork (.fork (leaf 4473317) (leaf 21442020302851)) (leaf 54680061))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 70926620958809)) (leaf 464315605771)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 4309255)) (leaf 133606032564323))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 58384657)) (leaf 455456154355)) (.fork (.fork (leaf 55614063) (leaf 4489713)) (leaf 54122937))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 61029271330887)) (leaf 443509318355)) (.fork (.fork (leaf 135804653084887) (leaf 123705863938201)) (leaf 54172095)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 140203907735759)) (leaf 141304358985975)) (.fork (.fork (leaf 132506789404841) (leaf 4563499)) (leaf 4506063))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 51132727140421)) (leaf 114912858317001)) (.fork (.fork (leaf 119307280507029) (leaf 53975463)) (leaf 133))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 55] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(monoC true 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 1030033819615609698666218192928)) (leaf 4497955)) (.fork (.fork (leaf 4571561) (leaf 109411541508227)) (leaf 99513654485013))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 432904823479)) (leaf 4587977)) (.fork (.fork (leaf 137997233119323) (leaf 4505991)) (leaf 52228882915351)))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 120406925860891)) (leaf 114912858284177)) (.fork (.fork (leaf 123709085573265) (leaf 1178586625400023222798062420060)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 44535388446733)) (leaf 123705863954577)) (.fork (.fork (leaf 4325697) (leaf 633)) (leaf 4440451))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 139104127590573)) (leaf 35738356211759)) (.fork (.fork (leaf 4424109) (leaf 1084509830141125496230477217846)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 53689057392)) (leaf 66526426865737)) (.fork (.fork (leaf 113809185431687) (leaf 136905775063223)) (leaf 141304358969537)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4440499)) (leaf 96217938911367)) (.fork (.fork (leaf 444985893593) (leaf 649)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 1030033819615609698665949691936)) (leaf 141304224555201)) (.fork (.fork (leaf 58399683) (leaf 136904835899561)) (leaf 18143888236557))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 8, 38, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 95110776053773)) (leaf 4342047)) (.fork (.fork (leaf 112706183635021) (leaf 45099130993)) (leaf 1153833264669796396540917596242))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 138001528610971)) (leaf 124808194449539)) (.fork (.fork (leaf 53332689936415) (leaf 46173003905)) (leaf 4227397)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 1124119076801887445271303995462)) (leaf 4571527)) (.fork (.fork (leaf 53330676293661) (leaf 2163392811492445440261135065858036871672676356)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 127004935774343)) (leaf 4522491)) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 4309321)) (leaf 4440517))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018271867) (leaf 55417431)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 4424177) (leaf 14844950634499)) (leaf 4473301))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4424137)) (leaf 4587989)) (.fork (.fork (leaf 25840603750407) (leaf 140203907735783)) (leaf 122610110881943)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4211027)) (leaf 4456887)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 55040553)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 51133264076869)) (leaf 96214716899343)) (.fork (.fork (leaf 473577759523) (leaf 4227381)) (leaf 478410187567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 112711552966797)) (.fork (leaf 4424129) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 4424185) (leaf 134702859460661)) (leaf 53332689952847))) (.fork (.fork (.fork (leaf 4407763) (leaf 69825498701903)) (leaf 4407731)) (.fork (.fork (leaf 64328477483107) (leaf 4440501)) (leaf 68725718491165)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 1064700371882249584611865968686)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 7194383321030331514884) (leaf 4555237)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 58384687)) (leaf 114912455172233)) (.fork (.fork (leaf 4456905) (leaf 1158785629363652716749034913876)) (leaf 106113677893785))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 89619526868995)) (leaf 136905372803273)) (.fork (.fork (leaf 35738356211743) (leaf 127007486189767)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 96210421899279)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 15940171481205268579) (leaf 118211393151111)) (leaf 112705109794829)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 827006209981051255601953849358)) (leaf 16516627844052246619)) (.fork (.fork (leaf 106115691372719) (leaf 136904835915945)) (leaf 57269049))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 95118293082253)) (leaf 822024830477183337389646970892)) (.fork (.fork (leaf 132505178595533) (leaf 53332287348761)) (leaf 141303956119745))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 55530236715013)) (leaf 4325725)) (.fork (.fork (leaf 4342109) (leaf 57730333745221)) (leaf 4456953))) (.fork (.fork (.fork (leaf 4309295) (leaf 119311039013063)) (leaf 98)) (.fork (.fork (leaf 99516339658901) (leaf 1208304440598833875863278780520)) (leaf 140204578398331)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 96218744414351)) (leaf 69825364418591)) (.fork (.fork (leaf 623) (leaf 16084304263614980227)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 54368727)) (leaf 4260161)) (.fork (.fork (leaf 4489693) (leaf 119311441666201)) (leaf 137997098901611))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 4260119)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 31339772813353) (leaf 107212249784323)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 4506097) (leaf 4489729)) (leaf 4538785)) (.fork (.fork (leaf 53823291506) (leaf 99509896421429)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 133606166782051)) (leaf 54494462076)) (.fork (.fork (leaf 647) (leaf 56875785)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 53926305) (leaf 47830836387863)) (leaf 58383297)) (.fork (.fork (leaf 112711552868493) (leaf 473711993635)) (leaf 931005867666333557036501631032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(monoC true 9 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 134702322065461)) (leaf 4555177)) (.fork (.fork (leaf 4571585) (leaf 112705378295821)) (leaf 131407143362735))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 467671458581)) (leaf 46732801122309)) (.fork (.fork (leaf 44) (leaf 88521357615247)) (leaf 56859399)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 124801751228515)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 4292909) (leaf 130306155323469)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 55450203) (leaf 92919001391241)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 137997098901619) (leaf 112713163448397)) (leaf 56711925))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 734096635537178628)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 4587973) (leaf 970595771292620742025836265480)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 455724622579) (leaf 1084492905179650891422031331382)) (leaf 56171187)) (.fork (.fork (leaf 136905775308983) (leaf 4456841)) (leaf 15935667331822084195)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 1168690358751333830316596068440)) (leaf 135805189939383)) (.fork (.fork (leaf 58203051) (leaf 139104664461493)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 4473305)) (leaf 673482905652376172523805573128)) (.fork (.fork (leaf 85214097530891) (leaf 657)) (leaf 56498907))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 21 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4456873)) (leaf 48934106505241)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 62127843434573)) (leaf 4391261))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 54155709)) (leaf 55253571)) (.fork (.fork (leaf 112707257344069) (leaf 53331750412305)) (leaf 14844413698051)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 55810695)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 21441483431939) (leaf 127005338443943)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 85214097530899)) (leaf 131407277777123)) (.fork (.fork (leaf 141303956250817) (leaf 4260113)) (leaf 42414448713))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 41743278143)) (leaf 123709622493385)) (.fork (.fork (leaf 107211712913411) (leaf 141303956299993)) (leaf 5218380))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 56695539)) (leaf 62129454227497)) (.fork (.fork (leaf 4588017) (leaf 47380054034)) (leaf 4211015)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 140204578791547)) (leaf 4505993)) (.fork (.fork (leaf 99509896388629) (leaf 72018481422339)) (leaf 4555191))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 26)) (leaf 136905372803301)) (.fork (.fork (leaf 101716972740661) (leaf 62129722695761)) (leaf 4227433))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 44025258081)) (.fork (leaf 56908557) (leaf 4456849))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 85222151577731)) (leaf 111610833232003))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 452637237995)) (leaf 123705863938193)) (.fork (.fork (leaf 4440475) (leaf 134705544192197)) (leaf 123705863905425)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 822053845287203942044074016780)) (leaf 4309265)) (.fork (.fork (leaf 56548065) (leaf 114912724066501)) (leaf 52232238784583))) (.fork (.fork (.fork (leaf 54696447) (leaf 132506252353741)) (leaf 35737953542169)) (.fork (.fork (leaf 136904298930329) (leaf 65427317907527)) (leaf 4424141))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4276531)) (leaf 16079778123998781467)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4522453)) (leaf 467402990357))) (.fork (.fork (.fork (leaf 475054334761) (leaf 4571565)) (leaf 52822711)) (.fork (.fork (leaf 4407767) (leaf 135804250415303)) (leaf 121510062301381)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 4538829)) (leaf 4538839)) (.fork (.fork (leaf 461496689413) (leaf 4342041)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 54352341) (leaf 101717107974297)) (leaf 110512261111943)) (.fork (.fork (leaf 53331750035473) (leaf 127005338427527)) (leaf 1228113899115955196763739390064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4456897)) (leaf 55204413)) (.fork (.fork (leaf 55220799) (leaf 70926621089889)) (leaf 55056939))) (.fork (.fork (.fork (leaf 4276485) (leaf 70926084087873)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 50601672770) (leaf 128107668906183)) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 125906229502117)) (leaf 24740152582149)) (.fork (.fork (leaf 42334217707533) (leaf 136903762043093)) (leaf 4301323))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4522393)) (leaf 4407743)) (.fork (.fork (leaf 95117218521101) (leaf 141303419248833)) (leaf 54729219))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 138004481400955)) (leaf 35737953558581)) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1267728283084220674327277469824)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 123708011454623)) (leaf 53331750412361)) (.fork (.fork (leaf 127007083520135) (leaf 53332555702301)) (leaf 62128917192783)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 59930430972003)) (leaf 127008023044231)) (.fork (.fork (leaf 4522423) (leaf 4407755)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 4407775) (leaf 88521223397525)) (leaf 62128917192777)) (.fork (.fork (leaf 136901614297269) (leaf 926053502972490749277473914966)) (leaf 54483429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 14 3 (by decide))⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(monoC true 11 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)) (by decide +kernel))⟩,(monoC true 10 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 134702322573365)) (leaf 58384761)) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 35736342749209)) (leaf 52231030431771))) (.fork (.fork (.fork (leaf 601) (leaf 911196409186092210184164016176)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 35736342732825)) (leaf 132507191861423)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 812149115899473287231209766920)) (leaf 52232775721031)) (.fork (.fork (leaf 130303739125805) (leaf 53221707)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 51809779796) (leaf 42280214599)) (leaf 4456961)) (.fork (.fork (leaf 4358441) (leaf 110512261243017)) (leaf 4473289))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 463107498759)) (leaf 141302345244833)) (.fork (.fork (leaf 4440533) (leaf 66524279136309)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 807196751205662006868865245250) (leaf 455858856691)) (leaf 67627146567723)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 66524279119897)) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 38521659407)) (leaf 4407759)) (.fork (.fork (leaf 44535388905489) (leaf 30239724216359)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 39058595863)) (leaf 138004616012003)) (.fork (.fork (leaf 53332287348809) (leaf 106115288703129)) (leaf 4276553))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,(endC h 59 true (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 99] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 139105066262651)) (leaf 57039645)) (.fork (.fork (leaf 57056031) (leaf 443375084243)) (leaf 4571537))) (.fork (.fork (.fork (leaf 460020114175) (leaf 34638307647519)) (leaf 134705812644067)) (.fork (.fork (leaf 53008689) (leaf 443777786579)) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 54628696190)) (leaf 35736342732817)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 4538831)) (leaf 55433817))) (.fork (.fork (.fork (leaf 4325659) (leaf 48934106603545)) (leaf 51944013910)) (.fork (.fork (leaf 4210951) (leaf 87421711769627)) (leaf 128108608643239))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 4555189)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 57465681) (leaf 4227369)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 4489709)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 31339638497305) (leaf 464584073995)) (leaf 693292364427729395758477246472)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 58384719)) (leaf 645)) (.fork (.fork (leaf 106113677861009) (leaf 1049843277800703140339202981928)) (leaf 4522391))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 1049828770395719859609753681960)) (leaf 85214231765019)) (.fork (.fork (leaf 861672762837928402911926845516) (leaf 109410601984131)) (leaf 135804653068439))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(monoC true 24 5 (by decide))⟩,⟨⟨(monoC true 24 6 (by decide)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4260175)) (.fork (leaf 46734143692805) (leaf 4473257))) (.fork (.fork (leaf 58384741) (leaf 40266702889)) (leaf 473443525411))) (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 123709890863261)) (leaf 4497955)) (.fork (.fork (leaf 127008828317795) (leaf 34638307581975)) (leaf 99513654550581)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4587991)) (leaf 54532587)) (.fork (.fork (leaf 54663675) (leaf 42334217674757)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 4489723) (leaf 4555259)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 464449839883) (leaf 118207768879239)) (leaf 68725987057741))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 1129071441200555326253214793800)) (leaf 101716973658265)) (.fork (.fork (leaf 4588021) (leaf 127008828350631)) (leaf 4489727))) (.fork (.fork (.fork (leaf 4538837) (leaf 118210990497927)) (leaf 4309253)) (.fork (.fork (leaf 138001260109979) (leaf 4260167)) (leaf 467805692693)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 123708011454621)) (leaf 139100905971885)) (.fork (.fork (leaf 42686259806) (leaf 44535522664463)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 30239321546759)) (leaf 39035280089091)) (.fork (.fork (leaf 4473335) (leaf 70926889590881)) (leaf 136903762043081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4424081)) (leaf 138003407855771)) (.fork (.fork (leaf 138003407790235) (leaf 88520954912905)) (leaf 250))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 119307817394313)) (leaf 95111849811981)) (.fork (.fork (leaf 14844279480323) (leaf 106115557138605)) (leaf 18144022437911)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 96210421866511)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 92918464454791) (leaf 461630923525)) (leaf 4309293))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 53331750363153)) (leaf 114912724066449)) (.fork (.fork (leaf 437334549187) (leaf 51129505521691)) (leaf 141304224768245))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4440549)) (leaf 121509793341517)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1218209169838954549289179250796)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4407683)) (leaf 4555181)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 18144022454287)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 54893079)) (leaf 457066963705)) (.fork (.fork (leaf 55528894341157) (leaf 46734412161093)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 826977195171021643198180671502) (leaf 55531042054213)) (leaf 105015105904687)) (.fork (.fork (leaf 4211023) (leaf 4243805)) (leaf 4522487))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4587979)) (leaf 4555201)) (.fork (.fork (leaf 49796268086) (leaf 4243717)) (leaf 56892171))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 131404458745903)) (leaf 114909770817677)) (.fork (.fork (leaf 95115071037453) (leaf 53332287234073)) (leaf 48185458718)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 54319569)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 51407077454) (leaf 822053844696854088489839919116)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 42145980485) (leaf 67627683438643)) (leaf 16480616639220310139)) (.fork (.fork (leaf 130303739076653) (leaf 1228113899115955198962762645616)) (leaf 47245819920))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 54548973)) (leaf 52883652708)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 1138976170440675999679115264076)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 66524816023605)) (leaf 45501833335)) (.fork (.fork (leaf 58022805) (leaf 4440525)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 17044242358287)) (leaf 58186665)) (.fork (.fork (leaf 96214716899367) (leaf 577)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 708149458509379421723259224078)) (leaf 985462536780692576485103419406)) (.fork (.fork (leaf 16079734143533146123) (leaf 4587999)) (leaf 140200551833775))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 70925010083873)) (leaf 1163737994057491022556762914902)) (.fork (.fork (leaf 57729796874309) (leaf 57990033)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 136905775440055)) (leaf 53332690001951)) (.fork (.fork (leaf 4374789) (leaf 124806046703747)) (leaf 139103053717709)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 43354087511)) (leaf 468879565591)) (.fork (.fork (leaf 4227457) (leaf 105015105904783)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 4456857) (leaf 891386950410734484999266664520)) (leaf 454248047345)) (.fork (.fork (leaf 16516663028424859803) (leaf 1105924)) (leaf 110512261177481))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 84122371432583)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 72019286745091)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 129207850852451) (leaf 4292929)) (leaf 43432789811215)) (.fork (.fork (leaf 57613155) (leaf 54843921)) (leaf 43432789794823)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 124808731320451)) (leaf 29140078370853)) (.fork (.fork (leaf 4530727) (leaf 68727732084829)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 688339999733990172990103502854)) (leaf 55958169)) (.fork (.fork (leaf 83022322917507) (leaf 47832447000599)) (leaf 136904835899593))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(incC true 25 50 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 53, 113, 117] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x313c711c30d1a2e1c7a710c7851c3709b470fc99d05622c5470e8e1f1826305c70d4e1f9c3e0cdc440899d075e0ac45bd808f19c616a270fc11d0a8e28546f48c1114ea336c66e85a916f61d0c1d788809c3b305460c8e1b977e37a453a8e199226285270bc5cd1235385668e8d251c15383627e83ed027a227c5e186a301f22bcc50481150c4e280c2908d1d1a4a061c03386e112763832709c4fd1a4e347c7064e1186d637341d24e0f943a1b2c550891b1c0938365f180350e02382e38f8c450619382625a85a89c0f06b42a6874f0b9a381622f8d6f04b9380e38f8df91a462e642d482b1011d380615980629bff2c346fd4dfd8e7a37ee44e84d09bf337e46228c4d061a34645bd4df98e3e345c690830d188e2dea6fbcdbd1b8a37d62758cbd116d37ce65f8cc51be313ac6dd88b69bdf37bc6de8cc109d537be64a836a9bdb2af46f5cbc907a537a63f1869e9bcf17c43174de583a618ba6f1cac10c5d3786377862e9bbf0b743174ddd915a18ba6edc4e30c5d37665c4862e9baf1ebc3174dd5853218ba6e9c62f10ce08426e8c62f093208426e7c62f00e608426e6c62f15fa08426e5c62f0e5608426e4c62f063a08426e3c62f11f608426e2c62f0a5a08426e1c62f021208426e0c62f13fa08426dfc62f0c6208426dec62f042a08426ddc62f083a08426dcc62f0a0a23e26dbc62f01ba23e26dac62f16c223e26d9c62f0f1223e26d8c6970e5136be14187289b5b214c3944dab89021ca26d4c0570e51369e5da87289b4b23e43ec862e9b4723e41e0862e9b4323e44d2862e9b3f23e42eb862e9b3b293c47c4d9b84c223e26ccc03f11f1365e5c688f89b2b1edc47c4d93932223e26c8c5bb11f1363e58388f89b1b1cd447c4d8b865223e26c4c90311f1361e29b88f89b0b044447c4d83905a23e26c0c8f915e214aa6bfc8f90e4214aa6bec8f9061e14aa6bdc8f911d614aa6bcc8f90a3a14aa6bbc8f901ee14aa6bac8f916fa14aa6b9c8f90f4614aa6b8c8f9072a14aa6b7c8f9130214aa6b6c62f045e04126b5c62f085e04126b4c62f002a04126b3c62f17ea04126b2c8f911fe10626b1c8f90a6610626b0c8f9021a10626afc8f9140210626aecb2f0e51356e082875d0c5d3566082834f0c5d355e08289330c5d3556082855d0c5d354e22d87289aa31ca401d831a9a9f1ca41cf831a9a9b1ca414b831a9a971ca4432831a9a93106405c88f89a8f106459f88f89a8b10643b488f89a8710641ae88f89a8312f40824d3f812a041269ecb1b020934ee3a681049a7320840824d37880a041269ac9e7020934ce28b81049a63041407789fa9a5f04145ba89fa9a5b04143cc89fa9a5704141c689fa9a5304144bc89fa9a4f04142d089fa9a4b04140bd89fa9a47041453889fa9a43041434c89fa9a3f041414289fa9a3b041442a89fa9a37041424189fa9a33041402c89fa9a2f04145db89fa9a2b041448284189a27041429c84189a23041408984189a1f041450384189a1b202c3944d0b87d61ca2684c9cb0e51341e20c86070209341620c81e90209340e20c8ad50209340620c86ff020933fe08d841899fb284c20c4cfb8462106267cc431083133de00b841899eb2fdc20c4cf3903a1062678c3ff083133be4ee841899db10640bb800099d71064535800099d31064348800099cf106413d800099cb1064425800099c7106423e800099c31064028800099bf10645d6800099bb10643e8800099b710641de800099b315d41084cd79492084266ac2590421334e03c821099a32bfc1084ccf86460842666c211106e18ba665c2110c5218ba664c211062618ba663c21111e218ba662c2110a4a18ba661c211170618ba660c2110f5618ba65fc211073618ba65ec211131218ba65dc211133e14aa65cc211035214aa65bc211153a14aa65ac4c9063532ce051831a99631d6418d4caf86920c6a656c92d063532ae2958557042132a629581350421329e2958a290421329629586550421328e100852a99432bb42954c9f8e3a14aa64ec30b0a55326e473852a993314ac0bf88f8992f14ac34e88f8992b14ac3f088f8992714ac16688f8992314ac44d88f8991f08440b789fa991b084434689fa9917084413c89fa99132f7418d4c87863601d43944c858e5a0c6a641c31b063e1ca2640c31b0a5e1ca263fc31b10661ca263ec31b01f61ca263dc4ff063531e630b89fa98ef07dc4fd4c7595ca27ea639c71313f531c618089fa98df237c4fd4c6d8a2227ea635c0eb13f531a65b789fa98cf1e544fd4c65909a27ea631c05313f531865d789fa98bf1f4c4fd4c5d93f6224c0824c5b93f602840824c5993f62c940824c578eae27ea62ac9fb12520412629c9fb02620412628c9fb0ca60412627c9fb08860412626c9fb00460412625c9fb17a20412624c9fb07b60412623c9fb13760412622c9fb0bee0412621c9fb0b4a0002620c9fb14e6000261fc31b074e1ca261ec19d063530ee547831a98731ae418d4c37854e0c6a61ac875063530ce253831a9863000439d89fa985f000419789fa985b173c0004c2b835e0002614caa30001309e3668000984b0aec0004c23803e0002610c0011482106260fc0010cde106260ec2510001306e000898d083130660008a7f0831305e00086ab0831305600084950831304e0008071083130460008afb0831) (ReplayFast.packedGroup 6 0x249c0904f77986a3ba46448c59170a1aa44318eef0d16299413e8ab1120200f417480629ee73dcc7ab4f758666232a7b9cedb01893dc67748ca9194e26b414f857f119631b45584f6f95722d8c01e4f6d94aa37ec486815d10c6070a7b5cf3d0efa17fc09b8a31138a13bc6548ca701fa0a4c03e829f1ed32a241794f67887a135a7b2ca350d413d8e33d8dfa9ec32b8c20f4f5f96be25246034f5d8c2a18da7adce5f1902392c14a88630f3e19045a48c6f13513d666b18d5f10da36c41374f579daa3c7c4938a451b52254a7aaccab194a30fc6424f53921a37ea7a8c94904ad3d3e0808f4d84ae25243154f4b963e1dda7a4cca9194e3c0c3bf88ca9e8f232c14f4f458f2e3d0e209800e9e8323a40ff8eef1e1a1dda79fcc0f08263002716cceb19ce2dec60d8c4d1c3a16a471684b51bf22a5c4068f3b0f813cf679a84a5008221cc50486270a42061c03386e108c60c9c6708ce719d633b4713820305620d5471d83ed0ac6227c5e186a301f22bcc08a8a031a3a3494718830d118638b43408c4d17322dea718cc45188e1c7c5bd880d1c613cee5ae86809e6b3ccc26a87e7051e2dfc391822715e603e43518bc3113e04f431c8a031a3a34946948d2d1e720c3470a8c471e4620345bd856316ba080c3408cdf1e693ce609e83ed1c36230c304880d0d02158c38f8203189a337c79bcb7b1e6b389c710cb9905613cce3318f33146e07ac7104f339c76080c1588f3199be33947134e119c223cc447c82810a553cc6798862f0b3e0842798c52b0eb60842708ce111e6214ac1a582109e6318bc4ba82109c2323e434a852a9c0f381c7088def0a1209dc7038f2f1e4a3cc2708cc9519963842798c263019627145188899177225ec5758c911982332c1d28dc109d61bac2b68beb16ca11d4707861f0f36121436c855b100222ec0ad83271aea35f422f825d15420492797ccc7199622dc6e483a49bdf20542b68c95198e37c41af84591bde0dac3758dc51e553cb6275836b1bd60d7c22c4f2b9e4a22da703c26301962714518889917722ddc30f8c911c0e101c28c84850db2156c40088bb02b60c9c6ba8d7d1c2d3ca62b686eb09d53c9e6238c451a4e34ac6978d310e3e2dec7138a0305622e643408b5d101a04f41aa889f04062f0c67686a3064e03e433a8af310e60452792cbc90fe537ae6f581d09bdb37b405d4f23939a388270dc0d71c35387e52e8e1e9e431f8c5594dfb859e37ea78fc0b116653c763af83509e3724d42af4f19827228ca78bc65d04913c5622880309e272f6c4034f1187d22722787c60503c93c3656986fc9e170bac45f4f0989ee034a783cb550f013c161ba895c9e0716140b04f0188ca011277fcb930f753bf61d489969df7170c0cf4ef995221aea77bc2ab10f53bd625680889de7045c5074ef18c7a08b2777c42d00213bb65f888189dd70fe44eb4ee995be1c32773c2f911ad3b963068dfe9dc707c46ff4ee195b637fa76fc7051bfd3b7617a8dfe9db723346ff4ed98fc61aca76bc7e3093d3b566ff84cf0e513b4e6ff80ad0e5135766ae8dfe9da3196c6ff4ecf848a37fa766c44f1bfd3b2e0168dfe9d932f5c6ff4ec7900637fa762c3e71bfd3b0e4e38dfe9d83180c6ff4ebf83c637fa75ec3311bfd3aee6ff89091bf93ae66ff853d1bf93ade6ff8a0b1bf93ad66ff82291bf93ace6ff84291bf93ac66ff8bed1bf93abe6ff88171bf93ab66ff83f51bf93aae6ff86111bf93aa66ff88a70e513a9e6ff84dd0e513a963f180809d472c246ff4ea18e6e37fa74fc32b1bfd3a763f18be09d371f8c52d4e998fc619fa74bc7e308d53a563f1859b08313a4e4218dfc9d232e746fe4e8f8f8637f2746c3b11bf93a2e6fe8033063532266448dfc9d1337f4404831a9d0f2d5c6fe4e858f0637f2741c3771bf93a064af8dfc9cff161c6fe4e7d82c637f273dca571bf939e633e8dfc9cef09ac6fe4e7588ce37f2739cdff103637f2738cdff07f637f2737c9d91bf939b66fe86131bfd39ae6fe8ae11bfd39a66fe870f1bfd399e6fe82fb1bfd39966fe88d91bfd398e6ff850d1bf939866fe80e71bfd397e6fe8b6b1bfd39766fe83851bfd396e6fe8ba91bfd39666fe82ef0635395e6fe88c5063531ee63d8dfc9cab37f41848dfe9ca7146c6fe4e5181e637f2727cb791bf939363ce8dfc9c970e446fe4e4992fa37f2723c7e3047139165aa878101fd390e3be85ff0cb222641638a31032e271453484ef00f9390670681649c7f11b40b284fd07da0d541014e3d9a86351c6a94df19bd62f2416d87f303a233046638df09c03249c6fe8c891c0138b61f68ceb19ce338471588c316f61a0460d8e1d0f8238b42d44e3b9c42386c30489cd16ba035c3408b991bf1385e22f8e1704b938ce50e8d7d1c6538e617588bf1ac235945124e37943a38ce550825c9c6b386c6298c51189638d46288c4b1c560c3468b8d1b1c661c7a71acb7b1a323484186871f101a035a719ce27101a0ac4718cb5d1c5f1a045cc4e2d952e12d2715ce1b07da035c461880d0d021c7c5cc8d231c530ac4713cb151c4e30446098a750b52023c2a34e279bd2285408e8913011e29d460b85a89c07388470d8e250c122d7434089cd01ae37e45cc82b1011e380c2d48c451a360c32701c7850c122d7434080d7139a380a712ce1b1c42273430480d71892)) (q (ReplayFast.packedGroup 6 0x114c2aa821f04ce03145a9895a9eaf3cf43be83e5191231646e18a03138a032c67683270cea21cc08a8af301f21a8c5e1889f027a32ac652886d187a2d9c6428e6b04fa0acc7ab4f4f8b2600f270eca31121a370c50189c5019633b4193867510e6045457980f90d462f0c44f8b850b6238746748ce502da3d3a7aac2030b62370c5018899146227140658f35195632947c682b11efe0c9c33a8873054a045457980f90d462f0c44f85631c06389408e8547142a37a46088e571eaa370c50188991462271406582b11efe0c9c33a8873022a2bcc07c86a31786227c2b18e03023a28546f48e570c12386c7128f35054a16c46558ca51f4a370c50182b11efe0c9c33a8873022a2bcc07c86a31786227c2b18f23188a1c7c61e8c89056216c46558ca51a46389c5df8e5719093e961868d1b0b5230ec3a186c31f4a182470d830d1dd2380c08e8a151bd230ec7918d170e3e395c2d88cab194a321474489010f163d027d2c79f01be24047448c849eab29d433d8cdb1bf616a448687430d863d546448c3919093e8e0b680df1c153e8661d8e570d8221fc03e88e90c4a392c7234f8988363e241034f9f9f02298a7cecc371dd214a44318ca9194a0adc7ce871f1a2e0c3463082c89f3b3ba4431815d03853e6e067843d08293e6678c8aa50e2e2e7a7cbcdfb121a337c6728e27056233a40b28df9152e38245bd8b990d022d7440683ed11862e142d888631daa3e544368db11f2e3c1459d83c70fda26bc14f895300fa1c5c7cc8ee90b62218c6558ca51892322461a8c851cae216c33b89a89f330c346868e3d0ce22db43448b9f009206cc32b89011f0610327cbcee91f2e24347748d170e3e057448a86da9f2f0c3461a888305913e566fd890d1dd214a44318ca9194a09a455c8c37056e2d9c1868d170e3e05747c9c91515613e4676689f69ed73cf43be85ff026e3c141498f6b16a20a7a7c7cca9194a36c46d4886d12a630f45b386e5056d38766e18a03146227140658ced064e19d4439811515e603e43518bc3113e04f41f68cdf19ca389c1588ce91c1a05946fc8a971c122dec5cc868111860c3479a82a512023e0c68b8f331b86280c51889c5019633b4193867510e6045457980f90d462f0c169840d1e6a0a94480889f027a1a045ae880d0e3e28d470e8da912a630bc283803c9c3b34247448d451a863b5471e867116da20ec283803d06721a842458e711d02249c31680c50482254a704cc1b1c123872617ce890672249c2454f839d1205946fc8a9707da337c6728e27056233a473e8f83185e16a425a8e1d16f62e643408b5d118620341868d170e3e28d477786a09bf30fb43e0846d0d022d74461880d1bf13d3e06f8f3906193d5e79a89c5019633b41938675054a240466f8ce51c4e0ac4674816d1c613d9637489f69eab3c8c3048e1b061a345c38f8e03023a28546f48e5716ba387c5c285b1195632947aa8eef01be0df448088e91d1239fc7b24f558f3e30cc6428e891e821e2c4804f4b8f52081a7acca551bf53d06701811d142a37a43048b5d1c3e3d6e7ad88e89eff33846738e269f1b1adc6e18a03120e189c290818700ce1b841aa83ed09fa059444c8f3d0efa28c41f289c5019638ec2b1889f156a2f0c35180f915e604544398a8d0cea0c9c6708ce719d6389c716846d17320694340858d16ba230c4068f8d1c623dfc7a08c3d1912312462385b1195632946428e570516322461e8ca50b6232ac6428e6b1dd21aa44318f591dd230f46448c591dde09f411982c89eb329546fd890d0cee3bbc4d44f41913228c479e877d07ca3dfc3cf86a91f153e365c285b110c63cf43be85ff0cb20b1c44c8a3107ca27142778cc1061a345c38f8f8d1a723d046868f591e96313c6268cab194a3ba461b8f6f1dde1e2c4808e89190a2ac472b826505153d2e1be879e9eb319ec7ac8dfb0a02243417f876f1dde1e2c5b18901007a3a2451a86a109163a047b94f4191323cf43be8a3107ca21b47a08a311e7a1df41f2886d186e0df43cf4f4186fa1e7c7b68ab916c600f27c6cc4f189a2e142d8829510c623a47c688e91aca357c7a08e551cce39ac7318e4d032e022c77185b50ce6143c06c83611e9639ac7338f549e9733047778f4b01be141c480803d1eae018a7a5cd631abe32ac652879f04ca321436d89931e0a059c4364f4191d207fc7a08f4b142e39fc5a44f4b83fe35946af89011dde34d469c88cf007a3d2c5a4877700fa39c47438e830252031420681971db61b445168f4f0f613e361458b850b623e34744890101be3d6a7c6cf8d187630cc33d879f1bf6243406f8901142e39fc7b24f8d9cae32ac6528c849f1709d42c988e91f0e00f27c4cae304493e1e7248c3d191231645b3809104f93e166548ca5110e14d415b4f839956329463d8c849eef39244744f818826303a7bfcc891892311c4fc8b850b6206344318cab194a19ec4368dfb1b6224347bf8f810cf637ec4868c891892311c2d88cab194a30d46428e571cd6398414586771eed3e0613a879e9eff23a47bf8ee9186a1d146428e571efa0a2a7bfc67b1bf61e7c685890d1912358c6af8eef02da164c480803d1cfe3de435080631c02297c05f8f1f0aaa254c5af80c516da1a241d98f15048201a42064f7d8cee26a27bdc94916bd3de66538ca51e0a0e643d4803d12a6) (q (ReplayFast.packedGroup 6 0x61c2478067038e1b8459b8355006a203427e8b5d02ca1a046fc8a971c122dec5cc82b11efe0c9a7ecc19700fa2abc2778fd7946227127eac61504253f4e4a4838a9fa3122c4804f5f9a1635b46b38f5e9f9f104c5314fcd8b2205aa7e5ce711cfa103475389f69e97342c7a54f5f8f521a0c7af82069f933a9c1064fc79b86372c27588b71e4a1baa7e2c8770306053a7e1cd5705963f06501821f120e27c279bcfb3182a30447d7868114ea151c7018563113e2f0c35180f915e604545018d291a5a3cda7dfcccd09353ef67548d771aea102c413838916da25bc3388e951a0234146a94e2b9c3638ac4068b7b1a421c7a7ddc67b17fa29527dcc62d19e60c5a7dbcc331dd20f347dac1c318d20b227d9cfaf0d0238340b28a090c4e14840c380670dc20d546fc8a97177e37a450a811d1c06158c44f8bc30d4603e45798115140634a46968e091e6d3ec67108b7a9c3b342c10382f70b5e38727d7ca090c4e14840c380670dc20d541f68b5d1186182440685631c2a3eb644f8a03178604543518af301f13eae7448eef06fa1a8473f88e89f53304c6088a090c4e14840c380670dc20d547d48c1518260fb468e8d251a5234b45bd85a90e863d5c3614fa99406045457980f90d462f0c44f85631c0638ec2a386c314ea3e9e3a18fa599b616a27abcb991c623e0e34088c306193e3e3048f231c3638527ccc2d31c7b2ad45e185630d46182479180f91c362bcc70a8f73822a280a7b7c939055e1ba46858ea907c21ea47c4820c9c3b23a470e807c9e873d0c6074f55992a38441b58df1198e33046f7850904ee381c5b288d117d615b43b584df0dd613ac6dd88b71eaa26d27a7ce891cae32ac6528c3319093e767338e469f2f3c241928a691d42064a7a0c6091c363c8c6448f411c4538767258c3b1cae18947234f5597723d544318dc314062ee444c8a31138a032c79a8cdf19ca33a46768e27064e0ac433a8873054a383408a816515e603e43518bc3113e04f46fc8a971c122dec5cc858d1c3a3ba47cb867b14aa30dc7ce8c3719be339471382b119d22dec5cc868116ba20341f688c30b621aa46558ca504662ae401e8f4f157200f461b8d170e3e3dbc47488cf0c823ba45c2886312023a2473f86a118ea26a27a7c30d191238c44b38901096e3214735827c9f3b3bbc1644f979dd2370c5018bb9113228c44e280cb19da0c9c33a8873022a2bcc07c86a31786227c09e8cdf19ca389c1588ce91c1a05946fc8a971c122dec5cc868116ba20341f688c31e660b4c79a82a51e7a1df42ff813707ca13bc6fd890d1f2e00f47ce8bb9113228c44e28f3d09de1df41f285ff026e3cd40658ced064e19d415288731c1a3ccc6e18a03022a2bcc07c86a317860b4c44f813d1f2e00f46fd890d19be339471382b119d205946fc8a971c122dec5cc868116ba20341f688c3170a16c443182691e9e00f47748cdf19ca389c5dc8899146227140658ced064e19d44398e0d02ca370c501811515e603e43518bc3113e04f46fc83ed056233a454b8e0916f62e6434088c31e660b4c79a82a51e7a13bc6558ca51ee63bbc66f8ce51c4e0ac467481651bf22a5c7048b7b17321a045ae880d1a2e1c7c6868c591e0a150c6d88d451a8633b476a8ca9193238f412986710ade0e245b68ae315ce20ec34488c70d0623847cc8953079a01f446789011f1e3e0c4804f8f9d1228d420686a11ce227dc1bc862c9ee70c346248c891c6230d46428e5710b619dc4b38901096e26a27a7cf4f007a3ba466f8ce51c4e2ee444c8a31138a032c67683270cea21cc70681651b86280c08a8af301f21a8c5e1889f027a37e454b8e091e6a0a941588ce9195632946248c891c6230d46428e5710b619dc5588967096e24027a7c30d1a2e1c7c7a7815d1dd2218c2a486da9e9f233c4804f9d90da30dc7ce8f05039605044a9829f1b52339476a8f990d122db422a86711c7a34dc74e4e1d99be33947138bb9113228c44e280cb19da0c9c33a88731c1a05946e18a03022a2bcc07c86a31786227c09e8df9034a1e7c70e8bb9170a1aa433d8a551e9e370c5018bb9113228c44e280cb19da0c9c33a8873022a2bcc07c86a31786227c09e83ed19be339471382b119d238340b28df9152e38245bd8b990d02230c2c98e310a0e0c327a7c03d1b86280c44c8a31138a032c67683270cea21cc08a8af301f21a8c5e1889f027a0fb466f8ce51c4e0ac46748e0d02ca37e454b8e0916f62e6434088c30b1a3d3c68b8f8b06193d3e6d88ed51a16370c5018899146227140658ced064e19d4439811515e603e471e8253071223943518bc3113e04f466f8ce51c4e0ac46748e0d02ca37e454b8e0916f62e643408b5d101a163479a82a519821c7c69980df096236c476a8d0b1c7a052417f876f12020ce47a785551ee53d3e74480631cfe0df44744e1d9bf62ee444c8a31138a032c67683270cea21cc66f8ce51c4e0ac46748dc31406045457980f90d462f0c44f813d0a522e142d886a9121a38747188f4f19d2337c6728e270562370c50189c5019633b4193867510e6045457980f90d462f0c44f813d1c6238340b28df9152e38245bd8b990b1a3ccc26a87e7051e2dfc1048f35054a35246a28ed51e7a1df41f28f8f1eae342c71e82530712033c0b68c8912020acc69d8d3f04ea23a473f86a100c6) (ReplayFast.packedGroup 6 0xf2876cef91f55437677c8e8921b93a5e63d88e91d2e3a0c7258eff178a3c543498f0d21d725343978150a1d33e8c4804f759952329c7818f74a1cf32a465383990fd200f47ba829ea1cb3c646d58305013a2e7a7e8ce891df228d46178fd112a63c7c6d58305173d438e4678900a1c33c646d5830516422e7a86fc0df120228d47d550dd942e39fc35050db9cae30ec8294f7da1923df43cf50c7a18e254a86cce511912235461e8eef04f9435e786896d0b32175447480c50b6e3a1c412894ca1ab358c6af8b5f13321afc83450d3a17239fc7d18900a1733bb40a850d19dd216bc685876121a242e420683ad18f607b44748e830d4939ae33d8dfb121a218c3cf8c350cee220c7358ab11e1e2cec3f6829f20e6254a868cee90f7e16bc685876121733bfc85c8f45040d39ae64485b10d5230d413e8e6b20a5433e7828eff1ac635846af81cb0282254c14f8657060a1b7c09f903da07a1a4a7acc90d1eb1433677482c9096e1d14480868b11d1432e7748677038541ce36f90729ed332a46538f050fd20a7c5a88f68a193164c13a816d007a23a44808b1f1cfe0542863cdab21553fae63d8c89187a414a7e3cf3d0efa17fc32c80ab0fb63254708836b1996331c6608d311f8e0e942b6838f17d62bac5b28fea9c0b324470250c58b62414a861ca8d1201430616d876aa17f077c4d98af6a17742ec57b908700aa36746c150bb83be42ea85ec25d1bde246a85dcd832173357c6b0827ea16f0e246028d82a16b3bac4aa50b3838e2cda858cef91aba115c31150af882627d2856c487110a0e4a7e7cfcf13e942ae77c8d5d0bba02741828623173e42a67e68008a14f158c791871e9f8b3f1475e50a5804e1cc45d8505183be4142837c1df20dd4076290901d0819428e48388010d6e22ec0ad50a1887a033a84fc45905b60d7a84eca69201141266528ca920a641242e54e179922385a84cccdb19ce426284dccdd19d642668308f36a09b15b48268474a12f15b426f86eb136a37d284ac899026d424e1318a8d054a3cdc33a8ce1064d423e84789009c1f383c30f5091943a187a847c453202d42364ad821ea1173f1c2b64f538cf63d4a844cda11b4a1b3a843cd5f1ac2213a839c717079641ca833c06b20cd3f4e3988fd2a10b3c24605508397d60382840c615043541ce6af8d611ac641a48398564a0cf3a9c38b865720ce012283fce330c3d41f678d88a4a0f71b64498829ea0f3280c4838626a0ef03142758deb0ed53f7623a8b6517d63f7283ac45700c93f4e76e87ff1fa541ce7b38786a0e31b642ad880105ca01f40658bd510da27145188aaf2012065c33983250a1e0364834506f86ce0152836c56d116e41ae4da84de9bef17ac16d835f102a11642b6836b09be1bac4da8df6a0d3163c6a881669fc718e47f14fe184123f8280dd01b00393cce1698f32a03340643a74def9bde1732703cdef1c0d419e7cf8316a0cb098c35b8e15182a387c2c68faf10e619d41938ceb1f623dfa822d045147d418e5b28beb06d538f613186b70a7610444778983091e178471e900506aa21cc3408675064e3dfc7108e2ca09f413c5d85061864e417e33a8872a0bb36cc6db83a29f2f3b546d88ee3148a3e5c1b0905b882619ca82cc9a720af164400150559fc6339466f8e27056233a4113863915e6280c07c8d250d4638c45e1889f0279414e6528cab190941465258054a09f144c7ea8af6a09b2fac5b24e179bde35dc6bf8e16a0972714277504995062cc423850478bb224c2822c8b7208726d4454504181da40fe0c1841aa07b3d9c4b9503b9a7602a281ccea11dca02a41d18b8f1ffb3c1c7fe4e3d9e66282431385211c7940de2a086dd04d140d620987969be717ac26f86eb136a37ca819cba1057209727e9cea91fa540c62098b229d3b340474e502f91a2254a816c12112a540ae1a6895700561be2814c35510194036400900c9f333ccc50486270a42061c0338faf1c3e3e644744f2785fe2dc27f8cd2b1a5e3fc4793902799be080a7b9cf7315e5409676a8a449f333e447cc840c9f233a9c7c85023944a1234810c43d068d407e1aa818700ce1b8280ec18700ce2ad26fecef51bf937fe785814a99b32ddc5dc4cd599aa33646fec4af10fa37f40b98dfea0370cf480ccdef0359405e73a86a0a02b16344744e158a7610444778983091e071c59b8be31c29402606589c5201228c2809c8011175385627e870107da00d41aa8e152007400c37050118db2156a807cfcf0f2d38de71b89e900794036172807c9bdb11646f680c4a0172b8c4b250098db22abc2ad81971002401c172832500f9401e5c58ebb0f6140165ae86090ac614ec20888ef1306123c2f0835507da203455a88c31c2a400e0338a03030e241c3138520a00314840c380669fff10f40d84e3d830e0b4c0338e3c9ffb34546b28d6b1b6e085a7fdc12515d53fe66228d271a621c7c5018f23022a158c7fbcaf31feb227c07c86a317853fce48d861e9bdf09dc6f785089fe331146938d310e3e3f6c5014fd380fe2ec47e9886e9fdf11d46f788d09fdb368421a4feb824a3fa623a8aa09fcf3c642a54fe58106109c7f1c7231fc32dfc14787e709aa3cca7efcbbf14e93f767088c9506d53f6e7918563113e2f0c35180f915e6045443982630cea1adc29d89070822189c47785211306)))) (q (q (ReplayFast.packedGroup 6 0x2954686867b186e3b4c1298eef1aa62ac46d581cb12a541361c48bc10362413280bcef70bba1f7c480821f1d12152480b504d9a8e351466f8d1b1a2e222c15e87e51dce177a797cc951c220dac6658cc11bde246c30f897b16ee2bac1d28f2f024a37047928aa109d61bac8264e2b9c36182409e85631bf2080c54b8cdf19ca33a47048f3918b638aa7cecc350e8a26a2873c99b1f213f4610f8bbd1d8a050c2c050f79dde164c13a816d007a23a4480809b1c9239fc85c4f6d8a4e3ad457a50f5921a37ec7c6cf8b0cf53fc664a8e1106d6331c6608dc11b9213ac45b8f250dd615b45f58b6508ea2a840928aeb12f62ee444c8a31138a032c7f84e2d9c0e1adc7e38a03120e189c290818700ce1b846758ced1efe080c158835507da38b45cc868111863e3468f8d271c620c327c6cced0406381c35b8fc71406241c3138521030e019c37083551efe0ac47168b990d022d7440683ed118638542c68ce702ca37e454b8e09034a38ec2b18ab519c23cdc5468f3d0efa17fc32c80ab0fb63254708836b1be2332c6638ca9194e32946f7891b0c3e0e945bb838f17722bac4f48899024a28c409b8aa1138a11d47f784ef16ca3d545f585eb1e4a1dac0378295031a16c45c288f713f23e3445b90f51a2e1c7c6278f6d21ee3f4478287a90fd216bc8738953053e01f463b877f019a3f9c56c828b121a077472b8dfb0cf6436c61d8f9c9fa333b41018a03120e189c290818700ce1b841aa8f7f056238b45cc868116ba203468b871f1c2a163467381651bf22a5c7048e3b0ac62ad444f8bc30d4603e44f88fd121ca3be47448ea71de643b46358c710496087c16c8ec106fa23a473f806321de01f43df89f70a0e106c01e8ae30aaa03b40628a2d210d439620690e51d1231ec8298e7d189e358c6b08d5f1dda285c86e8c71146a31e44868dfb0cf6436c50d828b1e922f14877829f1e2a15dc03e80b313ca3c3481e8564a1cb0df44744fd199da080c50189070c4e14840c380670dc20d547bf82b11c5a2e643408b5d101a0fb44618fa3120143de87b879f11ee218c7e8815d1952329c78290e5122a31b401e89ad1e8d4396782815d0db53f463cf815d1a1a3b4c4fc8b85131616c44318d631abe3f4413486dd0a813f467e8815d1ac6357c487906916be2db441d868921c2254c871854921ca05746278cab194e3a2477c8f4f0a9228d414586a1047607b473f8ef1081a23a45cb8fcaa1cb01f41e686da9fa300f448a8fd116da2d7c52f8dab12a61fb436d4fd1922a329c65288270d123f4448085dd21ca254c3f6854b205a0f7478f80c51d96188a87bc90d1bf616c43cf867b186e23dc431806f21ee3ddc3cf8c4f0b62218c86382650516436c3c58f5aa18f3b1c61b90c7186e072c0e150c792a6431c4c38f051f2600f27bbc40d18f6414c7338f771e0a3dc401e891505913dde7bb8c7b0cf630dc627826518d20a2c7238fbb05913dde4d481c30c82072c4748ec9218d43de61b8c4f12023d3c2a4828b04ca26a27b6cd170e3e2e140c68f3d14622714277877d07ca17fc09b8d631ac229544368f6d14aa37ec4868d1721be1c7a7b6c79f1f2a30dc01e8f6d1e0a0b5c0e5814100fa254c14f8305164229641ab84d7071209cc3e38f150cae112c20680c518f63a145e250f58b623dfc1588e2d17321a045ae880d07da230c675830d1892322471890f5061a32240c686a9052a218c6f88c951c220dac5b28beb0ed63cf430f8ccb074a2ddc5dc889914622714277877d07ca17fc32c82c701561f6c1c789e900b643dc29485b10d520a544318f3d0c3e332c1d28b7717722264518877d07ca17fc09b865901561f6c1c789e900b63c247bb8eff21a23fac2068e391e263e1c5b388e91d9a29a47508b9720763a9c77f8f091aca357c6768e1119322ab40df89a707122db417f8c0504ae26640018b71200e42ec36382ac9c7330f46548ca5007a162423d8e391e1e18fc15b90cf1f161e7a71cc03d08f63c246b28d5f200e11741c483471dde29944b38d3b11d2240471c8e491cfe16dc4128b48a1a321b48688f0d1c8611ec34786d311d200f406285b71c920244743882506c9434633d8dfb121a063443190d10f3e30d433b8eef13513dde79e8a31138a13bc3be83e50bfe04dc03e8f7718be30f416b90cc98bf3e2c3cf4f778cf621b46fd890d1eee30d462f8c6321921e7a7bbcf771dd219dc0e183cd135e0d644a9803d053e18fc8394f778f3e3bbc13a8f77219143de0cb8e5121ee0c3472886a9052a218c6f88c951c220dac5b28beb0ed63cf451889c509de1df41f285ff026e43641868e5119121aa487c830d1ca23224354829521ae00f41c08e6b187a3bbc13e4e6b9e1a0c3472882951e260e047358ee90b5e342c3b090d516da301c103892f1dde434c47450f990da235461e8eef04f9436603e90d90cf637ec48690f918ca31847be50f9a1f230d462f90c90f3d43e66448eef04f943de87b8e51191243e47288c6518c2235433d8dfb121a43ec33d8dfb1efa243287dc07d21a21e7c33b89a8a1f343e487d8e511dde432287dc79f186a3bbc13e50f9991201f487c8c89186a3bbc13e50f98f3e3bbc13e8c3d0cf637ec868890ca1ef21b446a8c3d1dde09f287ac28b1cae30e482950f39df23a246368c790d4143c663d8c2d0d4943be2bb8b1f0a0e) (ReplayFast.packedGroup 6 0x34bc6958d271a3e0fb46fc8e31152e0c3470488c31c5e2dea6f5c2db1bd63c946fa4f2f9dd2057448a89a89fef04547fb4fc7844e3f8c5798a0301f23474351830d1786227c7154f359e6a3f1c5018e071e5e1adc5dc8899146227140658ff91c5a35d46bb8327040619d470a909b2132424c43981651fb604547d78fb315e6387c7d480f90d462f0c44f8e2b0ac63d3c70386b71ff238b46bb82031f8e280c7978bb9113228c44e280cb1aea0c9c33a88731f66395c48386270a42061c03386e119123fc461c8f3d0bd616c48294f4f861a347c79e85eb0b622e147a78d170e3e3e8c4808e8921b619ec6fd90df12193d3e3cf8f4f1e8224027fccf2f1772226451889c50196381c35b8fc7140635f46bf8327040638540b2867510e6045457980f90d462f0c44f8e2b1ff235fc1018fc7140635f41938f2f1772226451889c5019619d4439811515e603e43518bc3113e158c70386b71c2a05947158fb31f523ebc70f909921363f6c79a90930bd616c45c28f551afa0c9c33a88731afe080c7d98e57191230e48294f55861a3d5468b871f1fd23a2486d867b1bf6437c4864fe99f4624027aac79f1e9e3d044804ff99e7a347c7fc830c9e7b3cbc79e877d0bfe196405587db199637bc48d83a5071e2bac4f481251eaa3fa270ec591084938b67e38a031e7a1df42ff865901561f6c64a8e1106d63cd46f88ccb198e32646f7891b1c5a0c9c7978bb9113228c44e280cb09de19d443982a51c1a04540b28af301f21a8c5e1889f1c56387468b8d191a36347c1d2838f15d627a40928aa108ea3fbc5b28f5517d617ac792876b00de16c45c289f9116e3e8447b8b850b62063414a8d191a360c9c51889c5019619d44398e0d02ca280c08a8af301f21a8c5e1889f027a37e454b8e0916f6345c7158f331fc23cd41528f3d0efa0f9466f8d431a8a351c71382b1034a2e64340858d16ba203438f8c4f202e2e142d88f5b1a2e1c7c87690db1d123e8c48050ed8cf637ec86f890c9eb71e7c7a789010f3e30cc2d88e571a2e1c7c829878b1eb5405e42d90171a2e1c7c8768c7501be3eac48050ed9a2e1c7c79e877d0bfe04dc87690df1de631ec6848d170e3e3b4c6548ca7121a37ec33d8a551f4624047448e7d20a643cc8788a1b03de0a7c05989e5098206c41c482531aa63bbc2838dab00c600f44938952a1db345c38f8f3d14622714277840d21be3e8c4808e8921da3bdc6358c710496087c760837d11d239fc03190ef00fa1efc4fb8507082a00f41c489270362421c4a950179dde218c68b871f0f3e09945c29017209a35246a28cdf1316438c1c4901704ca32ac65384ed019e43947ca81ed081a3b1c68c8d1718522f9410f908d0b0202dc3c5836e9f2b08ec68c8d1718e224dc10f8ebf0b02423405b878b06dd438e2a086dd1a2e1c7c3cf8d471a862e1487182531a2e1c7c13288631da63e544368d0d1aa636ac4a987ed0db5438e01e90e3146a43745b188e89f43080c6c18f371fb6158c7d78fb3180a1c7c70f8fa9071220bc7d0879f1e9e3d044804e1d9c5a0c9c70386b71f8e280c48386270a42061c03386e11e7a1df42ff865901561f6c64a8e1106d637c46658cc71bde246c30f830d1fe20e945bb838f1772016c57589e9113204945188aa1138a11d47f780cb16ca3d5433a8beb0bd63c94439876b0b6222dc08a8af31fc203e43518bc3113e3ccc09e8e1d1872322472b90529c3b0c344398e0d13f223dc2948b85031a1aa414a88631e6a0a9479e8a31138a13bc065877d0bfe04dc6248c47177e3ecc70e8bbf188e38fc6728ce919da389c5bd8327034a19d423688731c8138fe6f48a15023a0cdc3618c47188a38fc6718d2316f61c7c5cc82030d020d544068b5c9c7f2efc6238c451c4e06943e0868116ba38fc5bd8d210e3e20341aa82029c3b080c6728ce910b6389c5bd82b11c622e64340858d16ba203470e8f3d14622714277877d07ca17fc09b8ca9194a3fac7828f6b0b5e01f47b4890d1bf63e2c33d4f6b94aa21b46fd8c3d056e24345b38f6b00793fae6a48d471a8a3fac87a908f1a16329c65290f716a224347c68dfaa1ef017c3b090f715121ed403e85b721d220bc0078e010ec2017c417838903621b3c18289530ece164c01e4e018712143c0d889f50d9e0c146f18ddd12a63f9c0908f1507ba03143e78f6ca1d33ba410382750f7e23a42068e8321e143de7818ca9194e0bcc06d860b0b2600f2847c29f211e43dc77c90e8a1ef240487b80c512460d144a9803d1c0239fc13a88e8a11f3e8c5ac8c89198e43dc0628eef1a7e423c10f8fd1028622f428789e50c9e2f327f5cf8b10d938763cf8c351c3a1e7c4398e0d061a311c7d9820319d22dec5df8ce51c4e0ac45cc858d1892216c6a28d430b620a547f5840d219a3c1416b81cb02822ae403e8953053e00f4590865711c61f1c531850f181e18b47388ecd1d8223a410f8e490e8a10245a450cd861a30d44398e0d188e3ecc1018ce916f62efc6728e2705622e642c688631e6a0a948664e1d8cf637ec48686771c3a1e7c33b8f9d14ca23a270ec03d110626a27a0c79f186616c472b90530f163d027d0cd091dd224e486f890d1bf619ec52a8fa1040e38747bc8900a10f0c1444550e592023a2451a908f0d42087c7388e810b02050c062504d9a8e350c4868dfb209a)) (q (ReplayFast.packedGroup 6 0x3d5419386750196381c35b8a8d12023d5c82f8df304061b0c60a8cdd16f62e643408e0d10e60c9c33a80cb138a28c444c8bb916ee187c7ee8c451bd637cc10186c3182a33745bd8b990d0240146798cef1c1a21cc19386750196271451888991c4a158c44f8bc30d4603e472b8ecb0f9640542038519090a215c36c85b70ab62004172807d14f2171c20690171f862f148588f15083e002460081830b22104c07683b9044627d479290891eda1cc46da85691b0537ae062876b1bd6241c3138521030e019c370835507da230c467830ca0bf21b45ea855b0db2121428c9015080d38666d58a5ea14738d47178355202a1b8441190a29eaf3d5c1aa86e100ce061c2908627120e280c6968d291e9e389a7fcce351c26241c7fc893a9c1b383470c905f1f5205941018f4f1e613ebe01e8faf03e624027b5ce3504c619d435b8ced064e241c1018e090c4e1a04290901f2135438e6009093882622f27d7cfe318a23ebc84982e51002156c36c8485211a2a347fb90e30749424e03e86c12126381c54650939e6e424a846d08d159a056c7ad4feb946a4372702c5b71462215c44c4fdd943a3f743658aa11236381271fce571876002c7234fa5823e04a40a84fdf852a392c3cf8641169231bc431879f186626a260bcf03027d37ce3a183370a8e37cc60b8c131fbd37ce7d28df2a16723bc4c1848f216537ae6f58a02a11b00ac7cac34d038243961438f8f81e240542034fc79fca1ce45014fe39fc6089c57980f90d462f0c44f813d07da13f47e34fe38406089c57980f90d462f0c44f8fe30ac63e3a871d015209b101c28c4ff79c6a3fdc7144e359a62280a82ac3b5012e41543238e35097e3812711ce23016a1d8c0e3848f130623bc208853b0d6e385c10150878fb643be0558c718cb230862ff8e3b8efa380e70184a51c7601044398e0d1f8f05947e34e239356217c3d3831118120cb47f2d02b033538d621b90558e3641540be87db015619642ff877d1c76337c70184a5044e2bcc07c86a31786227c09e8e34a0ab05f43ed80ab0cb217fc3be8e03094a089c57980f90d462f0c44f8e29074a05f43ed80ab0cb217fc3be804110e641547f2837103c2090c59685a307893f965c88fe49c77080c70184a5044e2bcc07c86a31786227c2b18e3b05623dfc7c78fe308c61292701c04110e6118c82a4ceba0be21cc33a8ceb064d3e9e7d38cdd1c05417e7d38cdd1e6d3e9e6748202a0ab41541934df7902a37dc2b64f8f9f1e280a7bfcf7f064d38967128fa699cf339c82f8e1899cf339c1934ce599ca336c701cdf30ac6380a70ccce519b63cda672cce5040537a670c8de89bd7372c6e18dea9f5738843408fab1842388a710cfab1c42308460990ec9f57306c8138b7aa1db2efc7134ced99da0c9a82acced20a940ae7ad9015080e03c414381c1205537c66f8835f08b2384464a836a9eb735f419350939afe080a813d027212604145558418a127424c4fd89c10209424e0008ac90831409e813909300021bcc20c509393f60f7c0825027820a06ec20c4faf9f5e424c81350179de631ec56b8e770d49351e78e83149c133dfc1588ceb19ce1f045cc8a971c122dea670cce11be6380c67685630405351678a8b2a9c17245455c802e9aeb3c0c3334d7d9afa35d479a50158a9a40646f78e049c631ce42084f399e3e224270dce1b061937e66818d050d9d42f66ba8d7d217a117a86fcc971cae399486f4f239d1204ec1464f9999c20c9c33a88731dda337c1018e3d1f322a542064e2b827a0fb427e81651c563c8c1f684fd02ca37e454b8cdf19ca33a479c8ce519be389c1588ce9188e2dec5cc83ed1c6213f434590149e73389c7048b7b061a0ac45cc878b20293c8e10185630c123c8c5ae871f1c3e3114474878b061938a609e83ed09fa05946978e2919be080c6978d2b1a4e347c2b18f391e46382a714ce2f1c51350e126871e9fc304547f04fa19a1636ac3d482070766402c1124fe998b209f27abc3ed09fa05946fc8df3066e1b0c0d28e2719c6346c6918f5716f53d566738ceb1e9e3dfa851c79b00ce12140c386d90a42156c85186269e832e6436150df93da398c10e8e470bda0cfa6fdcb4110d232127d3ce031c7637cc3618fa6a1b71a9c2d64fa38b5a1a9c4bf4d779dea1af26bfcd7f1aee3cd6648845f1e6a0972829c97b17713cf644c8a309fe331ec1484ded9bda0daa7ebc0cb11323f5a716c79b090a1b642ad88011176372c6e48c1f064e056c10186b71e6e21cc33a80cb138a28c444c8bb916ee0e9471a8e2d140537d62bb8e630eed439e77990e69c4728243138521030e019c3708c49189e388c09e889f17861a8c07c8af3022a280c68e8d25061a37d438f4f4f808e17240d28e0908da2dea6f9c11d0a8e285453a8c111bd1385e676832702b622ec400855b0db212143cd8e170c3d37de6f98df69f6722142434faf84c62a3479b8e0d040605946768fc7064e3f6e33a82a4a133325c7798e57178a06245a08a1f1052391c73689eca1370fb46938d1f16ba230c4068e0a9c5b241c1aa8ff98c4e400680086e09e4b3bfc5d88cf50d25388e1f68b5d118620347114df59c36203449d8355006a230c3408b990562389c66f8202995f32bc2208120a0ab338479b82029f8f41547e34e9781aa1e5c349827f06f20eb474b840c9c5f) (q (ReplayFast.packedGroup 6 0x48a8e4c59113c1471e2c883b8a38b164427d51c38b2214028e0c41306da05628dfc4130846360a75ec413010a3af28dec4130e82307a8ddc41301d23a528dcc413079d46de20989daa36b104c47e51b3882603528d8c0f5032232128d7c0f503b146b65988a83190946ae5988444a3532cc415a51a796622e528d2cb310f41468e5988396a34318d41548ebca33f18d44a38d529a6718d430e8d32a33b18d42598c1ea33718d40fa8e94a33318d44a051978c6a0bb28cac63515a1464e31a8ba4a32310f43568dd4a31f10f42be8158a31b10f44728d32a31710f44888c1ea31310f42f45187887a08d28c2c43d03cd460e21e810aa30310f4573517f887a1fe28bec43d0b4d45ee21e84ec9c331dd42008e1898af1dd41608c56a2f31dd41db8e14983b1dd44a28c1ca2ef1dd401b51758eea26528b9c775168545c63ba83eea2df1dd43bd516d8eea12728b5c7750c0145a63ba88f2a2cf1dd42e251658eea1d92737c6b1002639ba8b1c6b10eda30727f4c6b114da3fa28b0c6b1143e391a8afc6b117dd457635887c4a2b71ac4582515991d213f42c6515791d22d7470f4df396f61e7c23681a49e832dec3cf8f411be545564a48a811ba9454e4a4800d1b0545464a48b0b1d79453e4a486711aa545364a483071a65452e4a487931d2945264a48998a28f25242985145929207e28a1c9490f653a2e41e8e8aa2832fcc737513f873a39ba89ec29b190944ee2d88c84a2732fe470c51378032386289ac4331c3144ce53e8e18a26305e47f4512f8b3a3fa2896c9711fd144ae3548fe8a2532aa462b5127836e315a892c04b1c29448e48e8e46a2431924723511f80de391a88ec18f1ba9446e1d08dd4a23316cc6ea5117818e056288aca051b05444e2548ebca223290c6a9510f83fa34ca886c7191a65442e5748d32a213023460f5107866a307a882c7111d29440e5d08888a20308dc57550ff938a032a87ec53b082143ee50486269efb04f41f64c6589fa0592799cbc31e6537a62e48de8a1bf2a5c6f4c4b51bd13f167848fc50325426686f9098a0cf3bcc8334e0b9e26382a828ceff20a1429677f90a49fa73bfc64b8daf1fa543ae77690ea9f3b3ba47ce4fb59dd23ed2657cf19195d434e78688daa1ab3c645cf4e6b9e32211286bcf190f8d43e678c84729e073c0c2b250d99e0624f2839cf03147143267768b4898c73c3417e4c5f9dde204a867cc8714dd42ee77a815e9acb3ba44d4503b9dea294a7c3cef50cf138e6776894ca1a33c742f24fbb996e09c2634cf090b693dc678e88f49f273c240c950c79e120e8a7bbceed015140b67858a249f973c2c21f4f479e1604b2636ceff08fd40f677f8bb09e933bfc13f4c799dfe01527bcceff0d25307e60f85449a93352407150cd9dea06827e8cf15137d380678e8726a1d33c740804f8d9dde2fa287bceef13a5423e77783f0a1eb3c4c5ec4f8b9dda05427b4ceed06c93ea678982469c4b3c743f550059dfe02926f5ceff09993f7677f8b28a0bf3bfc1624e079ce62742811cf030a0541d678c8120a11b3c64321509b9e3e11da7abcf1f00993ebe78f8a669ec73c4c4024f959e2600ba851cf050e493d5677482c89eb73bfc44b4e139e32245a7b5cc9713d93d3e7748ab09c2b307c4d04e1998b6277a7f7cee90bb53a5e77486daa17b3ba40e14e339e06036a79bcf030e05419678182f2a02b3aa403f4e3d9dfe213a706cf1900913f7e77482069f8f359c7878a929f7f35a478888c09e473be479150f19de643c27f4cc891fd13fc67798ff099ab3bd466a4f919de63e4282ecf0920b9401e78490069edb3c747b64ea59a1e3a92723ce571c8d3a2e7458fbe9beb3bb46fa502b9e322862813d0270911407e80f902b020a0efc317502ba0560844265862ea05727ec2238104a03f407c81589fb004a0412815c211112a18ba80fc1050faa18ba717cf1907653fe60cb8aaf14613dfe2c886e299db3bd44ad4e359dea16027fbcff710e638d413186750d6e33b47bf8ff9120e0ac40b286271c5e148480f82029ecb3a9c77982af1ec938fe628829500de392c7d28e3f21d626dc1a1892120563f1c725829521d63c347ef8e0d210e38ec701838f13d2063414a8e571c7a40544114e3d96ee2ee444c8a31138a0f9406584ef10da38f4832807d1a161b043df858b1e6e10344398675178a0c9c6af8d631ac238cc85e8e971fde15ec209895301b23862706cd7f04053f7e7ef8e0d10e635fc1018e1501962714518889917722ddc80a88229c2b098c6738ceb0cea1adc7bf8e1502ca3d3a7e3d015074a208c6978d311fee1e6c7e38873090a10447b58d7f0db223bc101855b1306200424782e5038e01f459b8e1302ca3d6c6f98d311f8e10444778983091e071c59b8e1302ca1b0c7aa90a3064d3d6e7ef86c11c4e0ac48518f5aa05737cc8158f951f1e2e147b1890d1fd6392c14a90eb1e1a305401e8faf1fbe1b0c6bf82031eae34ac6978d671ad235ac6988e3516f63f1c5cc84110d0223bc84d898306aa123c37081c700ce2cdc0c38e130a4205943138f551e9e241c1938e270d6e16fc67a8cf102b6423448088bb00fa2004226855b10da1b6453c869b20ea408c2db4f579c960a548758f0d170a3d8c4868feb1f5e3f7c01e8e0d1afe080c4398c51031a30541d28f5702ca385470386b69eaf) (ReplayFast.packedGroup 6 0x4ae68228fdaa56f3cf4610815320954ad690e92b3915e3592958cfb31ac94abe6528cab1bf54ab673f8f8aa5573e642de92a9a3161052953cf3b1ee63fd46bf91f6a54b359445792a39cfa4872950c1ed24394a7e79d90fb20024a7468b9028a53b47e47c1529b996244ea94cd01121fe47ac94c92651ff14a6680890ff23d6002c7fc528da3f24a3294bcecf1f714a5669292939a3a4a4685391f7188a386a947d0fb200247e46928d1d251b387c9409156a517372c6ac8d571da21e4463c836719fe253c67e8f7719da3aec83e8f70a5133b3c7b2505598ca2f8c7118c4520a94a1e60a8c19250b2efc6af527fa4fe3d0460a8bbea50743ec80091f91a4a347479d8f8325033114814527f9a5a389c6948e4124fe30546f9527f9a5a389c6948fab1c8237a460c8df2a4fb372c6e18cc124fa3ca46638f2aa4fb440c6e78c952105421e82990871e7a43fc7fb527b949a3daa93cd0fb1e763ccc80e8f731efa34746928f83188a47ba93bce931ed5499661d8e53223d425e2f59096a4eb37bc8f3525f9a3a3df4783cf731fe9338e66f8e2119c6305460c8d5e9b6f36dc7834c8b929e40b2647cc8f1916497c8f55263a2ae387c68b902898a7314c628926324ea312c68b8e1b1a42314c8fb926324c949d667190a69c1338246719152a4e7427c934d2691e59385e6258e1b1c2e407c6298c511c463e0c7048ce3202640a435b9002a4e3385c6288e23203e455c8ac90291c1249be800901324cd49b66648cc324d7430483b92699b763caa671cce924c9497692e90289e833d04671879f0f820692671ccdd19c6389a70bd01f1c6224ec85990011c2e499e35b9078a4cb3ec479852639e7631446258f7d24b647ba930cec7241d497e0d58c83153d49768fc925b9a2e3e0a92cd25918a6314462591f92052348c6908d1721da3e0c7d8525998a6312c79d8e1b24af346c68c8fb121d940e67848eed2071413e77f8ea7209d3c865df80611e4149563628ee921ba42b44d452539e32419a7b7cee91de63dba86fc0610b5229d45bd846d21bd37a603085a914ea1e7c0238de8a4a33a2477c84530d4142ae78c90aaa0df171c77f906e9ebf3ba46d58f5ea49f396c35388470f9940966668183168a40926a4cdb9087a142c6a4524d9cb61dd402787cca497396c35884790f99492666689490ae24092703cdb31292204470352479b7225244698d489ed739641078f6aa48b333405e9024a48733343b79024a48336cc1278e06a47f36cc01c8e06a19f367c4bb90cea47b36e43848d48a1c3261c8704f899de63b3c6858ea71dd21efc2d78a2d1f120c5a85fcea71de6171c85f4f97999a1cfc7cb523b9a223bac1b750b59a2242d26dacdb51e361b9a83ecdb520f948e66da8f1b0399358677e8d6103b548de77e8d61116548d663d8ef3092148ce63d8ef310c148c663d8ef3178930be77c8c2e986330c477384f0a45f3bf40ab522d9df6043a915cc8b1e1e0fda65cccb91e362f9a914cefd04bd32367888c8d0b81489e7878d670d7d31067758c4113fd48967448ef910b9488e7448ef900c548867448ef90915487e63d8ef31789487663d8ef30d49486e7448ef9051948667448ef90d41485e77886649e0f3c1c6b58632a42b3be46ae8622a4273bdc6ab82889fdb3c5c7f652119e2235a427c520f9d4e3bcc4fb4fc99de63f227dccef31d4e3ee2906cef31d4e0c5a905cef31d4e18b27a5cee91e953c067878d670559358e6b18f011ada2382904cd631e0235b41814e9d987e16443308e9c9abf01842d48a750f82437a752ce55129221c47524e45987e252422a8e9c9887310c7224ed99df6357c76c4ed79df6357c76b4fbb9ce61a9c0b48fbaa40f39cc3588a611f75481673986851f75405664b818315164052901cc970b221ad480a5201992e104c1519014a3ff325c4a4886f202947f664b84a3202947ee64b819920293f96501821f1fca1ce44184fe194063f8410f4e3194063f947184f33881a3ccc07c86a2a053080c814871ea14f429c10150b3a166080a8fcc20306aa0fb28fbc2030ac618228fac21f141227c28f9c30d11d21c042c64e1f861a23a44618e1ea0ab0c343808164a0870dac27580c5116e410c82a81470c1d41564b49054a1070dac8418952a3e30dac4a9905507e61e3284fd09f06d53f6e1b583f306fd413622f803d123627a280cc45f074a4064826509588be00f480c88229fe73fcc22f4ffb9ff6117a877c3a50b6e43bc5bb805aa0370e9401e901b0a3143961d2854d2099336666c83a4a10f421c1c783a4a08f065c14f90e5208d31c663882c7032d308614f909518413f8e19389011fb63f8a809c3272026056a8f7c71f027a2032711c0350e3d350e7118d42a08b4114275506b818a22dc8358942a18343040624f8f9f1e1a6c2db51ed90ae16da8f5c86d17aa032a71dce3b07ca21b2825c07d2096380a8f4caa104b937be6f7825ca3cf00f42a68822a3cb00f450e89e8a3c7254c4ea80e0990b22143578c849c2b22145d18e149c8f22142a78e46a3c3221425051df910a2eca8eec8851309476e35381271c8d476635387d6a3af1a9c17051d58d4e0a726eac183131e37526a9c1830ade354a8e9c183181947460c186faa39f060c3e44d838b22088c6c151cd8b2205246a94c1f8b222c4c60f4e958b22237474a51cb8b22))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba47c853dd952a3e429edcff719d6339c41d8b6322994f667d690a6a7873dcc79953bf881e447a7becda51b3e453a9ebcf771dfe44249eb8bbf19be3ddc8848f0d1dfa2d2c060905f1ffa3bec2078c7118d236cc7729152a7af366c5a38d60a78334949d6906127824f5c7b98ff51efa4efc34593c2a7af345c9da93a71fe94f565df90dea7a73ff463453d1881e4582667cdab079638ba9e4cf05135e0d641e68c21268a40bc23a92ab99224ef29e6c7170d9d4e964ac93a4a78741846928c35188e3fdc9d48cd91c763f8c25b93c31fc612dc61a8c471ea641847d58ceb279a34949538fe320c23dcc7fa8fab19d64aac9d78f3b1afe47da955cd251ee63ccc78f84b71ea64ea48438ce721da389c66f85bd09a61ba454a92ab1f3220ec20a8fd520ae3ffc850917f06f6269c9e48df7199e4f2c7f083c9211229947a891471c9e3b3477f8c3519da3e1c7578ead1b72366c7bb9153168e325c6d78ffd1ac24f4478289af079a4b3c817847527794f467aa8bbb1fd245847878efb081e31a463853c3a5963d4c8308fab19d64f346bf8d251ee63ccc5cb8ff51f5633ac67391f71e764ebc71385bd09a61ba49558367256e4f0c4ac8fe11aca42b49e553cda79e2efc86f867703da35949e692a2a79f3d4c9528ac3017e359495e93cda1b601729e5ce7524a1333e7278c35072616ac7d98e4722be3fa47aa840f199e26bc91553c99cae30d46448f5310c635944a58ca522754f1e1e88ceca78b063488f921f1df63c5481e52a5986639f47a99219072647747d992a4a7872e5c7c89057134e10548508fff10763b341e48ced21123abc7568db91eee454c59381331b5e47fa9e0d3ad20c234949d58f731fea3df413a93bfa2ae456467191f6a77b479436591e91ade41329ddc36723154ee66d58e2ea76f47cc6719262a76b386c7be91f71f06338a9d9c83f24354ec680b91f4a75f4a1c7d853ada0c239029d5cd2519d6339c8308fab1e824eac79d8c471ee637cc7fa8e2719be47da9d5d0611f563d0468b8f831efa4e9c7fa4f41a50e3d029d4cfad18a538ee3cd8485202238ec8f58f3d1fee33646298ff5274e418470b8d1d1ee54e9e69290611ee54e961ac90bca4cb002c93253a3a0f64e864ac90bca73f415c906539d8be642f29cdc951273332cc7b55397870244aa9cacead19d94e4e4cd920ca72332cc93b538f8ef242629c6ce8309d2487a9c5ce87082e0a545a684c321a239b47c553899d0648729c3c0c3243d4e1674288b5243d4e0e04d8f8aa7032c7c7c5537f9c9e18949bece47225d4dee0c586571c5d4de68548e2ea6ef08640439136a6eb398472f913aa6e73c348035371a34a44b29b7ce7f24314db67a1920ea6d7475c7b453579eb23a244318b851e9e2b0c4a59356a4d3427c1ec865124d14c3684f87530da24c329b4c90b1e554cf6808933d21fd4d9e6d493659db64922745c9591e9d32d63c78cb5179e3a347455363a6aa3f029a1cc3d26854d8695180bf24314d7e4fc818d1fce0b7c919535da13e13142e9930ca6b748645618d64a6b330dc16b8f54a6af4864730913aa6ab405c80e535382ba35929a8ceeb1f0d4d3e7829068a69b16bc7ef534b813a06cc1dd930e9faf43f471886b71a623f5a9a4ce7f24454d1e8588f8ca68b36ac96753439ca2235489553418cee3e7299fc59521094ca6431829526514cf683d856720194cee7249306a6730c1487c5337a102485299ad2151e7e4ba2999d20d2663410471e532f9c964cb661d92eea65707fc6fa53299d2e31bc6fa5327a1ae3e7c9745313970a30d49899222a64b3c3c31f912b1ca23fe2991c16d1c2d4c860598fdea0cf2e5c833531f9cc6447a98ecf771d7643a28e7d1cf156d4c6e2fa8441144e49aa98cc85120e94c5e7248c3d22554c5665a8e8aa627398c895530da61a3cb2988d029188a4a72987d07721824c3665e8f2aa6172f8c8f99159188a388a984cfaf24294c1e61e8b6722554c1651a9220a6073cac7945301a042117297fcf271ef14bf665888511fcd4bee7da8e97186e05747a94fd799b23f5c1314de99be6305460c8c1b1bd14be60059264a5ef47e483c9000a5eb37bc7f952f38666214481152f182ba3d3a977c625223d352672d8d48a5db4324975d1d712fd4ba616c920aa5cf36bc03d9202a5cb3a0c91a52e39a4634848a552e19c9a38e296fcecf24154b765f290cca5b7177490a4e959a36346474a5257a2b2495c70f52d99576482a96bcc4b18a240a470d52d588a6486a7d3cccb192237bc6b7901899cb349c692919099c333846728fa72295496e8748fcf1c5d4b4e7be92d319c63cec8ac91ef162e496a969d1f7214e455c68b8b171c354b4638b8e0ca59f1c5c86a52cd855e2a548ac8f40a597412c79e879b19b212147fb92c9a0224032963cc3317fa3ed2962cf7323ea355c6ac928f0f7233b2961cd1d1a4a4b068148e1aa57f18fc53c83251e92401c4a78ffc9fb347dc8538d171c35380e701800b0c4a3f62721ce431c054a9e67390611f563f8c953928719d63ec48768ce3257e3dcc7fa52bfa3ee3d4c61992bf1ea630cc72b8e89096e4b0442c91a52442053465291aca58312dc7a98c331cae3a246b28ac3129648841c98ca519094afe70d8d17214e152451a815d24420e4c7d98d64a4c747e493152bd9cfa487295dd2a91f21) (ReplayFast.packedGroup 6 0x342c6e58d591ab6355c9f0928aa3b339f480b8fa324a14fb66228c1f1ee6338c7fa91ef1e754f869f982e71c3a471c8e58fdf1e961b3c3f493f59b323fb2985cdcf1b96370c8818fdb1982411280acdaf0e62405292fd15720c243ec800893b24be311462c90292616338a92fd3e319c6456492f91f2a7c7455c94793e2a7d34f049f48d7f1fee312c66c8c35189231146448ceb19ce38ec60f906125064ebc85390ed1c4e395c9fa8e571fea43ec61a8c891ea612dc9e7901d1d9a1ba49e4841521424b149e592af0b554fd67f193f519ce33ac6249283275e43b472b8e2718963fdc66c8c3519124f849578bbaa7c33b2472b8ff521f635646ab8c3519123d4c9f080091802415c84993c9251647d480b92af03114f867648ff521f635646ad8d571896421c61a8f5321623bbc6b28f551dce2b3c457894b1e0a26bc1e693e11842479493e8dab254a4f5c0c49017246647d478a928b27da4b429fad2cb1dde4fd49578bbaa7eb339c6758c4920c24a0c9d78e2703463b248768e571fea43ec6ac8d57186a32247a98d651eaa3b9c5678c21256e4fcc8fa93f50012415c9e49017255e06229facf051d92339c6758c4920c24a0c9d790ed1cae389c87d8dcf1b96370c6e98d5b1aae30d46448f53216248549fa9017255e06229fac1a3203a4f2495286e9107610547ea861b0e2e4a9c5b491531f5e00a47e953e9a78235fc83090fb20024fa49fa92c30f3612148088d1d1c2e4a548ec92cb19ce33ac8308fab25064ebc8768c331c4e3fdc66c8ff51b9e372c6e18d591ba6356c6ab90fb1c763d4c8e491f51dde4d4c9f588590dd2468c9aa53eb9fea38ec6738ff719b233ac7d593af21da389c96591c923ea068c6198f5302ba43ec7648d5d26a621645dd8fb32346405c80e8f991d4e36d441d84151faa3e0482b8c71228a3dec8a391490a262da46008e531b6e42c490a91611df64fac67e80290bfa31b48a88027145a48fa9f5d18520423d4c49b92cb03463fdc66c8ce7254e30846b1921127d6322c9bb90eea7eb1e2c78353f38f720f4494593f1a3a244229f7cc351ea635947aa894b135e4f5a9f6cfcd05cd4f5e7278e571912457c7f493d11bf64f36669922aa54b40749e486e9082a3ffc3674c1f988a41849ec53db935e4bea8e4c1a318663b247a987b907a24a2c17384f32142470c79391c92292102c556817121624854777935317764f6c6b193eb1eee39547509161244e3bec834818b1f5e307c67d8c6d0dea1ffc6c14c1fa7b6472c8e386cf183e0d9c7f653eb9c8629a43c88e53244e3ebc8b0818b1df641a29edc15305a2307a8eccce719d641847d59283275e43b4619879b090a404468e8e171c4e3fdc7a9815d1b9e372c6e18d591ba6356c6ab91d9186633647fa90fb1d92357471d8f530fba21645dd91a327b631c47508db5203a405c8fa87b907a24f1c17384f3214246548e391cb08162ab40b8888f17be42c490a93eb19b206d40ba90ef1f5e4a9461082d127994fae7bb8cf519de1b3c9f587170c363ebc6c18edf1d5245429f5cc2124224a948778fcb09b6360c7f68ee501264b9a8ecceef1ac94f2680e86e91f314a2e3dc93c6a7c326bc1ac83cd23ca308438b927ca54b45c47a9815d06b20a840438ca7204536d67508fab250e3b246ae8ea70dd22a549ee883b082a3f547c090571ffe42848c48b691802269c96290b1242a3bd48a88ee51dbe38247d782e30a2a1b3c67b8cfb1eee463c0da8db4a7b7394c9e853e99c761e6c242901120c23f8c9f493db1a3a385c9658d7f1a3a4ed47fa90fb20023eac7a98ee919d6339c94192c3250e4ebc2a48a3521da389c9528c330346407476686e927ba20ec20a8fd5228e3d448508513258a3bd49e583931f664bc478293e112da4afc852928aa7c31ba49ee8f81147a347484753dba0c23f8c7d58ceb19ce4f6c5df8c331cae3a249f08cdf0a92429c7b98ff4a7c34f849578bbaa7c32efc6198cdf1ea64d4c8538f731fe94f6e71393af1afe4f92945c6e927ba415c4d38fd5000a144c20a9189214220ec7668ea70346373c6e58dc31ab235546e98f531c120d9c0ef906f25162eac91f8db52226463c1f183412315491e72d92469f3736cc6dc9112a6f736ac9bd52a782a60b448c54f079e0e4ed29f4d0611f5633ac67393e91fc641847fb8e3b254e2efc6198cdf21f640047a9929525863fd40ae85491aca4f3c42c901d234a3b3437493cb1f323e6c96252a7a752336495393db27c22efc6198cdf279e15248538f731fe94a9e7f19061254e3c7c9e48bbf1866337c9e7854927b14f269e18a950dd23e4482b86e91d9a41847fb8ceb19ce269c1738321148e442c5df8f53152a3e4441d8f7b279237dc5c288631a1a30cc72b8e891ea63bbc69c8f551aca3c14561894b243244ec7318c87223e3bec42053c9a752421c54a8f911faa0dec7698d0d1d4e20ec7be93c9082a45fc81f8f811d3e2efc6198eef1a723d5442c805d234a47649e58fe10f724fac2f787df0aa2453c9eb8db1207636e488e53eb8f723a9c54a8f9110763df49e38f871b721ee454a8f911faa0dec20a917f207e3e0441d8ea719be4f249eb83d5229e36bc6d89153167a44729f4ce27275e4fa46bf9282a7d341846758fab19ce389c9d78d7f27c94f9e7d693b4a7cb3cec9f1cf0723ed4f869e193df952a)) (q (ReplayFast.packedGroup 6 0x492c73751b1995646c28c0cd0b0b5e1b047ef882f180e3ffc8c0918727764a9c7bd90891ac6501c6a68daf1b561b3c8a98dc51fd9501e61c8a5f0d063bec787937ca7772f1c9dd5211a0c24fb46738e2721da3dcc7fb916d1e66484473f8e791fc63f8423086e91ea61d142698c391896336472494071872395c64492af1775501e6b28f5512b2252c95489af236148468308f7319ce43b48b68f331ea61d1461c8e571822389c9f68ff718963364644921109a634ec85152119fc64f346b28ac312964dbc1c98ca5190946c661c8e571912329466091b1190a46b431d912f2246103c9154db997a63ee49ebcfd523f54f3642c93fb234a4f2a851c6e91ea61d1461c8e571c92322462590a312b2252c95493cd187239245dd805d1b724f5a9e6cf5527de26bc4588f8b089224848918e47235a10ac9e6912ea1471d1461c8e57191235949578bba9b73475c9c04c179cae4aba8e7cda11b4642248e78c16a2db3d4c3a28c391cae39246448e8322da405c0c491a322b63fa48b08859158e35949f78f8b129627cc6dc8dfaa2db3a0c7a98745187230447248c4527f63594457921d14ee468c8b68ac71bbd36e6651922ca7f7392462287dd00ba45b48eb8ddea80741846bf94029bef3a0c95052dd9cf2102496e504da09a49828ded20f209b0de490554059f3e482a9bbcdab229d48ee71a8ced019248eaa01d4031a2e386c8fb93a71fe9500e7d593c119d6339c78393e5275e43b4713940326ee339c6758fab27ca4ebc71390ed1c9638ec7838d0d1da650147a98ce719d63eac9f293af1c4e43b471d8f071a1a4ea47fb904d0d8233cc67a92cb1dde34e469a850711da47647f091bd1ea639fc7258cd9210e38ec7f58a3525d62e140c0839325da3c345808b1f124237dc8b891dd18de31cc8778c712546487c9c682df1e2a1de42ac87fd277a408c23a8c21205e36ac38b8e0d0d12298c1398f7b1ea22104341905d00f6368c85b84db238146f68538f731fe941367a98e3b1a1a4ea47fb8eef0a0e47647f083d1209a39fc49c8e4b19b2421c7f58a3525d62e140c0839325da2c046fb917123ba3bac6378c7321de4a8c90f82df27d64b2c58f938d0ef215643fe93bd204611d4610902f169646f47a5504da14e3dcc7fa5405a7863bbc69c8d35280a0abc3748ea71ea624e47fb93a919b2339c71d8a3525d64d549768b011fc23bac8778ec127d63d94965883b082a415c49091451ef63df48c58f9b18e22d2c2738d63216e36bc03d826ea80b429c7b98ff4a6ef3f8c06f8f06a8073d04a0193771fc630cc7a98e4b1cae38ec6868ed31fee4ea466c864126a6218c42c8bbb00ba17ac8d1916123ae3bec9fb8fe105963afc69c8d35119e50146788cef209a33bc6788cf526ee3f8c725864118663d4c9a9805d23ae4fdc7f08ebf05962eec8b08efb10b2468c3ee917122de05746088ff72752336471d8eff0b8e4f0c741921d243e43ac86482df1e2a3c345808c7324524fa47bc838b12e63d447bd914507a23ffc8509089278e36e49fd504da5964f444158c7127fe4f0c8268e5f255d413696583d1210e38ec87590c91e1a2c04877904d107617442798835241642249e38f871d5e36e426d8f932146291aa02ce4b27ee3f8475f83d1059645848ad8e572752501475f83d105963bec7fb8ceb1d06487c87590c91e2a28ac64f8f0d16023bac965922d21de3c244a78c6d0a260e2c4b99081232a451c8109185254e48547c38db71916376c9085405a7863a9c930883b082a415c8a28f7b1ea23df47cd93fb1cbe4abaa01d0a71ee63fd2a00cc71257f11ec95f50c19b563eba6efcf8b21922c0462052a9a5964adc2e392a924c14fe642093f904dd3f2e7a88ebf20ba3e4c7578ee319da45548509195016e102c4478fcb1bbe4852851d1c31b0636bc1f0884104de1c54851504d89863c347a8905d209a3e4c3658edf08ea430464a9062a7ff3a0c90f8a2b21d54fa678285e327d141367868b1f1f263b9482653fd9df6336478693fd1e1a3bec8438221025226dc82690ef004e253c63653fd98e23e4c8038eaf1ffa294467653fba1420f4477d8e4b1fee33646738e3b21d643247868b011dd643bc9e38f871d5e136c7c990b718e236bc207884104de4b2c9fcc5e31ac54fde73c862121914dde6198f5324aa429c7b98ff4a4ab057451a9254a47f3a0c80b862123462b1c86453e1a7d643ba9aaca170c424bb29f5c5af129e3f7c8ded1bd001d4bae73f8feb25d643aa9f4d02318414bb673f92ed24314f069e0925f27d24fac8308d7f27da31246228c8919d6339c71d8f53214e4a0c7fa927f275e43b47138e57187247248fa82f71fc639d47779251255e16aa9f5d3c124be4fa46bf906127d64d5494182f724fd4d563c58f06a7d7418487d90011f563fdc6758ce71c763d4c3cd848520223f8c9f58d571ab6374c6aa8d1d1b9e4b0c94a92831c2e313451a8ff524fe4ebc66c8d0b1c4e21fc49c93551ea64f8476191f5202e436c4bf8eef27954f8673e893910fe342c7a98a351b9635646ad8d571dde48641c991dd2546405c77891f527c24b129aad01d254a4f247538ecd0dd220ec20a8f81207e3bbc8a790a1001e36bc9628fdf1c1239d492887e91b3246946109109019a3bac5c79135010e43ba9f5cfab1e0e4f941be8f40a3933b0c1e8893910fe) (q (ReplayFast.packedGroup 6 0x190442c8bbb00ba48fc8d1916123ae3f047e193ff21d6432475f900d1e1a2c04775934723da40c46455403a75233647d68e28a81f503c5f1893b2002418487d5177a1f633ac6739295250640749d78f4122ee389aa07d40f1892500c6758ce7214635fc83090fb27d24f04a078e491892312ca018d251a3a3bb46758ce71c763d4c94a92831fea4ebc7138c85281e500c83092951fea43ec61c8e5719123d4c9fa8ec71d7e40748fa9017255e06229fad3e919ce33aca078c492806418494193af1c4e24e494a8ff521f630e472b8e3b1a16312c84393c11c9232246e58d551ab6355c77693f51dde4f047a993e919ce33aca078c492806418494193af1c4e4a547fa8c391cae32246688c4b1c763f4c9c092ca99a347d480b92af03114fd680e8ea7055e45dc374940b1eca4b2c8fa883b082a3e0481f8eef1cf2453c7ff9187001e36bc3678fdf27ea3bac86482950de222c47238cb7105648447fd4c859fc62c5c6428b171cfe30e472b8c89255e3342642d01d055e45dc9658c5f1d8247d49e58d4d12fe2c7c64250a3a1da4ebc6bf92fe990b475c9564c5f855e24e46858f651f02003c51e8fdf0732317a9c0ce831872395c7248c89255e46c44589380a7d3503c624940319d6339c9f48d7f20c2503c61c8e5718223fdc6258cd927823124644940319d6339c7a99283275e3d047138745190a43ec94a8c4925063d048b6901d0dd23fd46928d1d1aae3bb471d8ec7281647d473c93471f0249846788cef214532167f18e7f279a3594561894b26de0e4c6528c84a7d343b49d78d7f25ff41849415347947a30049a351cb9f1627cc91552f38ece4bca8bbcea70b5e342c6e78d551ba6356c66f89390dd23f7c603800f229e3e046d78fc903be454aa07cd7f2806347483090fb20024ed47fa8fab0f3612148088d251c2e373c6e58dc31ab2355c9e08ff719d6339c7a992c3250631349d790ed1c4e395c725940f250643ec80092c31a3a4ed47fa879b090a40446928e1719b2421c7d58eed1c763d4c8bb928321f640049618d1d0f3612148088d251c2e4ed47fa8cd91f5635646ab8e3b1ea6472c7418e4b18223364619815d0c824d4c91f87dd10b22eec02e91f522de45c48d1916123ae0f4475f921d243e3bec9ff90c91f160b7c78a92cb1dd631cc4f58f0d19da43bc91482e7129e4fa497f51cb9e823bbc49c8f531c9643ec80092c31a3a4ed47fa879b090a40446928e17210e355c71d923f23ea0f4475f8fd32596472c85892151972320493e8295158e468c9c2938d23e149f67418e4b189a35646ad8d5721923e2c7758c6f18e624842618b1f19da479417391c70d9e3c5c93e8e831c96395c65b924b1cde48440c6921f0ef233049034cb99d7e32e414a8ac723464e149c68d5723e2485265ccebf1d06392c6ac8d5b1aae43247c58eeb18de31cc58f8ced05ce42848e3840b0d9e42c478b91e51972479472593ff031a331c64a930a9973458493e5177a03a502c8fa8eef126e188473c8eed28163b1c3748ea71c96373c6e58dc31a4a35546e98d5b1aae4fdc14a84e50de2475c8b391771f6650247a08d0b12720abc7b2883b082a3f547c0903f03e6453c8bd8fff230e2da40078c011b5e36ac3678fdf242a454c7d7861b27ea3c7461090b5019a3c2c89c833310f2479465c9211197635daa07cfe31d1239fc50b8feb146a4d549758b85072616ac97691f5160247747d98cb71dd643bca04924b1e8239bca078ec11d8a407490f88a11982331c821540f9ce60f447868ced05ce428482b820b1eca407490f8f1511423304663904306b63dc2a06cc3302ba19046b2540998664d4aa05cec70dd23a9c6e78d591a4a34746aa8dd31ab6355ca058ec70dd235646ab8145281228f2a05d40b1d8e1ba46ac8d5700125024600540ba68e342c49c8f65107610548a78fff214236bc3678e351b2e454aa04d0572126498467893c6a423331c9854cb7996e32ec73751cb87a224e46858dcb1ab2356c6ab8009180238748e391cb21261b3c9e38e3519e2365c7ef8f4b0fd23fb28f8cdcf1b96370c6608cc7192a410c82283bb23e14fd647687a90fd24fd4884527d8312203c90f938d0ab21ff493e90230e2e30827e9cebf07a224e46858dcf1b9635646e98d5b1aae16bc3608fdf105e003c1128fff214246247b086cf278e38d490a8a511b2e48e48df8a7b1fa5500e9e094031afe48428afcc11162e39fc7248c45255a43245808921163e31048af886aa6db342c2d787bf26da3f7a9b0ce79081243229f0cdf7234621649a04fe793f23f9a6fdc863052a447c8c0cf5508923e2a9f6ce9924c14136763904ca42338ec8308f731fea47dc79d8c4919d64ebc9088f4127da339c71384d321da30e472b8e491912312c7fb8f53230205b47f18e7f162e37ec15786e91a1616bc7ef800f1f023d947608fe108a64bb47758bff27c137ee9658d4d163e4ab456388b1234a48646528dfaa30341847b98ff523ee3cec6248ceb275e48447a093ed19ce389c26990ed187239246258e3b1ea63ccc741918120c23dcc7fa91f71e76312467593af24223d040b693eca3033f8c58b91d91fc20f2423083d123024b2c66893d122be2c7c9568ac7234646949b04dfb829a37ea6a6ce49162e46c2668cf53031216ac9b0515f9872395c6238c8922be3fa49158cbf19a2) (ReplayFast.packedGroup 6 0x1adc83c90011a4e40a479d93af1c4e37446e68d6d1ad635a46b38c1521fe3cf478690710876248458f91ed1ff23bbc35b8d4d1a5e34ac6098c4520f2400469390291e764ebc7138e2918724fd473c9381127235ac6b38e4b1d8e1ba41578f65107640fc7a891b9200e139c77d910922c23bac45890c8a7034e0480e4d4d9a9a430a642c79b090a404480986b7281e43fc79e8f471dde38ec7e9879b090a404480986b7281e43fc79e94031ea632148619065212e39fc7448e4b1cae30546098eed1a3e349c6958d2f1c52386c9d78ff520f2389c80090291fd628d497583930b5625fc9aa84c31242477465b924f1f8239bc62f921f0ef233047dd509799963362832c79b090a4044809940f21fe3cf4a018c8521863f4c35b8e4b182a304c71d90651ea6347c6938d2b1a5e359c6b48d6b1ada37346e88e1b275e41e4713900120e24bac814506599963362816c93907a24fae3608d0b14a24faa984cdaf22a53d1e8188cd918a241e4800925ca063347c801929c98bf40747608c5e990b332c71d8fd31a161e6c242901120261adc7258e57182a304ca0790ff1e7a414c7a98cd91a3e349c6958d2f1ace35a46b68dc11b9237346e88e291c364ebc7fa90791c4e400449c9029190a34bc6098d2b275e389c49c84852022404c35b90791c5237446e68dc91b8235b46b58d691ace35746858e4b182a43fc79e8f531e1a41c421d892123da3fe49fa923f203a3a9c76386e9055e483c8188f5f107610540078c0112d607cc7a891b920423f7c80384e716323d1c88885690bde4c22642cc85127241e47fa8d0b1e7a3d4c24286c10b5e3f7c4178c07001e3d9c7bd8f810d0636bc7048bc706ce4eec93090d91dd6407483d8df51d0648fc0668ac723ae3f048d18a51243a47b405f902c990b4b2c6428e291fea37346e48dc11c96395c79e90531ea61214741923f21d63f047e1829509ca2b1c37888b123ae3afc8b891a3243a487c9c680bf05be22bc3bc910120ca37046e49097127237347758cf114a244e47af91ed2106478c2558cbf208941968328c81196e3f6c6609032990b407476386e9055e483c7af883b082a3f547c081f321422da40078c011fbe3c143f4907b019a32147a980cd13d6021c1508df509ca45c470c81d5204532168f68c85190632046118cf51dee3f0c73c862127ee0a5427288b1212e386465b833320c611d49554cf5819a428490a8f1f1f5e33d414a84e5158e1bc445890972352477c82f8efd23163bac5288fc11cf224dc65b8e190666258c8f290752106440a642c0cd1ea238a47fa8dcd1b9237046b58d671c963cf48298c851dee3f0c31093f7052a139437890971c32391c199882b277a11d464a9062990b48547d78e4b19ea1bc44588e4727a23bec7fc8aa7200d4b5e8e192d71a46348464251c39a363464642d3af1c4d4d3e374904c99eb4fdc6fa8fc11dd60d6c7c35033998e4112880d101220640cc6b78ffaa0cb35ac6b38e4727a23bec11f81dd1ff2419417880d9232a416c9e38eaf1d5a31a2832cd6d1ace41a43f4907b19524192816c08722714fd649c8e291fea37246e08d6b1ad23f047e183d11d7e29449fa91b909e6209c3aa85971f0e42c490a902d06b633d47af8faea37337446e68d6b1ace3d448a9807b200d4fd652884e709b640b47c391d1098d4ffe7258859177601748d1916123ae4ffa838cf0d1272342c87f8f3d090a404480686c10b5e3f7c838882f180e003c4db90211ef640d48f68683129e36bc7a38c791b2638227e9c79b090a404480986b71c96304c608940f21fe3cf4a018e3b1ea63f4c6258c45187241e466c90011a4e34ac6978d671ad235ac6b690291e763d049d787451c4e4fd43cd84852022404c35b8fd320f2503c87f8f3d189633647148c13188a400469390291e763d048b6901d1a5e34ac9d78e270dd21d147fa8dd11b9a37246b68d6b1ad2359c61c8c591c9630447768e3b1d8e46e476386e91c963bb4826883b082a3e047bd9021268e3f0c73c934f0de23e2c8648f0d1dd62c0464591eca3734b2c8dc87451c962c7c8d851b9a1463e2c6fa8e791dd63f047e193471f02424c82d91b91f724f1c7c38eaf1d5a364c8df8d8917a631a491c8ff91e164f4464253f5a18639fc9e693f51aca3e2c8648ac312b23c347758b0126de41ec8f68393169640b49a791c3013d32164358c40a1471bc44588fb327dd40c67c0903124c233d4678902ca69f3ecc7238f551df64d3a7e9c79b090a404480986b7281e43fc79e94031ea63f4c3cd84852022404c35b940f21fe3d4c8518ccb1909428e3cd84852022404c35b940f21fe3cf47a990a3199633627e9d0c31fa6304c68f8d271c3641e4800929d20523d0461992549fa7332c66c4cd19ea64d6e4318b8526b54fd67a98ac70de246947d9935aa14b171c852906f1c1132167638e4b18263bb479e879b090a336468f8d271a5634bc6b38d6b1c52386c7fa907920024a748148f41275e503461986411c4e2eec02e91610dd2475c77d93f71f823f0c9a38f812126416c930904d19e24b2c9e393d11d5e3ab46348ff8a4bb497479d53c19e1a3d448a390ff1e7a12148f68ffd136e3fe49f4c63f2011428e7258c131dda43fc79e84852022347c6938d2b1a5e35a46b58e291c363fd483c9001203a40a494e8e83275e3d04713940d1866)))) (q (q (ReplayFast.packedGroup 6 0x41949d98ccb27a2336479e90ff19d6339c8308f731fea47dc79d93af21da40b468b8eb5276940b666593d119b23cf487f90611ee63fd48fb8c1f1c36425c853940f1e763eac66593d119b23cf487f8ce719d64ebc876902d1876395c9d98863258e3ed488f86451cce32ac89d502d86fa3d0275ace4f281e30ec88f89191dde44aa81dcd6518ea48629fac54925e14ece23a8cc720da4eca84bd40f19964f4466c8f3d21fe339c67590971b9641847b98ff523ee3cec9d790ed1876395c8ab8dc71b3637146dd8ca51956330479485eb265e4b2c9fa8d17276a322489d53f5852a3cf487f8ce719d647dc79d93af21da392c71390611f564a1c60f90a71c3634349fa93c30dd2171c81d8f41127216bc7ef936d180e003c7388ec71d8240d47f18fe1214a285c3108f0d1ed1425e8328ccb27a2336479e90ff20c23dcc7fa91f71e76455c84b8eb519964f4466c8f3d21fe3fd468b93b51912339c67593af281e43b461d8e57194a32ac663913b20d93ad666593d119b23cf487f90611ee63fd48fb8c1f1c3634348538ce719d63cec9d78e2721da3eaca078cc7235e41b46d884b1170a4cbc9658eb519964f4466c8f3d21fe339c6758f731fea47dc79d93af21da4cbc965829510c6429c7258c3b1c4e3eac741911f17fa3bbc9fb8f1321923f848778c6f205a3a5c7a04eb5a7861ba42e38eb510c6392c61d92c7223d3ad67a089390b5e4db47ef8eb51ce23b1c7608c071dde3f8c7f0924904963c7c9125097a76611d2832cdc3235e366a884ce4b18761d1488f8919225540ee2e3932f052a218c7258c3b0c82447c9fb8efb17fa3f849948fef1d823c342bf920f18424adc7ea85e30a263d229fac29510c6343479e90ff19ce33ac9d790ed1c9630ec71390611f563a0c88f90eb1e1a4b1c7a089390d8216bc7ef800f206a4f126cdd3b308e931767638fb89fa7392c4318c371fa54ece64a8e1120c53f4e88f940d17fa429c7aa8d170e8a4ed2a07cd7f281e43fc79e91b11fa63d4c3cd848520224ecc7148ff520261adc83c8c5d1d9a3b0c80e8fc11b36063480b4d9ba1fe3cf48298c951b814e76846902b19064e72759ceb321a938ee73b8e3a9d6742a490a4e3b95ae3fc262ed3b31a5e34aca0790ff1e7a46c43cd84852022404c35b8f47275e389c83c92591c523fd462e8dd11b9a35b46b58d671fa6500c8298e3b1ea63acc685887f1272366c0c68b8502060bdc86193f51cfa4a8c05f8eef24314fd680e86e91f224db441d84151f02415c777870725963dec7a890a1001e269c9e58fdf1f823c143dc918b1dfa4fd4a03905f1df6103c1378ff91b5e3a8463491531d5e40ea9fad3d12555366e79e9053192a3702759d40f21fe3cf48d8879b090a40449d992591a3e349c80986b71e8e304c7a08d2f1a564ebc7139079200235b46b38fd31c763acc54a86e91f2220ec7bd8d9b1dde4fd26cdd0ff1e7a414c64a8dc09d674ecc714940f21fe3cf48d8879b090a404492c8c1320261adc7a390791e8240749d9940f21fe3cf48d8879b090a404480986b71fa63bbc759503b9b3640ea8dcc2b306724b029c0c549096e4b029fac86318663d4ca048f5520523c1470d90691c9e3bec88f4d4d9b5614547064fa39c6242ca7bfcf7f21b14e8e78285e327453ace87f8f3d2362347c6938e291fea34bc6958f47275e389c64a8c331ea641e4800879b090a40447598863031a50246b28f55202e40a47828fc11c361ee41e88fa29d6743fc79e8dc120a53e8e7278fa3201a068c881cd6d1ad23b9c4ac907b02a646740e490d89b8337346e48dc11922330466392b9a57244029e8cdcd1b92370423a8c9520c646be6608cc7260546c63cd8485202234c468e8d251c2e33627e9cd7f281e43fc79e92590f3612148088fd32766404c68f8d2723613d7e7e08fc3247745ec850923aa6f34de490a4cb79b62453a970c92125c1438e8718ceca647037c9914f139f162c0486451b18d6e400c9464fa398663d4c431818d223e3d546b2823f115e48ca95acf5303122eec95a53b3a81e43fc79e8ccb19b1494622993b324a147668ec883f08a6405c7d1921aa80f3c3479e848507ae19348f68ff9171e41c67508f76990b1ba490752598f361214808925919b234ac69790ed275e3d1c80986b6a06340c47d8d0130d6d4ebe9d78c1b1f61496692c900120f2404c35b4fd39dde1e6c71d940f21fe3cf4a018fd3190a312c66c90711a5e34ac6098c45090a404480986b720f2400469390291e764ebc71389391c523fd46e88dcd1b9237046b68d671a16501c96591b11e2632dc7388e7f1d0639e4861901d1f823f0c37482af1eca3d7c20a8fd51f022da40078c011fbe485478287e91e3e3ebc83d8d611dd629446fa91ed235e283405790f4996f38a46b68d6b1ace30e46448d0b1c96395c79e90531f160a5456386f11162468c7238fe9196e4f4477d882b01ca3fe48818ffb1b5e3b9413782f101b23f5482d920118d23c547598f65243e40728d8ce4b23613d1e79d8f471896311483c8cd92002349c8145033a3b63294655913c9ac342847c3835b1ac1440e6e08dc91b9a440c8198fda9ac345fc850918b1f0e366c6b05407927230e46858e4b182a16bc3608fdf105e301c7bd940720d236bc77d8e0922c24eec4588eeb1be941c66978d2b1826311424290112026) (ReplayFast.packedGroup 6 0x4004961815d252a3fd46e78dc31ab2374c6ad8d5718be33648438eed1dde2b74a0492ab17763ecc6bb913718e2390c7508db51eee40741e1920723a2505a958d2cb0c4a48945dd91611cce4abaa0fcfe31d12502c9578bbaa83b507416b941ea83b421ca0792eb2596339c67593af21da418487d92951ba6370c7fa8dcf1a3a356c6ab90011dda30ec713941d19ce33ac9d790ed1b86373ca0f8ab915ba4aaaa0ecfe32702507480e8ecd0dd242fc9ee82e7082a4b147ff8e7504960af490c8ee725620e4aa10cce719d645949d790ed18263d0482193e2a83b3a2461d8e571cfa50746b28c7524324abc2d5541f98763ed4a0ecc3b1cae2eeca0e8421257150768b08e67255d41be2898c7920de506e0139114a8332ae47a750bfa0ae42fc7dc80271b05505e94591f4a37f00246009057217e3ee401391bea82b3bfc42c8bbb234635dc6388e431d420c94a0951379dd62e3c3dc90ef23ea14fc49b9136a57333046638c952571504e0d18eed202e47d43dc8f77134e0f0c79391d1258a3bc467f92331e2a31b2a08c6e927ba3f5428984151076178c9538029214947c674492af17754e3e3128c3b19664e3a821cce719d645949d790ed20c23c1c975940f16c6410c7f191f118be421c61d94111d1230ec72b92af177550467aa8ab925554f6663a93d8a0871e2c7834cbb9e0e3a7c65d940b214e3dcc7fa4cbb9dfe21645dd91a51aee390c7bb8eef0f724f2c7f04d779876002c7299160a15b42b48538f731fe94e860a093a0a6171e2c7835207982a304c80b8a772346315c42c9408a3e315248538f731fe949f685f8e36a1bb20ec65b9044a8171524a044cb9946a32fe2a49218a15b39f451a8549243242b4a045165a5fe41849f253e399d6339ca078c131876418487d93e32002392c62f902d275e3d04713916520c24f8c609902d1e82339c67593af1c4e317c72590fb2002503c61d8cbf206e503a65fccbf1fea32e483093e3182640b47a08ce719d64ebc7138e4b21f64004a078c3b1d0646a47838d571ab24b0ca06864124aa017491f8fe323ae47d48648ebf1dd64d1c84993c69973407465c8d571a3a4b0ca06925517763f8c8b08ec70c4a4d1c9658f81269d32e68308f72997f339c675902d275e389c7fb906118be3364725940f18764bac3659295214e4ed4a06864124aa3b4c5dd805d1fc645848eb8efb0c4a002c9fb92cb18e23f8475183d105963afc8ae93c31d4e171c9a7883b082a3f547c090571a72233c69b91471ea23df4850851318023e6c9fe921522aa37d46eb89eb1f261b4c87751659eb2459465f8ff5203a32e4961864128163f8c74491df2246476c8d2805d21ba31d46b24cb9a0c232fc7b98ff4a3bf3d6461d8e57258e4abc5dd540b9a3a355c3748e4b281e30ec763940b268e47d47c093f7237a1bc49658cf58c4a391a65fd40f20c245947ac8ce719d640b49d78e2718be3fdc94a90a7276a4f0c32086e923c63a9c6868ed319b2392c61d8bbb00ba45848eb8efb0c4a002c9fb92cb18e23f842e38b111d463b04907883b20ae451c7a88f7d1f3645547718c68a08b20ec7c090571efa3e6c88e51e38dd219047ac8e4b20c2503c61d8e57244a4bec6b292c7259619147738c7518de448c72392ed0de23f8c9fb90c9269e3f8472f8415059646b47ff8c7d057931a67c98c690da63ff28b2d0fb20023eec96193d89f773a0c7ac8e4b187619047dd86411d06392c60887dd10b201748b291a323ae485c90e4fbb9aca4b1c6378e470de2432290bd3f7242d46a68308d1d1ee546ae7aa8d65080622bc89e90db2439457675f82cb07a2336461d8e4b281a2eec8b0800b18e23a8c31292cb08423bec02e91d722ba21648d591a9234619048438e83243a487c8758f1321920b7c78a8f0d21de3bac4a78fbb18762ae404d8fd1195232c483a84f5056d3eee9de81192162002441391c71e4e3f2c6368cef211140b683092ff27c9317e87d900118a24b0c9d452eb99964f4466c8f3d21fe4bac6928d1720c23dcc7fa91f7276a317c66593d119b23cf487f8f3b281e366c6738ceb275e43b472b8c3d1912431262fd3b31a2e349466593d119b23cf487f90611ee63fd49da8ce719d63cec9d790ed1cae503c61e8c8921894bae66593d119b23cf487f92eb18be372c6cd8c1f205a41841be8f0698bf4bac66593d119b23cf487f93b320ca307c816906106fa3c1a84bc863187a425a927d2391f0d4d564318e4f187a1d1488f9097a256278c7aa502d970a40b49758f5919964f4466c8f3d21fe3e8c60f8be324be41847b98f071fea429c7f580df1fc54bae66593d119b23cf487f92eb1b96366c83093e51f56425c7a052eba0ca4ecc66593d119b23cf487f906127ca3eac84b8f409c0f45546b88e06a44b30dc16b8fb4a12f332c9e88cd91e7a43fc8308f731fea429c8168f5919ce33ac9f293af21da218c7779408a05b332c9e88cd91e7a43fc6758ce7281e40b46e590611ee63fd48fb8f3b275e43b472b8c3b1b36425c68b93b51912431275ac1410afe3d3a84bcccb27a2336479e90ff205a372c8308f731fea47dc60f8e1b212e503c79d8fab1d6a372c7b98ff5214e366c4318ccb27a2336479e90ff19ce33ac8fb8f3b275e43b461d8e57258e3ed488f86451cce32ac89d4eb586fa3d026cdcd9b1b7617ac6608f28a05b)) (q (ReplayFast.packedGroup 6 0x3f7a824ce7f243945a69f190611e0e037c7f185071dde45948b48c5f19ce33ac9d78e27192a421c97593e31cae503c61d8f591cfe41249e182af127232446638e11255644047ed8e89255e16ac91150839b42369475386e91efa17442604fdb9fb641b47748f1f124e1554841906b04823e82824ce4b1876395c6088f731fea429c90bce89255e2ce40c488b1242e4a8a8b4d06118be421c95c93e3209245a29b5ce551dca4542908ccb10dca41d2824d06106fa3c1a976c1df25d933ee7ea8f8120de003c67d8fdea1df18847b450cf8a3e433a89ccec7259642fc00492150fde0b9c37b8eef19b244e468581850a3e482437486cf21de48e48fa89370c423da4272904918424adc95490d9242241ba89ccec71dde433c7ef8ec7217e0b9c7738cf719f633e41a98ced209a30848fa8fd5066624dc310906f22723c349b552118ee642d2824c0cd0666386291ccced1c6a33f45288d9720de29ec91c50ef9e1a2f2c87752ed804e3cd2867cea70b5e1e9429184931eca1ba441d84151f02453c7ff9187219e1b3c6b78feca573373c6e18c91257145ce49c8fdea1df43bc4a7906ea2d31e6c242901120261adc87e90b317c6497c7779168a207073c76091bca2d3418487d900119ce33ac8b293af1c4e317c7fb940f18764f8c8b492c322064a547fa9087192a35646ab8e4b21f6503c61d92eb22e6421c6e18dcf1ab2355c725923f23ea4bb49089048a2e740741578ec722e63b1c8438dd31b86325494a8ff51b9e35646ab8e4b281e30ec97590bf05ce002485892ab1e3647d49fb86f11c8e108495c5173a59618948b088b127ee47d40e79261082a3e048508c011e3642c495551039fc63a248818feaa2d349fc9f14f1b839e33b471a8eeb14a23c6c8778bcb0a7e37d427288b122d245cc6bb8c431bfd4126965938f2571484675f8e831c961b0449c83d127e14bb66e18dcf1c9630ec3788e4708424ae29f8d0c91e263bac8778ced129e4fc293fd0611e0e503c61d8e5701be3f8c744927f255e16aa93fcfeb1f5a429a881ce57255e16aa9f1d3e322064f8c93f90ff1e7a312c66c9087192a370293fd3e3183e418497f927f25da4f8c8308c1f25fe49fc7278e57281e30f4644921105ae18948b08bbb1eaa31848245211a0c243ec9f18c45214e307c97f927f242240746738ceb275e389c6e78dc31ab2374c6ad8d5718963fdc66c8ff5210e503c61e92eb2596171c6a18eed1d9a4f346738ceb183e4bfc9d78e2720c243ec8008dcf1ba6355c625908718b24e044418fe3255646fc85853cd8dd23e6485f8fd505ce4b149e68eed19ce33ac9d78e2720c221645dd91a51aee4f2c6388db51fc54f369d08f55256e3c1455c906f12da4aaa6a1ce4f182231146a18c3d18b2497c3a286e91d7a3f8c73f93cd1eaa3594561936f072616ac72389e31fd14bb67ac940f1dde4df2881d10321fe3cf48d89258a207339c6758c1f21da4bfc9d751f19cae30f48f8541598923cf48d8879b090a404480986b71e8e3d0483c90011c9e503c61e8c5918964a343a29415281e31246228f3d23621e6c242901120261adc7a38f4120f2400462c928d0e8a312c66c8d2f1a564ebc71390a7218e40743748dd11b9a35b46b58d691ace500c7fa8e4f182230f42e391030dd21e6c242901120261adc79e91b120f24004946940f1d8e3af49a790bf1f86154448f8415148e39e47b392ed177601746bb916123ae3fe477d93731f154bb69d08d7520f5440e8618e7f279a3d546b28f051586440c77592eca82b4b2c9acc62526b2504e8ed805c9aeb054c6ba4ebd9d8e41347c09346a6fb393c61e937d1eaa2eec8b089191fd148466259087183e370c64a8dcf281e48449c792b8a423311483090fb200240a4a0790c722ae339c6758c1f25fe4ebc71392111ab2355c6258ff719b2429c7fa8e4f187a4b2c0d18ebd188a418487d90012052431c8ab8ce719d6307c97f93af1c4e48448538ff5187a504c42c941523463b0c9d85413a742308495b85e32826339c6758c1f25fe4ebc71381a320c243ec8008d591aaa312c8438c3d18b23bec005842117fa31c47218ffb1eaa3a847728f491d524e042898fe31d924682a09cc3d1c9e476c72b8c8928261914655913ca82730f46448f5518c2412275ecebd1c9e30f442c8bbb234635dc8b0901718e2390c77d91f51d423b0ca094ebda742308495b82d11d7a45840c4901723ea3b0c9f94ebd9cae312c8438c3d18b2322477d800b084231c47218ffb1d523b9475e8fe3096e39f46b2894b23553af67508dc31ab235546ab8ec91d7a3f1460083ab21623c02863ce4f1cae30f464487451d06431c7418c1110b24fec8d19016a18f3594457894b243a45ae8d5916103114df67278c3d04662ff49be53e399964f8c87f8f3d20a6336464a8dc09f473e8c5f14c319eb230ec6088d651eaa05045fe8c3122d644826efd0171bbd427687f8ff92022427480651d18f723b2487f8ff91d42404480681a314d23ddc0df83c31ea247448638eaf1f864a2a9f1d40f19ce33ac8b293af21da304c9f18f4120c243ec62f9001210e50846e18dcf258650746738ceb22ca4ebc876906121f64004961940f1876395ca0f8ce719d64ebc876906121f640049618c5f281e30ec72b92b119ce33ac9d790ed20c23fdc71392eb281e3bfc0d18ec921f6) (q (ReplayFast.packedGroup 6 0x3cf487f906121f61e6c242901120261adc87e90b317c6497c725900125fe503c61d8c1310c63d04884911f258e4b0a695cf151c7943be73c90ee98634bfc609906121f6400462f8f410b5e34b469493af1c4e1b0472592951fea35646ab8c3b170a063414a8e83202e4e2488f921f21923e2c8fa8ef11df6246478a8eeb1e1a4c5c81e92c30a263fac8ca8fe31d7e33b262fc86322123d1ea0692c2a7c71e6c242901120261adc9f18f471826317c7a0940f1fb6500c61882f721863a2461d8e572189317e6188c5f27c6500c830879b090a4044809940f1fb64bac7ac8eef21fe304c35b8f471a56414c61d88630f3612148088d671dde30ec43190111c2e2d8c7aa8ab92555359e66c8d1f1ace35a46b58d6d24ca4df46b28f5525663b9c2bf8f0505ae41ec806909d02a63dfc5234c3198be3d64a078fdb0f361214808901327c6500c8308c311a16304c35b8f471a564c041578dcd055e3d646858c151c2e49c4769932f201a24e437485af21063f7c603800f1f023f240ef80271c2238226e6ccd91a3e37346e8907920024a3449c86e9265e4034a0dc5af28354c067778f5918261adc7a38d2b28060a543cd848520224c047778f591a161adc61d8c5324e24c8c83c932f2186407480689390d8216bc7ef8f451aed4c0666c8d1f1ace35a46b58e2920f2400480e928d1d06392c997926521923c4c7c5900d1dd647b47868c8b26024022618c6b71e8e304c7a08f591876218c6188d1f20f240049468e4b2212447c96392b298633bbc431879b090a404466c8c5124e2392c6184c5f98be323c9f1879b090a40448099403281e30ec72b8fdb05ee430c74490c4a6172f4c5659152a20f39f451a9218a567386c80190289fef50249be92c0a3a32e140c68863257a39f46b287712431323e3cd84852022404c35b93e31e8e304c7a0940320c2503c61d8fdb0a52218c81b8c8f281e1e6c242901120261adc9f18f4718263d0462f940320c247447ed4c8fa01a0b5c3129225191e447c66c8e4f1a3e386c83c90012051474660986b71e8e34ac0d18eff19ba336c87f8c3b170a218c3cd84851dde3a2c83d815305a24744374917d1f221ee441d84151ece3fdc8a68d691ada43647828f54a3a33bbca0186b718760634431879b090a40448e88eef28061adc0c688631a3e1e2c66c90c318a641e480e92b32579474670b8cd91ace35ac7148ff520f2407480b92651aca3f048e888af257a430a7fbceef28061adc68f878b19b2430c62993cb282b3f047fa4c5fa7c6317c6658cd8a63332c498c4c5f8f36121480890131fb6503c61d93e32806395c62f879b1fb6503c61d84852022404c35b93e3280641846098f471a56359c6b58e291fea347c83c9001251a4cbc80694150d8240dc49c8ff7203a1ba47778ec7269e105441d8f51220d317e8618e892189493e7a886e912721b048c593bb22a63b940138b0323fe401c6a8892b1fbd441e8c490a11c960a54242911f25323bec80391071e1a1b4c3478e791bea3f047e18eeb2776493a7fbc9390d82392c0c68295090a3a0c9c4911f25323bc477d8eef220f43247c58f131dd63c348f69007129e3d448835415a806418487f879b090a404480986b71e8e304c4318f41282a3fdc68f8ccb19b13fde70d907920024a34a069028a7c73cf487f8c1f20c23c1c3cd84852022404c35b90fd21662f8c9f1925f06fa3cf487f879b090a404480986b721fa42cc5f193e324be40b46098f411fee3cf487f8c1f205a304c7a090610f36121480890130d6e43f48598be327c6497c62f8ce719d64ebc713940f1fb64c2c7f18c3b10c63bbc86e886318763bbc7458c21170a4f2c7f0927f2786073c3dc917ca1bb484c9654ff79eb2307c8308f071a1a3a7c7698ce719d640b49d78e271fee503c61d8e571fb62e144318eef0f163f8c744927f27863a9c76686e927ba437463e913b06764f62909c2d71ea94f665c288631aca447c9ec8e63243145f60d192a7082a4f72745c1411d1549fe73e8d6527b248629f1cf3d21fe307c8308c5f205a3c1ca078c3b18263f6c975932f25964f8c7a0927f01be3cf487f8fe31cfe3d642d78c1f205a41846738ceb275e389c3608f071a1224e47ef800f206a3e046038f51105e461c8be8fff1c963b4c62f9087052a3bbc69c8d350a0e35dc9e186e92106440c7e492130cae077c0138b1d1c6e454c7f692a71dd63da4786812920ba31c26bbce7f1c960a549568f0d278949fe79e90ff205a503c7ed8c1327c63d0460f927ea7c73cf487f8e4b1876447c83088631dde4f8c7ac8bfd1ea94f8e4319409214e3dcc7fa4fdb9fb632549f14fdb9b82496479e90ff19ce33ac8b28d2e9b8334b469491b11b8243b2697d3af21d9370679e93af21fe4bfa95cce7d24454f8e9f18c4b210e4ae46e08cd8a5734f8c62590871e7a43fc95c8c1e9bbf436c8eb91d518223a0c6ef53e399964f8c87f8f3d192a414c6e08cd89a571e6c24290112386385c66c8d2b1a5e45a69d78e26a0b34164a03541b9fbe3d760078f5d1f023f240ef941a99eb392c61d8cf4a7c74f8c7ed91689e3736946d08098a0d736946d084c09fb7418462f908706fa4ae47835169a0c2317c8b492b9210d45a63cd84852022404c35b90fd21662f8c8b4925ea20324e47ac8d0b1d4e0abc37482bd0ba23ffc8a7882f1536) (ReplayFast.packedGroup 6 0x4eb47278c8928063cf4a078c3b1cae40cc95e8fdb1a4a40b48308d411eb2342c9d68f731fea47dc6918d21275e389c2b093a92806503c97586c10b5e3f7c0078f8102da3f8c9de85610d823d6468585af1fbe003c81a8c071ea220bc62d82752306393c8438c3b22ae4b4c9d592ab28024afc8ed8c7111aa44c29decf330dd23f240ef80271e6940ce825862520654e3e843938f26fe164c9de53ab9cfa393c61d8c1116ce4eac9b891d523ae436c8648f1320922c3c6205371a6e248629bfcc3b05662d9c9bf52a9a34641226a0d2bd281e3f6c6929061275a3dcc7fa91f725d605b47f18d411cfe469469293a9210e164c9554d4184ea455a8d2ce4f191230ec72b82b316ce44b48d29219029a32948d653ab81222d9c89853ad9fb634948308d17276a3dcc7fa54018c4a002ca0092caa57b3f6c95e93ad2756350495bcf59281e3bbc9be4d419fb634948308d17276a3dcc7fa53599f5a47da829ce4b223d4af68308fdb1a42349469192bd1fb634949d693ab20c2500c9d4940f1876414c9ac8c891c9e3dcc86385bd0d163f8c25b91f12742484c61092cb22d645f479953599fb634948308d17276a3dcc7fa52bd9c4e4ebc79d8fad23ed45f6374917ca2d730ec6b2894b115e395c73e916b2579431e69290611ee63fd48fb8d1725d646c48ab8d2520c23dcca0790c71e664ea472793592596171c37484d3280630ec6918d3b1a8234fc95b8d3b1a4a4ea43748e4f09a6421ca018c3b12ce4aa49d08bbb1fd245845b3842127794ade7f191f127423d5461092b71e0a46748e7881f0392482486c535998764d628b2ca652555414e81b940ea36347dc9da874522ad4f8e68b937d276a4e9c7fa4fdb9b823f6c975940f0f36121480893e31a3a46c470b8f3d210e43fc8298f5922ca30c48d88f3d21fe34b469492ff275e389c3cd84852022347470b92951b9e35646aa8dd31ab6355c6098f411eb23cf487f906121f63fd4a078c3b170a06344318eef1d16308488092132596474476482d11eb2418487d8ff502a64fcc8fa9017203a4a949e48ea70dd245f430d883b0bfa454c72291511b16453a8e8cfe323a24f2c80e8e4323e945969f191b11e7a43fca078fdb1876395c8b28eef20a64f8c6968d2923623cf487f92ff275e389c609940f1fb6418487d90011eb21e6c242901120261adc87e90b317c6497c7a38f4112724a5468e8e1727e24074374932f2596171c6e78dc31ab235546e98d5b1aae07cc9a78ec7107610547ea8f81229245ec7ff90a12312003c6008f010d9e4854867923925864f8c8d88f3d21fe1e6c242901120261adc87e90b317c6497c94a8ff520c234b469492ff275e389c68e8e17281e3f6c99792cb21f6414c7ac93f1203a171c6ab8d591b9e4d3c7ea8ec7082a42848c48dd30dd2356c60990011e8e3d0449c8fff0d9e3e0460092151aaa370c867923923ea39e40078f67107645140f98e4b210e34c4975913925554b0e961934318e2493c8c5906f0da642d28b2cfe31d1243126e0cdc124b23cf487f8ce719d643b48b293ae986334b469492ff275e389c83090fb252a3fd45c28c3125da4b1480e4e438dd21ee48be52139876484a880c1a31eaa0b5c825524fa28e33f44a78ffd249d3fde659913aa7e3503c99792cb1c9646c479e90ff20c243ec8008d2d1a524bfc9d78e27252a3fd46ac8d571a62304c0c68e83202e4e248fa8ef1017e3d1c7a086c112723bbc5c2829524324fc475f8fe29e8f218c9aa8f46a0a74f8c8d88f3d21fe418487d90011a5a34a497f93af1c4e1e6c24290111a3a385c84392951fea35546ad8d5718263f6c975940f20a63fdc88093e32362503c9758fdb0f3612148088d1d1c2e414c7fb91b11e7a43fc83090fb252a34b469492ff275e389c6ad8d57281e30ec4318eef1c8640743748f99082a3ffc15e8ee705a230840a08feea2033d0488091c905ee40748fa8fe31cee2e1477787072432092c62f4e43a3623cf487f8d2d1a524bfc9d78e271ab6355ca078c3b031a218c9328f551aca31c478282d702822ff477392cb1c864adc88f81a3064a3d247318513243a464c77882bc9fef34b46948f3d21fe4bfc9d78e2720c243ec84392951fea2e147fb8c31203a4b14976ceef05ee4f2c7f152c59d9a3bb48fa92c5039e0b9c82b90e6a58b47d40e792c49863418487d9001170a3bbc17b87071fc6441c62fd2c31c9e4c1c9554ff79e7a43fc97f8c131e82418487d90011a3a218c7778ff6a0a74f8c6968d2923623cf487f92ff275e389c830879b090a404468e8e17210e356c6ab90130d6e43f48598be3281e30ec6098fdb031a4bac92f8e4b265e4b2c8298f3d21fe4bfc609906121f6400462f8f410b5e34b469493af1c4e1b0472592951fea373c6e18d551ba6356c6ab8b851dde30c480e92ed1dde16bc6968d2925fe4ebc71386c11a1641846e78d591ba6355c5c282951fd63f8c0f98ec7217e0b9c0048383242a4ddc67b8cf9241e33b467d91f51e1a43ba9bbcea70b5e342c6e18d551ab63f7c7c48c0726ee3eba976d2c3260e4d0c638832525da3a9c2d786c11a1607cc763927d217e20ec67d80090706453c34790c124294bb67f193cb23ea3b040e792ed255611ec8275053a0a63ba468586c10b5e24e48bb8fdf105e003c88f8fff206a3bec15e8ef119fe34ac9725053a362)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fa27a4cf491d362d6c8d98f51147a4fa28adc32522b6144c1c591991ef641a28adcf491d362d6c8d98f7b147a41a29f4d3e91f1941a67c6863f20d14ad67e18fc11d7e3d4c741921f1e2a3bbc77f8ef31866502472592b500ba456c8b091d71df6327c7c5922d1e1a04a49e18a79119e4d1c8d990351e4a3a6c81e4e299d063bfc7a98e2d1c5247dc8538f3b188a313c7a093b50c82346c68c91c31a1a2efc61994091c964ad442c805d22b645848d191d71df6487c8648f8b1e263c5464f8eeb1e1a48b47848129278629e4792838b12e645147bd9147204236dc4878a7920d221046d18daf1ac640648f6846919154f8e7168ce719d6307c8308fe31dfe4f8a92fcf531e7a43fc6738ceb24be41847d58eff1e7a43fc60f8ceb19ce38b483093e31fc53eae8258fab218e3dcc7fa4fab9f563dcc7fa4fab9f564f948538f41275e43b461993ff2811431e7d593e5214e19047a053e3a7c63dcc7fa53e39dde3eac7418f5327ca3c1c8538f41275e233c8768c332812392c95a885900ba456c8b091a323ae487c8758e41993e48b409493c3a12a479c609cd6f1bdd4a7e75091509b8330f472792ee9fe344ec12a8ff0a6d319a457c8f1f26d24d2a66cc4d9163e37d461590049a7b16bc6858d3d1fbd372676f925aa6d332d487a93691e514c9e7609326a3df338c8f78f3aa5ab39d496a51efa3de31149da531f9cee4c7a716cd7f1c593f6e3209352a63f273c90e50979876393c25b9096a3bf2e144318e891876477c98f903b8a9240ea84bd097223d419e7669066a4a339d49284e2d9c5a3f6c6e48ccb19b1416682c93dc9c5b3f6c7168f3d21fe339c6758dc118b64a7c7ed8dcb1e7a43fc816906118264f0c7a08dc11c823f6c6e58f3d21fe40b483093e318264f0c7a08f591a16431c7f18dc119ce33ac9d78e2709a64ea4843940f182a316c6e28dc725d633d477693a918b6345c7b98ff5276a4b4c9c793ab25961b042698f591a1616bc7ef882f210e164c69d91e5277647a267ad413055e1ba4a0d904b19ea449c9bf85932555390613a9358a53f43b49d79061177e3eac94f8c471c82437a9e1cf3d21fe431c7f18dc127c63d64a078d1727864ed49d38ff4a18f3cf487f902d1b82304c86393e3256e3cf487f8dc11a2e4ed49d38ff4a18f05b47a053e39e7a43fc8168dc118264f8c7a082751e7a43fc7ed8dcb205a370460993e31e8241849d49087281e345c9759359218e3f8c73f8f731fea4ed48d285932555431e79e90ff205a304c9f18f4102da37029f1cf3d21fe339c6758fdb1b9640b49d78e2720c24ea4a078c3b1b824f8c2de90c71fc63a247d68e4f096e47c4745916b24263084a09917d25953eb679e90ff1b82345c9da93a71fe9431e6e0868b27c74f8c79e90ff19ce33ac81693af1c4e370468b90c7276a4e9c7fa53e39b823cf487f8fdb1b964184a0792eb27c64d646e58f3d21fe41849d490871f5a4df444191649f5b3cf487f8d17276a4e9c7fa53c3896e4df2a09cf731e654d669ac9156a7c73cf487f8d171dda4f8c8d893a71fe9370679e90ff1b8240b460994131e824f0c7ac8dc11fb6372c8308c1f1e0e037c7f18e89281e30ec72b8fa306fa497c7d692af0b553eb68308c1f1e0e037c7f18feb1f5a429a9e1cdc11fb6372c79e90ff183e4184783902d1826504c7a08fa31b8a371c975940f278646a465d53c3a78642b479e8d0921fe339c675902d275e389c8308939055e1ba4a0d904b01be3f8c9d490871c9633d437892aca15b0df492f52ad9dde141c9568b1f255532ee7ed8dcb1e7a43fc6e0902d1826504c7a09061183e3c1c7d18cbb1fb6372c79e90ff1b8240b460994131e82418460f8f07281e30ec72b8e2d1c96037c7f18f731fea429c50b921699770df492f51a9a06e503aa09cfdb281e3cf4a09904b21fe372c6e090612352189461d8e571776458473392aea35348948538f731fe9504e79e90ff19ce33ac7ed8dcb1b8240b49d78e27183e41847838fa31b8a371ca0794131eb246a492f81a3197637047ed8dcb1e7a43fc60f90611e0e3e8ca0991a924be3d64856878b1fc532ee9e18ecd0f1642fc7f189a7197546a67ed8dcb20c246a49e1915d19ce33ac7ed8dcb1b8240b49d78e270b8e1ba47258f59183e418478393a9281e30ec6e492eb0d96190492a940d1fc62eec02e85dd269e3b1c8b091d7107610547ea8f8127ee34d469c88cf228e3d44850851318023f849fe92151bea376c9a8515da14e3dcc7fa51a99b82392c7ac8ce719d63f6c6e5902d275e389c60f90611e0e4ea4a078c3b1b924bac8d48ff5214e190492a923f1fc645747f054139e7a43fc7ed8dcb183e3e8ca09904324bd504e79e90ff1fb6372c83094131ee63fd2a09d0a71b82392c79e90ff19ce33ac7ed8dcb205a4ebc71390612752503c61d90371f764f0ca0986e90c82372c2ee934f1d8e4eb420a8f811dce33dc16890a11802308490a8ddb02823e1c7f78fe100ba475c9fb54139fc63a248ef941323c54eb637485dd269e3b1c20a8f811ffe300458e8ddd24293f6e7ed8d25275a349c87f92591e79349e7ed8d211a464eb487693af1a4a41849f253ad9fb64eb487f8f3d1a4e332c66c51d99d06392c60881a723b23c4c8649219188202fc9548a84a0673b848ff5403930e38ba6efcddf00b94eb67ed8d2520c2) (ReplayFast.packedGroup 6 0x4fdc6fa8e5d25ba1ef47d98e150bf24bea8d9cec71f823f0c16c934723663e049f6522f9c5a20ac70751a79c423d047d590111ea6469c91791a71f5640448538ff520d2404480986b7214e38847a08c331c9638b475e901120261adc85391351cf24fe487f8d0d1c42470c62c8d5d1866392c9438f532252315c83c91d70fba40749d18ea71d8e4d3c41d8fd520ae3df42898ea71c42470c9438eef1a6a3e2c7cd8f0d21494fe67fa90611ee544d671091c3214e3fd47259287226a43fc6868c591a36357480890130d6e3fd46198f532252315c83c8fc123b61f7480e8ebf05b23bec9d18ea7269e4cc441d90571a6a34e48a28f7b1efa3e6c98493f8a26b41847b94ebd9d7a39e489a8c1f0e8a41e487f901d225a3b1c7a98513206a3f546fe512da25a1d146448e791866392c72b8eff1ea644f44318295225635947aa8f8b01a2252c4f9913b19a6328c916513d8e8a322473c8c331c96395c7a99091276644f46448e57255e2eea89ed3a31aca25644a5907b1c1e3bec65191e9227a077c52591d71ef23c347c5512da2c2391c5dd88b1225e3d547c580d10e8a30e472b8e49191232946558cc1255e46b4458822b225a472c8915135a0261adc70d902920f24002917cbbf250a470c85390131fea1adc8f08ebd20d1478680986b70cee478470d87451c923e749b091d700b947868149079200148b6915922d23c210aa6fed3470872413275ed0a71fea41e475e901ca2df47fc31551a79dfe3d4c7108f411f564044622864102ba469c7108f411c5a3d4ca0688632766324470751a7977e4a148e181ff1e0e4ed480990c31fea1adc83c901d1d7a39e449b8be5234e1394378916722de45e470c8fb31bfa2e1c97d8687245d469e6fa93f71cba449c3de91a7226a221409551359f66385402191351fb64bec24b8c7f0d0e160c11d8cd719193af67e08fc305b23af2810d1d301d94cc61b385c7209a077c9984faba0223eac8088e2d204240448ad926f22b640447d1925f1c523fd47a4915b20223e8c92f93e321fe404c933901120261adc79d8e291fea38b46cd818d23464ecc95a8e831dde392c5638f8b1e1a43247758f130d96216480890130d6e30547a98e2d21223114a06923f20f23f0c7e09031200243948fc929d23da319468d8d191a6a34e44678df323ce389c7d283d1129e3fe41928fcb23d14ad681490792001366e79d8d9b1ea63a0c90e88af202e3bbc95a8dde9b37366c63d8e831c963d4c80b921f249a30547778c4520f23f0c7e0900123f24a746328d1b1a3234d469c88cf1be6389c75f8f531d06487416f88af1de2487c78a90171c9643247c58f131dd631cc7868e41190632048118e4b182a30447418eff18f63c148b891dd1f4a026c7e88c93193a45049258b4f101e48a27e8c7490ff63afc7e88caf20ea481478f9141242a396c8715023a0463fe409491dc9c833c3478a8c111dfe39048b890231ff204a464893c29c83392c3998e412241366e81490792001499e86193e49e933d2479d901124ce404c35b8d9b031a4ecc3658eef1dfe3d4c7168c4520f2400494e8d1b1a32233c87691e7189a468c563885914ee45bc5df8c1d23f20dcc0f681ff18ca37d48928de9179648bc59d8e96a4cf40449338f531bee409c6268f209e93404c7a45021a0261adc97b91591dde455c7108f41250e40846cd4fab9f5640448b68f3b27c2404479d8f091e764044716902d2026403435b92f71916366a784d26727ca31149378f531e1229dc0c491a310b22b1c80986b720f2400494e8d1b1a3243b4830900d189a458c97b837303da07fc8bc8c651be6190497d85f926553c266268f531bee409c79053e1a0d23fd48fb4faba2ae404c35b92f722b238847a08fab22b238849438e2d188a495c7a993e110c63bbca0453e1a76632447074faba05241e48004c8b9c963a0c6228f83191606348d193b3158e1b2c8758b1f119e479a645ce4b1d063d4c63d921f202e49343bc90eb163e233c9e1516d9c423d04943916d19163eac7418f531c5a392c61993e1214e4e2490f8ff5115e3c2485e91291ee6476c830823f20193eae5df91c31c36404c35b8d9a991738848b68f531c5a322c784940c991705743208e21177e4a148e18df703da07fc7838a77234641848bc8859158e403497d85f91be936de7548daf239940867a98c4502ba41e480091f924ae30cc6b28f0990c64ecc6488e0ea4df3124627926f24b941a67b9901321853a6e67e93e998da2a1c63c4f49a1863dca6cdd02920f24002933d0292002404c9334e6f949637ba7e5cebf1af2136c7e584f31f0d493660a829509ca1bc445893b31c1e324c64e8c9f249a391c6408e6ea767366c9d951dd99224f0a811c3251e4a144c1c591951ea233b47578f92a2e33bfc8b79171245348a478285e3204641ea8adce2127c63e8c92f8e291fea40447a0916d22b6404471691dd1e92404c35b4f499e824a1c7778e831ea637dc80b921d115e4a146198d650fba4ad462b515ba026430c7b95127926e43329f0ca7723462164a068c569bbf392c6198ddf1ac945b67a9916d27c24a128eed287234647748938ac710b23d0477790ff1d063bfc7a98ef302ba502497d8bbf250a3c148e181ff03da43246fa91251c9a3c3477e8ff9064a456c6838e27275e34547a490ff1ff2144c1c591991ea2)) (q (ReplayFast.packedGroup 6 0x4b5e6d481b31c5d409e8a28f7b1ac62582634ca47064231a2728c8d51ca242126bdcd791af614548aa8da9036643e2a08d0171f81306654a8c19282137ee6198dfaa66326cc9984e3f9dda38fa7d2ceed1c9a3e927d0cee91e323e829a2c3cb26894f3e61993cea7373a3c102939aa30330d48c053939d9a4e4a9ead02727a9315662a8ce325ad35666ac8e5b247935266ac8d48a48f344c6ac92469b47368c68392089ac7368c6838d62a7a32c7c6fa4d619d8a3582852cc192149413e779904e9c63223471851678bf6459a94fcea9253d41fe76e907ea3bf477c7a94db39b664f447034eb5986e3ad2979c0cd25e54ca63209328a30339448c04cd18d8a33429cbce51272d3eee7dd8f52a74330dc9d04e8b986e3a2a989c4b726254a3e9479358a0a730cc8295367911a4d9a92bd1f324ad4a0e94193e4a3df47bc94851f3a3e630628d7d1af1c29470e71091c2a52735f43c889231b8a371c9498da7060a435c3448a6322a642bc6f152939afa3b443c889231b8a371c9498e6b22ce42da6f1c66b1ed939ae4918273041639ac6f18f6ca527248c5b9866b1cd63f3e7e78f6ca4f3220c8955395a72a3dda988d3111e75304e6888d1319d940668728c1320314bd67168d711af24bd29d9ce2d0bd64ecc79486cb20c635cc7f950fba1f649e480e8ce32526504a8f0d1e1276a41e480e51e1988a41e480e90a6a0cf3c648334e2d9afa38b2756c6572509388e60090af21d13c8e74081d71e4547ce8ac8c47189a47cc68b8e22a5d33b049744dcb9d02486a942cb9725093fde72c8ff6a05f072c84653b983164ee28edccb323b538c676d8da924b53e9e9e88fa6a1674f447d35045a7a2411282ad0b320a94ede71893b6a0374f44665901aa0334f4480c4e0fa05e383a699d3d11a65442e9e8910aa31b4f448c64e23a166388a886d3d1221937569e88dd4a2334f4488c511da7a2447288dd3d1223546469e89190a2ab4f448aa510fa7a2443a8a6d3d1229943969e890e4a3e738c48f95063a0c6383a977cc3b25dd333673e921ea61b383c831934b205e4c346f653879d0a4e1a6e1cdc3199a41e46e5930e9b8741dc6e19078a7a335f49e8539198064e42668cc3310c6414c73f8f5517fa3342678c73123fd4b9e77292e6a0b7415c82d4db99d9e3b746dc51b398660f347aa54039b56500a9c1ce8715324e0a9a3c2cb2429476e747836908423daa894cc9f0842328c72f516fa2de43a28b3cedd1b4e496a943c93f0dea3db2876cde921d946064419396a53f3b9494f4c239c96447a72fcf531cae063490f92331cca397c12a8f6b184644ea749ce93195a27bc0aa8f6a98f31b0449c8c791e8a3f7a942cecd24194cfe729800b267d357e997900ca67f3a44511933e9b271efc9064d4b9a961b3a6a3cd471b2643a260dc82b031a1de490f8e651cc63dac641911e9f6308149cc501fa42a10e4905507f8bf63b4487451e9834e4d22848c2af0dd23f229e8d3d11c5a42448f493d11c5a1b2c6b78c911fe549ee6568e8f24f54c6651d9318a0cb3b7442492e720b720e487451b5a36a416c7fecffd200d3d067108f409faf3cec8348ff523ed3e9e7d390e4a1fb479c6bd8dee9a63342c68491eb1e0f307c8308f069c1f11d47074e3197c642ce6bf90b31c6234c4242901121fa3f5c718906520fd3f5e718901f1fad43f67d890fc9a634194365901f1a624392832cdcb20c9306660c8c15177e306c6af508b9c2a3304663908a9c2b32547088e0f20c611d2707cc911afa383c7164fbf9b5e35c46868d1b228a3dec420826f0e2a358a6f2cde51f7d469e7d590111ea638847a091a71c2a4a1470a91a71f5640448538ff520d240447108f412302388494390a71fea31648b390111866392c8948f7323b6418480693471dde3d4c6198e4b1aca37ec4a58ca526e94d1e4158e2d2766383a8c0d1812022404c35b90a71fea30cc7258e2d21223dcc83c8fc11f864184800901d1d7e0b649a390ff201a40a48d98f81212646d482d8e1b24c24ba46788ced1f0e3abc7568d9323c21d148518c331822424477d882b081e3fe48eb93ef1eaa21ac4d784491bea31048f493c31e164ecc99293d2a3c3447c9d991e8a50b2efc94291c323c2429c8098ff50d6e41a48538ff520f246cc80e516199ce33ac69751819cf2404c35b90a71fea30cc7258e571ea63dcc83c9061200240348148e1b19121d148518f8b163e24848c091612246391c5dd842b225e3594915894b19a646b28c0ce790e8a428c6448c332302305c5dd51d790c64ecc70751819866392c8c0516798ae1f7270ad1a71ea638847a08fab20223114320815d1c2a469c7108f411f5640447a98e2d1c9630cca06886317764ecc8b091671c423d0472586411ea6503402e91d718662eec8b0901110c64ecc6228e2d22ea392c9fb91610d9638848088e2d1a3e470c87291791c32395c72f92ae9c33386416586e91a3e3bec7258e2d212243248758f131dd63c34917904b1e7a47b4707822123d23fe42738ea316223f2a70ccfe120c240344158e0ea2f3392c8b090111c5a504c830900d1056383a8bacf0720c240344158e0ea2cf3f8c806882b1c1d38565df9285238607fc78393b52026430c8308ff50d6e403483c901d236624dc5f28e1509ca1bc48b3917522f238647d98a890b7233549ed8c8c9c2b) (q (ReplayFast.packedGroup 6 0x35e48aa5217a0363812608ce4b1cae3044a038a171ea630ec90b5169986e2ae47aa4ceb9a0a340c15e4ce799ce33ac816916898cf319c6378d649bcf2ae474b50399faa144c81e4f9b80f647fa95dd3df06fa415c89a4c6b98d6488a9eeced102ea43a2635cc6b2435420e6f98e26a0c734fc90a4f93a81a3d027a6d0e91e9a3e4a891d1f71e76470c891533585964cd275ed20d0f7e3e326b9cd8527a5323661b82d72195506661b89152831501e9d98b851fd543866d7882f180e089480590e123222a947014f91a766063490e53639fea4ecc0c69362a04b404c8fb86b71fea4d8e83c9362a7db4ecc0c68e8524394c0e04e81b32605416672580e5012230e48954ed99d8a050c700507fa0fe1e440ba8ed89c573414680914e9f2b3b1c8268439242944d666d8cdd221545467518ea11c3d380e7708543249143b65df8d231a4243b27decdad04b649148fd85431f7941b68fb8ce920d9395683c93b3031a3fd480e8e3b1f814f2e9d98b85279532fe73a824b197d3b9e66f8bbf1a2e429c61988631dce3bbc9a94ee79dce479c62990e5090a404466f8d17177e429c8fb8c331a3a0a544318f531eb2477c72a890f16c6455c72590530c824cbc9fb84211c062ff474b900d1fe64ca46378fe320c23c3486494131fc239c416591509dcf314c872848519be2efc8fb8d17214e30cc4318f2f1ea63d648ef92651caa3b9c5888e031ff2414c87f913522ad3b9e66f8d17177e429c48a886318663cbc7a98ab91d2e31dc8ef8c5321ca47dc68e8af91dce3c7c7ca90f520a6455c71584852022404c82c4ee7977e30cc62990e519be345c853891510c63cbc8ef8f5315723a5c63b8ee7177e3d4c9328f59090a2be46d884b127da447c77d8f951c06246478f8ee31d463ea48128f0d1f213b9e2bf8c6f1dce3d642429011202647dc68e8af9280e32345df8c5321ca1214808901319be47dc68e8f0d134635cc7258ebc9ae740445df911f265a3bec2108e03201a3fcc7f190611ae636bc772941320c63e4c7638db90ae64c3c84092da991b3e548298ebca80f3d646868bbf1ea64994808901319be47dc68e8ed315f2040c14a8fa91bea24648ab9407191a3f8c86190ff201a504c7fc907b20be3f7475386e921063b3454a8efd1e2a4f7495d883b082a415c7ea9045228e3ffc4d38f9b13ca00a481c8b1d22a6379c88b51358f163f8a72ace551d46380c88f4ebda2ae323482ccfe3218643fc80694130dd23b3454a9058991b345c715540799be47dc8ab8d171a3a291c82b8e2b21864f7ca094f91829e3e4a9f6c4852022337c5df91f71a3a392c8ab93ed0962121480886e91d9a2a543c58f911fc620ec82b90ff201a269c7fc94071dc6323487a53ed9e661e2c8344c8d9e3e45e29edd05700124852785c07b1e15335656e8e989e7f3b1c96d8f3f25b13ef65088ed8a5af3b8c6d4818b0e7e4b5c7e69242a40348045314c7986ce31e28a8cee51d5235748588009104e415c7a891511f26344c6c48d8d1f723ef27b8d0e91bb63dc27d9c30521ad4c9e38b93269f972e042e38f9f1c5d47b658192029e7b1c1c5b19310a097415c917cecf25b13c4e76592daa55f0f847174e1985c6145487c50fd9a7e3a7c7834d7d9dda1a2c7154d319afa34c2716d0fd1c593d766be8f5ca83735f4a0d51a79afa469a937cd7d24dd3c1e6be8f06a7874f0c7164fd79afa3f5a834cd7d20d13eae6be8faaa61735f4985502d9afa40b285fcd7d217d41be6be906e983f35f460f53a79afa4e9a971cd7d25c53a566be8e94a12b4254716519b9afa466a8ddcd7d2375479e8f38e2ca02735f480951159afa445285bcd7d216d454e6be91529b0735f46c151059afa44127f9cff31c59452e6be914aa0c335f48304fe39afa3f8a8bccdb12491347e7b98ff51fb145d69239150982f3c345e58f7106b63812712ca231c4946b679d915706fa3d0295dca9525753d0e15782e31e963d0c848522b8b8e3f2269ec6c11a7944be58191fea06736c439890329c8f062c6d583051c19341e6838e7d243d448e6c091eea7a73aa49e954059ea6247c21c940521f133c66d78edd19e142a618292db215243e29e9c8271f7a4c966878d1322a135360c58d4c9e1736bc77291fa9cd735f47354c41896e381a9f7cd072541475e6918de91c4d428e19c93049cd7346c68c919a999b341c6664de3977e3d647a98863258e414a948c94b194a44ea940ce4f05664c1a80ccccb203149ce64a8cc7198249ca697d0c5276544267ac8f5323ee3f6479d915722123d0292bd1f922b2455c92b8d2f25014f9670f9159238547ce6238c4d1c0d418e64a90629e6335f48344ce98b26141c8f75275a4ea38b282acd7d20254c467a0931120aa337c6748de91e6134a66908d191a52400e80193109e07207c0e48da31e053f9e6538fe727654d666be883b082a453c8508d051826452a703d25d2386386c8148d819a4634848b44f959eb23d4c48c8bfd1f2933166628cbd1b7e360479652c1977e497469791c32581482683c837b0d123f546708ff5203a4ba47e04d07831a4eca836cf3b1e813de68ac8f40a36b40d48da85791ef14ece64a8c911982331c83693b29a5f348c6908d2ea0db36ec6de906d20c548f6742809b21d53e7e7cf8fc89f4f3e9c671ccc319924c0a8e0c515178e47028b9c6c122e5) (ReplayFast.packedGroup 6 0x45047b14f559bbe3d52628d1dd09753d6e8b88f5aa057492c8154e13a496384a7a7cddf1e9d3a5e6ef8e96a17b377c85e4e339fa238ca79bcfd11e6d3e168ee8f849f6f377c7db51e9a0463f8c8f44c5598a2315282dcacb245e3b3c424905aa4e738449398e0e9a3f4ecc62d8d17177e068c88f8e4b1c9e4eda8b0cd7f1c22367c6d39152a737422c7088da1060a4472964d3b318de406c9e19125090a4e6c9644ca19c22367c6d48ce49e8724e47a14cada76632b42bd8e5e9cd339947348ca0a51f477461d8c03196616546548886a0c31ffc6784ce7a186504a84bd097276550666ef9418a1ff43fc6374fe39c2249a44938e0ea56b36ac71792b506f531be6378fe32116339c830928f22c14a6e9d98e8925353c1e7608f64a2c34ecc8b08e571fc63c1c845916120c23f8c68f8ff09e0f3d4c61d93029fe3408c7f18eef243132869d98c73194232747f84d1f983a347a947cd7f1cfe39f4947941304ea4aea7f1d08b1e0e3f8a8c3d18727764a9c7f64f21967a35ea783cc6f02da35fc63780df1e0d4c5670893b31e3e383c64a93151e5931be6378d7f1dde422c8308ce71e4240b4a098ecd27be1ba454a93e1082a415c85089a7272a35fc8458f210d161e2c78353959fc64f2c7f087b9272a43f47bb502d9afe377c63993b31c22422c8b0902d1e823bbc6198ce71e423d546b28f05115e252c90e93ed24664a8c9ba8f151fc6321c5fd8c95256a0dec7179120a7c335fc6ef93b3211645848168f411dde30cc6738e571e424f8436b8f20a7c34f846448c1f1c9e3f6c948868b1aca447c84a8fe31586252c77d916d2276321c6dc53e19afe377c8459161205a3d047778c3320c23dcc7fa93531fb1347e6bf8a351a3d45b681192191d024492637cd7f2116458481690611ee63fd46bf8f411866395c6318fd9191234ba7edcddf276630cc72b8c891c9e447c6b28ca3129644ea790d08b1e4148fe3a292829e4335fc6ef924d27664584673902d1e4241847a09413251e48147258f731fea3e8c91f8d7f276645848308f731fea345c62d9109194a3f6a91fd0a71e0e337c7a98f5923be2ff47f18e97247e31bc8648e8722494a0e9d98c331cae497a8b0d28322c13c86639924d1bbe35fc9d9902d20c23d049478c331d06392c9c48f731fea3e8c8648d6518ce22bc88452839afe418494152919bbe4ecc61c8e57191249e44418f5325223592892ccc1198e49aa628cd7f1896314492e5383a49a392c9c15279a76630cc5b38e4f24f1318e6ef93b31ea630ec72b8f591e824b1c88f8e6721893ef66ef81cb1f6936266bf93b323ee3cec7ec93b501be378c7a04d5fa766357c8f54f939b563e4a6c7cdc12765405676e87ff202936366c68d8f1b124d947de807718c537166e28f2a983b4ecc72b8c8918724312890ce1124e6383a748ce110012468c0e28e9122314f9e64493e6a00735fc80150fb9afe346c68c914a9c6b24fc71a5413a826349487d4ea59afe343c7528d1b2295438e76d8e00a40b35fc9d99283251e414c7a04caf9a1624e41cc8fdea453105c9d9524b93f24eca8a0caf92765324e18c93b29fa323dc9d951dd8a524eca8b8c1032765408e5c293b29c831eb49d94c73831a4eca926c2952765377e43193b2a063343c6888f76a39b037c91f4e3f8b5e33ba7d3cd3f242935260fd8bc716394ad666e8cdb0f161a2c6994cef9a1645ca68ec4d3038a2c72915c6e92455448e6bf9122a47f48fc7088d7f0dd22efc60a8ec71a2e316468c8d1d1d4e3ffc6778e111d8e34747698ea71076415c00491a3256a455469b8f7c99df4f7c9309297237a33bc9d98bd3159642dc6d28d9f1b7e371c844906b0596337c6a48ff51ee6418487f8fa7090a4044809900d0d6e4bdc7e19079200238fc7698edf1d46444c69b91cc9c7f3fe49df8f41259a497473c8e3ea47f105494b8bd315963cd295aced31a6a366a8d1c75325b5366e82b800910763b6c74882cb22e9499e743809b023e3da2810cd7f1d9e28b47c4920d1a06452c41d503da04240f29f1ceb124193d26725811f27ed38a682b904ca4bf32244318d651296329489d4fa39afe19043a28fd8a77f394c61993bea05f32c48174e259cf62324712539d93f2218c1e6939c99cf35fc6734c419afe499496053f99afe3a049fc8c6b18813cf65328f3ca2b71c5c7814cd79f8241a425b93ca98ff349468b93631fb735fc72b93b310c64ed48fb8c8918723cec7a091b12276252c6b24dbd9afe367c6de8dad1b05472e87c8e0ea45b404c35b9362a17f35fc66e8cdb1d8e42fc984c96726113ca66df8dc71e563ca289ecca51fcd37f680986b69b8b36ec6e28f2ca5fb4ecc4fc92fca61b36ac3d48e2ea6073a248624e15a6063852671cce31c293e9e7d38e14992b32549864dc39b8638529b4ce15013a06cc9b45269992a49a2987d30f1c294c6e98d8e14a6bb32549ae534ba6963852796cc951e5941de83b8e149e533ca470a509f992a427a935d26b1c2937b664a8deca4db49b470a533b81224cea896cedb1b62150c9215309919e442a748c6d124294d1e75f93469c4b3a4471253f99d02488a746c70b262b3a3498a4f939a1a453a7b8cf131d9630048578f7099bf4ecc4318bbf19be47dc8538f3b1f26455a888cea72221445e9d98c3b184649948948ff920321212716ce2d24ea)))) (q (q (ReplayFast.packedGroup 6 0x3a5c61b86771ea5503e9858c5c9a8f3b7c4248d46a10f179c98d908ca753337466d8ec702da037c7b2903f221d338e3a986d119c54ffe76e93d2a18f392c74384c321d53dae6418f6aa2c71adc645d39520014fbe73e93ee9e134f2c7f2507f800a096c76e85fb1b4e41fc8fd4f718ea63dc27edcc3315323d52807c7f51c194b460a992d1201e38f2897cee5225d46c62109398a50706cc04e9154983f245460f501b98b231148088bbf20d23fd4853901b23624a0a80dc4d3177e4f7c2de8415252248d4532927499472efc6198c891cae35944a5913b194640627c7cf531cae41a425b925ea42f3d04a03925ca1ff3b547538ecf1db645d29f3ce892186422c9f352358b8e4eea837d10b1a3a452a82dcedf20b5353645c8d4ca5e3495c9888c3703963ef47aa87452581482e171920aa577324480c4c6f86d23a148b852b5a1164ad2790d08b1e413f868458fe09abf357c6374e11a116377c7088d7f0b8e3b4c62d8bbf20ae269c7ea883b1d4e3b3495d8e9f1e823ddc7778d37186633f47be92f11e0a41ba748d08b1d21400e8459002985b31cc6169234a4cf49349334f49a49a3d2292fd25f276532fe8118cbea4974efc9d9502fa49640ba9c3cc73270d4e769ce93b2988331049d953f9a0464fe266bd08b19ad48b6845922ca17f422c70890bea613422c9845117a22e43fa82cd05927654c0e98193b298d7408c63552a198e64a829facddf27e941b66bf906c9b97408c6e54ff9a1fe3fe409489b7242d3fe67fc84851f1e2f2c80d50e19c22422c8704e2da11638b289ad08b226932366ef8c8ca43f31cc90f4e8d9d1a4eca99dd33b27654d066ef93409cab422c72a517198e6487a6f3cddf1bcd45a66ef9168a6c7422c9b14e51a1164aea6bdd08b1af547868458d7f23c14b5681192d49a5335fc6945109a76635fc884541198e6422ca0853599afe4d6260bcc1721fd381670290fe9927324c7284e6b9afe39aa904cd7f211648228f9cd7f23e548f6926923c9c0f35fc7034fd99afe3f62960cd7f25813c8e8118f229e63422c79850a3a046428a940d2812765378e6f193b29fef3fdc9d952939afe4a4a92bcd7f24ad308e61193b2a67f324c99f4c1b98364eca9ccd3992765476e8ed93b2a7234e449d9527ba4f64eca908d24b24213a4e74993b29c8331cc9c34d319afe422c6984dc19b824eca8c0d18127653d767088d7f1eb9506e6bf8e112835469e8458d7f234d449e7209126a25344a49d953f7a766188473c82950f5a4fdc72e9126992b384464a531f98e64c7a97bd08b1afe4bda7d8cfb1276540ee8118ddf20753366926917119b146ce6ef91b2a0d3422c8344cd199a24eca8efd1df276538ee6398e3aa573408c95c530b9c2235fc9855319a4964c62928d02324a146e66bf91b8a18b43149d95397a72e4eca60cce11183141266399048a71331cc9c4538598e64e128afd24d22bd36ce8458db2a36335fc8d84f5fa1163d7a9e0d3c118dd4bbe97793b2a6c349349b05045a11641129c0cd7f270132e68118cb89d6b377c75a540b9bbe502aa06cddf281948966ef9224a74b377c9d253a19bbe4e829d1d0ff1bbe4e8a852ce1121494a366bf928c9fa735fc7e993b2a0a7414c9d95355a6aa4eca92ecd7f24b950266ef94089d17377c7454dfb9bf64eca883d023220d4d6e9ad93b2a427377c9094df798e637da80bcc73202d4dbe811936ea5bb390496e50cb9bbe432a9e2d3c527654bce92693f6a4d33844934538d98e64e329bad37527654cb699693b2a7174e2c9d95357a6ae4eca997d32f27654b1e6ef92c6a5c34934970535d9c224d72971cd7f25c53f467e892f2a6bf4d7c9d953539bbe4d4a97dcddf25f54c168119304983f377c9784cb5996a4eca983d30727654c4e98993b2a6874d0c9d94ce59c22339299ed33d18dd3a566bf8e94a5cb31cc972532ba49a4caa994d32927654be697c93b2a693408c9a45317a62e4eca951cc7325453cb67088f2c9c1731cc80b519b9afe466a8ddcd7f2375447e88f93b2a4cb49949d95277a4ee4eca7b5cf6b276545068a08e0aa25744ac9d95047a08e43fa87ecff921fd47ae8f58c6ea72b422c83c4d33a11634ca885d08b22154636845918ca14f35fc853510da11644326eace112116375288cd08b1c22446288ece112116447288dd08b1c22446a8c8ce11211646428aace112116455288ace111afe445285bcd7f1c2242da8a9ce111afe454a6c1ce111afe360a887d08b221d44166bf9104a26744cc9d9507ba0f643fa9f0d00d18dd4536845914ca29735fc8a550299afe40a28fbcd7f23ed47e66bf91f8a05b35fc94e52639afe498a7e0d08b1f813f968458fe4a13f384484f50eba49a43aa89fd13f276544ee89d93b29f4b49347d24ded9c2237b294ccc6f25324eca7b9d08b1ee542e692690b89e5f377c7974fb59bbe3ed27bacfd11ee943c663990f0a1e7408c87950c9a49a43227f6cc73246948ce6399232a46331cc9184c2fa04630ba911d0232445488681192209acb377c6b24ff198e6487a90ecc73243938e69268e38a1a348a4868521ba046486a90cd0232431433672090cca10b324c84250f5a28243d26fad24d1be93e2e9268f8a9ed349347b44fa9a2823ea2802d171200937ae8b88dea9fbb45c47ee505fa2e2417a83ad24b20e94236925908c9ec7) (ReplayFast.packedGroup 6 0x3ea2987cee5160631a27aec5c70dd22efc0078f5d1f0235c46df8dc721224a247f98f15261e3a3c8d850a79eb247dc79d90a723ce4f047a0837d1f0a4ed2797cef323ee3cec8918bbf265e455c7978eff06fa3d02797d123177e363c9da52059f76314c80c90e5090a448c5df91f7240a479c79791571c9631e48fb8fbb2032481479791571e76448c81a901b1e82316468b8fd919be378a63cd3e1163e31e41579059224624e468582af177e4cbc58f8e4b0dd212147538ed318b23f6408f90eb1bea39c477589eb190a381441d84151a723df48c58efd1696139c99e915320be3bec7df5059a76a30e40489059223e44ac9cb8f8b1df620ac78790fd1ce23a1c7f98ee5190a36bc7b7883b20ae36e41c1909b22f241da797d1e718a643942428ef323ee3cec8918bbf28263d0494893b51dfe4f848918bbf23ee3ceca098f4125224ed46868ea727be20ec7698f7d1fb224546198f2f1ea6379c60c857f20f53bfe8918eff1dce4eca902d1f7240a4f848ee91ef1c2248149f091dd23de164c63c4e1194ca455a8eed123177e47dc68b8b6322ae4cbc7a9850719bd48167dd912323ee3cec81a8f41240a316468b8b631fb2337c6f19156a40b47dc8f7901b14ca455a80dd1ef18b64ed48fb8f3b22463eec81a8f4118a640648728485177e3bb4668901b221140668fb9019240a40648ee8eed1c223eec8fb8f3b22462efc6778fbb2246171c80c8e1114f22efc7258eed202647dc79d8c3b1fa633a480c4fd39e823f4c6688fa320a644248618efb17fa3ef499492f322423c347f086e90cae3b048274cef9ea640d46778cdf1e82345c7d19053276a328c242901aa3bb4f846748c78a40b455c5b18a6523dd31e68918bbf265e3d4c72b91f71e763d04619940d1f46497c7ec5035927240d2708d0191f7641b48f58f5922462efc8fb935522ae429c9f08d8f244a3f62853c96d14ca448c9ef8f5923ee3cec8538e1123dd4d568918bbf281a4d547ec50199f7647dc79d9123203231e47ac91eb0dd248142e393c11e823e149da91dd1da634247828dbb22e5477663c912323ee3cec80c8f5923d64f047a089391f7648142e38bbf18761ba48098fd9276a3b4c1be8d0922ae33bc6dd9173023e430c24985231a72448465891dd1df6002c7a48fe11fce3c1c78a883b082a3f548a38f5118da3c34495918b1dd637d2636c51318da3bf44a78fd11ff93e168fb8c452676429c13a9156a3bb32c465491dd0d914f068918bbf187649e455c93c0a40b448c5df91eb18763d648fb8f3b27c2357c26c9157240a448c5df8c3b06fa4ed45b38f84a40b3d0494893c1983e3f62792d39b21f131e680c8fbb22462efc8fb8c791e4a47bc9e0837d127240d48ab932f27c14f067dd91230dd23c948538bbf1876404c72b91f71e763d0455c93c12186481479290a7122a47bc8918bbf1d9a2a5474f93df20ae3f544d385131d6a3c7c74d837b1b5638646f74e9ba24246cc98d93e10f2228b474d8f769d6b448c9ef8fd50a26415c4d38ea71e4a47bc7698d0d10763df47a891471d3e2a547668ab9214e24548fb8f3b244a3ad4a0c93e118ee43d48a08f0d1e1e041c7bb90a518322e3c25c8ffca40b455c902932f27064ca477d93e1224a3ef478685c71d9e28b4890818b209d31e680c91f71e76448c5df8f5318f2345c9da8f6504ea4a447a04f659a2e4ed489184d31f76404c8fb8f3b177e455c67790c31eca40d49488f409ecb345c9da809122462efc72784d30dd247dc79d93e1163e4a447c58df51e8239c473c8e871dd60abc6858f651fc2449420a8f811a7e003c6b087e91fbd31e67dd91230dd23d4c80c9013177e47dc85391ef1da6343463c90a723ee3cec8918e511e8224549f54c79a2ae33bc66f811f21860abc49c8c7927c22c7c7a48df51fc23bac78384151f02462c0078efd1e963f7c95d91210fd212147e8907a9ffb3ff482353c19d124312792d123177e47dc79d8d17276a49e499d8f4104ea455a81ac6e91a164db47588c79855e1ba46dd8e3ea7d7448c7a98bbf18664d4a80ccc91278536ee7538c071efa3d72677d1f722ae33bca0390a6a82709d472850178dca4c6c658908c99df448c5df8d17183a4ed27ddcfbb22462efc68b8c1d27693eee8fb8f3b1f763d048918bbf214e33bc777940899df47dc79d8fbb22462efc63190a69e671ee43c88f769f7747bc1be8fba9aa73aa46d78d52a5fb28ec97e931907ba44927ddcfbb23ee455c8538f3320d2501c8918bbf1ea6395c61d93029f7747bc8098fbb1a12448c5df91f722ae392c8538e8321d630448618cef202e3f84a098f151b76448c5df8e831f223bc472590eb1e1a22bc80c912312723bfc7868c530b5e38fc9f58c79180e003c6f7903521ca3c949e083251ff140668f58c3b1846108480c84851e8a3c1424980fd20f63dd49e14f458d822efc8b98f45278936ee7749123177e4f8460d8b1f20da4f0aa09d407218636eca094cefa2462efc7a9932f27c2448c3608f590b5e2efc7a98c3b1e1a3a0c7258cef001e40d49e24fbba3ee455c8538f3b22462efc7a08cdf1f76477c6734dbb9d0645c284dd09b1b763d5a969d22f1e7e20ec841cfd506f635ea690c9b10c5643a4700892520f9348e16587171d6533d667a8d231a42420a7dbcfb71b1e381a67ad3111a36346484152eb9eaa)) (q (ReplayFast.packedGroup 6 0x3c6c60090af0816209c7ac90611b062f1c37a8d491a3a33946cb90e2a6bf4f8465888a326bd39a661d8e571cd246c29b2d01118a6071480986b725ea39541e884611f0e24fc0a18f3519ca1ffc6de9364a48b49149e39354a48b404480986b7248a4e5480052459ea62efc9a593ad262230cc9198eef115e35929e3c7530da246ba9d6cf531de62efc0e293ad2022314c0e291eb1ea63bcc5df90130d6e32b472a83d1268e3afc23088271802420484993c71f0e3abc9aa92bb2022497c97a893f02860d6c79a911b1c0a36bc83092451c064f8439f93c307ae43f42f3840f1fb94eb690a8f2f275a320c72f93b2a69739c48b84f2fa022314c0e28ef3177e404c35b92150012102c9d68c97183644a49f08d1f1caa4eee8e384d307a2118484493bb1b054eb68088c531802424c0e290130d6e39541e884611f0e4d54650d2f52102102c004893f02863cd4939911b194217ec9b2528fa022314c80986b7251e314c80890130d6e4eb49d4939520394eb66299011177e337466d90130d6e4eb481b934b1e5d4eb69d68f5d26a94eb68088ef920261adc9d690a71d8e071490a8fa326a9429e89a905727be3f649ca9000a51f4a3c9d4939520394a3e80891eb251e429c7ae9354a1cb367c6c15091801244d47d3cec71f4d4a3e8088c5320261adc9ca901ca14f40443748ec7177e404c35b90a7226a400c82b8f41237a4f8477792129e5f40445df90130d6e3cbc8088c5320261adc9ca901c9ebb1d4c36891aea6ab3304663926aa75b404462990130d6e4e5480e534b9e3e4d2c64a902f1e82400c2699395200240748fc8ec70dd21a2c8ac932f27c246f49d685c71076105482b8fff20de34ec8c34f2f9d8e1ba4853913525ee415c9ef91bd1e5e4f82853d0110dd23b1c5df90130d6e0714345921500123e8c82b8dc3237a40049f091f91e5f4cbc6e08e1e9b1344d46c491e0989f1ffc6274d89a0ae4f7a7ecd01124be404c35b9003234e4a327d1c6e919ba336c004882720ae471c8a6940f09a607148444c15a0223052710ce212023404492fd2bb0909361676e8d21904e3b2c9a38f131a414de66d5898726f1466e8c991951d8a1fc46098df92335363605f8f52a693501c92b9348a36f1524901c4b71c0d3c963208e069b4f29e423d863f23694fde9a08be527ee381a628ca990fda314497593d49fb73c7c9bd8fe2989b47e46328c4d19ea311461b8ab9183e3f6c6245063a5c6209c8314f0f989a47e46328f0e9e0739748665325a1f638ac992914c9cdf186c525918e9e1f33d40e58c371eaa3ed47874f179e2e39bc7814f95a1023f547ca8f58a4574a149158c44a4af2c5c7034f4f8cee3d3a80cd149203131266249256a60f4cec9839256a4873b84921539fa73e3b3c76e8da725d2483499c81b923fd4e7e7678edd1b4e43a48b7916710721b549cf4c4f9dba36bc398859922dd311e49392109e1f1d1470351fb9b4e0f8482b8fd51f020dec87c92af27363b8492191fb1df63c3a7b9cf731af9305660a90130d6d30566269395200131366268c15188e4b02937d26f257612148089012a4df1adc9ca4e219c4235fc845926ea7af3b0401382d927ae46f2995c883122a381a624d33b25813e6e7728f9a99ab3b1c0f98c5d19aa4832900cda71dca01ec9009402a6731a2499c8d20a3e747e46328bbf23e631249ea933b2582047c9954c45a3f24f948ac9157188a36048144c499892313c9604deba00a14d46f54e358fe23b6476287df1d5e38d29b3c83b1faa3e049b3837b1e494d963688ecb038a485460090af104e4d948a48d171db643a47009203124a01dc8db859920663f1a8dbc6d11d96071490a8c01236e4204413868b1b1936569068d95241d443e66d910e9d533aa47b088271b0a361c715910f99ba443a6b9c5dd1d7e44226c3cd871ae5442660090930012471c7b081fb0fe237e4609910ea3df37f48fc50b3a0261adc9ca900123f13cee6328f3b272a1adc80990112576121279dd00123f147de7638abb237937f66fe9000a247400c7a0534d9a0634049a64cfda06244148878cfd1d3e3dda820cb97250a41049f45039a07248326cdcf7d1b0541166ae8d9b208935f67fa8c529bfb37f49ca4c5398a635f48918bbf1cae47dc79d9157216647bc9da8c5b1872442485991ef02da314a884cf4122123e8c92f50b3a16647dc8ab9123177e31647ec940d18a6448c62c8d88a16747dc79d8f4101be314a9aecba726ba383a93dd09524f644927ddc5d3098a45527b1c6e51ec531463f68fda9e1f3c1478786c718a1314e6298fbb202242cc24252059c9e447a80ccfc726cd4c1e72793069f7747dc79d91231f7640649028f5923d63cbc9f085c7214e455c9aa8f4112723d7494780272122415c8fb8f3b1e82314c87284851dde41b48f3933b1fb24ed46848d391a6a3f7c782849320f60ccc98790fd02523ea2947d1231f76406490291eb1e5e4f848fb8f3b1eb2429c8ab93551e823d7449c8bbf1c96171c61d8c5321ca121475390131fe610846598eef20da479c99d928f1fb24ed487e94071da6342469c8d3521863f7c782849318a241ec3c78333019a3bac78a8a2d0586077c9cc8e731d1e31a483b8dbf1b053bae848883b082a415c7be8839216e4eec775926722662cd449b814d24d63f849ba8ecf1dbe305c7b44fa98b2a) (q (ReplayFast.packedGroup 6 0x404c35b90031e823be48878add24ea26bc6ce92eb27a936766198f54a38b497c64b8009104e366c6c18d51198a4c947078edf1d2643f2872cea7001243944134cd9a6c23f0a615cf5b18563bbc86450059d4e3b7c34790e9107218ac872d057264a48bc8725045a08a3cec8028cd915962f4c6f78ff299b3404460a8e211a163a9c76590631aba423c789921505ee07cc777911d1ea6343c9f08c5d265e4f5466c90951ade3b746d793251a4140168028acb17a637bc7f95005a0223054710925f20824f8479d90130d6e3b2c83190031e823a9c97b8d5d266a3d8416b934d27aa4014808925f27c20b5c61b8ea720ae47149068e9919fa43f45778f5b184e42f2802c8391dde3a5c61390051eb63c345778d9ca08b41145658bd31ed141168088c151c4247ac7ac8ea71e763b2c8318d5d188a39e49f090452022305471093e123d600244138c0120ae42bc917939318ba357c9ea92dd257635c476e8f6d1c023c344928deb0b72381296ecdef1fe54116789921505ee07cc777843918ba4b7c6af883b1faa4f548228cd921293da66f78ff29cf340446be8c151c423114765933523d63d647538f3b20261adc8318d5d0f7e3e5490680051076415c0048f13242a0bdc0f98eef1dee3174822909526764e547e08e1b200239e4814862122ea3da472e8e4b25ba4f528bad25f1e1a04a46ce50459ae23b7488d8dad264931168088c151c423b2c99a91eb1eb23a9c79d90130d6e418c97b90031aba3d046228ecb266a3d6475390631aba3e5400290451d4e002441390571d3a3df491792851b063db476e868f1d4a45d2822cf13242a10e48de883b20ae39140a290451d7643a43c885991f1931169f0934d191a4f526cdc0091b36209a62ed01120261adc62e8c449a1f342c7538ecb0f7e48348108d0f2089447675384390bde447496f508f9d4e002441393ff20ae3df49178d829b3b43a476f90fca69b497c925932f1b1e43f467e8e1e9ec3404492f8c151c423b2c99a904127c23cec80986b720c6400c7a08ea71df235747a9910f19fa43f492593d50cee3d847538ecb1aba415c96f922f0872485441393ff1f72360c1e68f7d187e42f27b0c0091e26485477784390bde359496f8c3f223b20ec7c08f7d229e36c488e53ff9b5e4ffa67ecedf1d424f748ba862aa0833b2c8318ef9207e443c820901120261adc8018f41186e28b482b922f1dde36147dc81cb1ea941060a280091e263e3489692f5223136168308d84a07f28b47538ecb1aba4a143c88b971076415c81f9041134e33f456e8e2b1b5e3d846d88daf1b3e2e5c112934d1a3615ac8a9915503be36646ce9285082a3ffc6fc85dd211d3d8641d928503be3cd2887d01120261adc7ec8c5da72a4002947d28f26963172662d09f1b8e33147954c93a4be3c343c8868f1926387a93cce1f22b249e47a0534b9f0e4d2c887816d2695443e9aa9011221e3d849a382f7226a387478a8bbf20261adc7658f131dde474c60d912927c238fc8f58c3b18464e54800928ca3a740446be91d320261adc97a93951f8237548008e771db64a348748e4b1e1a3e2a9a5d01124be2efc66e8cdb20261adc9a58d1f1f0e32849a58f1b26a9347e8879003229a474c7a0926521fa347c78f8c951962072c6e04d1f9e2a4d543368ecb1dbe34849ee8d471f19370665390749e37404492f81c51e2a2efc7658f1b242a4f84600932f215e49946e091ef21fa387c659cedf27b932869a58f8726aa404480986b7177e30ec9ca9001038a3bcc76592150012102c6508c97183644a465993e11a3e4eec3458c7e9943404462981c51d96485460090af2126209c0048bbf206e3bcc78a92f51eda4e349f0922d09d232827b6d0e91eda3b6c76e91550cd6360a9c6d25f0d1e4a629a5d0111afa404c35b8f531f0e4d2c9c68ecb26a94e368088c53038a3d4c77990130d6e485400488271802424c9c690111e4e471c7e691eb1e2a2efc7098c97195a326c9dc901109a647ac7a98ef3177e33fc6298f531de62f1c7484cffa2a6422467f83d119e631fc3c893e8a77337b49dc8e0e9c27404462991eb1ea63bcc97a935520c2360c5e38e90a71b4f84274877926aa32849b1534ba21e3d849a394109f0f4d543a986d1235d32861e8846119423e1a748d36308c224fc7c34fb99f9a360c6d08d9f21f2448262ed28f1e2a31746299011251e3c5480986b709a607149ca901d1d8e1ba47dc841520ae3ffc8448e9126a9317680890130d6e44d48f0905718b9491649f806d1f0d324e64990fca51f4a3c9228e3b192a4d2c80890130d6e38ec9ca9001192a47ac0b691351c3a38fc9f0938d05ee4a32922d28f248a339478f8c951962329c709534b9e3e32c46538e129c77404480986b71c764e548004e3ba02238ec5df934b18a6404477990130d6e05b48878f61268e39529a5cf5902da44d470e8e3f05ee4f84997928c9c77337466d8f531c764d2c8008fe5268e209c0b6914ca6974d2c90f8e7127594d2e17b928d1d06487a672d01120261adc6729395200133968088d7d248a2efc80986b719ca314c8088bbf248a30ec7798cdd19b6404c35b934b1cd239549aa93470012209c600840b229a424c797936526bd339668e93e119ca4d547658f1a99cb443c7b093471fe239dc7e04d1da5de398c90f4f1b89a6071490a8009238e) (ReplayFast.packedGroup 6 0x4f54612932d1bbe3e72996cf251ac93aa662286b71c16398c2bd8c971e2a504484993470fe228840048fcd1b06472e6cf8cc5239531467058f911de2424a633cc3718f6311435b8e83272a40048628e671912381c32090c91bbe319a9d2d0930fe237ba919c4211845398e73192329b0b35bc6c24e639cca0bdc62e4e659d0645c2919cf3b188a1adc765906320063d049198ff11cca398c9d28c5127aa07b46128f531eb230dc9cc8bfd21794e9679d8c450d6e3b2c83190031e823fc47319233274a311435b8ecb20c63fc47418c5d1cee48cc7788d5d0f223f0c84992151d521bd46f78ff2a74b4f849d28c37265a0b5c71053a59fe239dc9198ecb188a1adc7a981ed04aa22bc9ea8fc3186648549d29375217a002483d8c871e0a0f347e692cf224131466199129223d38869ea8c252179424e7658fc31f82485400488271802471c84990af18263db48a58d03211147ce9978b1f23e5305660a8e2118a1404680891eea16740448594dfda02237f48164cf5982a33d27c7d0111f1e35f266bcd7d2022335a629cc53202248b2809d0111afe4ecc80986b71a4a41e48008d17276a4a747fa8f41274e4efc8064d5fa022357a9b1d36318a531ce808908b18e635fc8125055a0224152a08d4111af9381695d8e049e6335f48088f30a4bf497c8d34fd7a02235fc8458fd6a0d340448348d7c9f57497c6bf908b1f553d7e7af8d7ca747497c9d152cd982a4b3287ed25f21f947ae80891ea9be730546f94c45a022404a62bce21182a315a80ed01d18a5385e8088e16a0f7497c83d53e1a0224f829eace21182a4f527e0cfc11af94a6692f92989f873f0c6be50419b1e489470351e1a022314c80986b7272a4072822d355208a4a3c8f087530da246ba8f0d0111d963c546ae8f3b20261adc83191e11d4e410464b8c9d193e311473c9011182a38847658d5d1a163b6c8478def1e26485417b81f31dde343c7b4911d18ba479c9f08f53265e4b7273cce792022497c8f58ecb266a418c6ae87bf200a3e5490690fd000a20ec82b80091e260bdc0f98c5d1d4a393487f8e2d0b2a45d48424e79a7c2055473c8cd50012412c8e24e799cf24b4c8904c45a022410464f8c971e2a3b2c99a8f3b20261adc83190031e82311497891972022497c60a8e211d964cd480986b720c6357481f900518ba43f48298e4d27aa484c9ca9000a32f4f848cb8edb1b3a4e548004d9da0223054710925f1e76404c35b8ecb20c6400c7a089af1d4e4bdc6ae8eef1b3a4d349ea8e97184e099482f8c490c9a33f487e5197a32e4b4c8905197a4ea465c9394cd5a022305471093e1242a0bdc7778f6918ba357c96e4e7983e649d276dcea71d96418c6ae8d79245e3cfc41d91551db636c499251c5992e002441391c51f9a360c8b08da121f1484e8088d7d20261adc7e093610e8a3c92978d01120261adc8018f41193e3be40aa93e1207e31748879053272a40049785041a022404c35b8f152082484c73c93e119aa3dac8088cd520261adc7658d5d1a16423c90a82f7224231749ca8dab280a2c7c997900123e53dae8f5939520020bdc62e8b1f1ed5484e8208f15188a3d847f9912125a637ba66accd51d963a9c8318d5d1ade3b74909932522c2448266ac1f32129465ea01837b1faa465c66a4f619d4e3b2c8318d5d1dba36bc9929212a083404478a90130d6e41047b08e791916404497a93e121ca46bc8088ea71d96418c6ae8edb24264c946d68db122a647ac91782f720ae317441c91751ed53d868088c151c42497c8208f151d964cd47538f3b20261adc83190031aba3d046228f61186e314462e8cfd21fa4e548c090011f7a31027b5cd5f23e5484e41d922f1a4143968088ecb1aba3c4c79f8009104e30046c19057215e4ffc9c98f6d23d63174786932f23e539e67658d5d1cf2343c685908f1e25410682081f3278541068088f151d964cd475390130d6e418c97b90031aba3d046228f6120824f849a693c3272a400456e92f0a08b41149aa87530da246ba822d28f26aa404460a8e211aba3cec80986b71d96418c8f08ea7208a43945168acb04824f848e292151dde3da490982f703e6317493a8b1f25ba392c4158f8b223e39947b55213a02230547108f3b20261adc8018f412426404460a8e211e76404c35b90031e8236747d88205186e0b5c736911f27aa3a5c6138f5aa4273d648f58c8d24264f52872d25f202230547108d7d208a325c7538f3b20261adc76590631aba4cd48729011182a38846be8ecb266a411479d90130d6e357493b925f208a325c76590631df2357481f900521fa4e447a9910f1d963e243df855127b6483293bd3e124ee342c8478f13242a0bdc777911d18ba3d4c9978fb127aa39b466c5277a022497c60a8e211d4e3cec80986b71d96418c97b90031aba3d0493b93911f62081416b934d21fa399473693d519fa30ac62e5277a022497c60a8e211e76404c35b8ecb20c6400c7a08ea71df235747a9910f19fa43f44f7924b24ee4f5464186771dde3592872d1eb272243f476f8cfd200a31749f08d5f1f624f5473690e5242a3bbc66c541ba5c60714a0d88272162479aa0dce21182a47e46c0868b02da45646288cf49a6340443df8f5323d634c42a8941aa5bb4f549e8c409249a4f427b4d0111afa404c35b8fc29b3b404460a8e211e76))))) (q (q (q (ReplayFast.packedGroup 6 0x36bc76e8d6f1d9e33c4627873122de4f5c99c93c323d231728fcd3e123f24f8476e91eb1d9e3cec62286b719c62d6c41d862b241a43a474c8175272a43f4800924b19e947e69ea91f923d636bc76e8ecf188a1adc41d905724da4b8c8ff88391c1e400c77d90e91c023d047868925079a38142dc905ea3f34ba466b926f200134f69ca90b3200233d466b92e91076415c7ea92e310720dec9c08d3d25d23f541bd90571072311435b9395200247ac9bd8e0f1e6a4a1c34785990f2243f49e191f9124e47a4851915924c646047a04d3da7c234f49ea92eb079a26bc707940321293cb684f8ecf212a44842cc8e311e5a32f479581431f9e3eca876cf3b188a1adc61d8c3721da448a745cf3b188a3dcc861900119ea335c79893e1206e4ba441d8fd525c60dec9c08e8b20f6425c61b8cb103964d5a84bce0f0e2e01ac86b53f5986e4fd47039097096e3d3c9ea4f3199ea0b5c6468c3727ea4f5484b8e06a24b0f3497550e3a3d63b3c75392e91076105482b90a110723b648a9893f1c6a438a76cd2e31dba36bc76c93251daa455269ed3e11a7a332266bcc451ee6430c35b8cf51f82335c65f8e0699c736bc62286b725c63e6c80190fd24963d02809c9b9202534f6659924b21f9438e8719154a5134a247c0800f19b6337441d914d082a0abc3748d3ca4db36bc41d8edd23fe3f541bd92af0e8e4d9a8a8d15124da338c8925151a6aa2efc66e8cdb208a45446488c450d6e3cc46c48c450d6e41c482290370b7a2efc62286b7272a41a4808901d152a4f7c70b9057134e3e3c7a08c1d1bf941c683891ea9e632efc8228c450d6e3cc45df9045198640dc5df8c450d6e4e548349011203a385c9f0911f1e8245646fe915f162e4f2a661ccc323d545467a9915119561ba454a93df1076105482b914d1ffe269c41c84d30b7a41ac98e930b27c232cc87e924b1e824a6c6fe4ce39eb2342c7a9893919ba336c67186e925120abc41d84151faa3e048a68fff001e34ec69f906b1fbe462c58e8a9b097236646dc911499c7311435b9395203949b69aa904524da4a247c0800f082a336c66e883b229a0abc3748bbf1cae31149f38d3d23d630ec8624d3d9272311435b8d3d1a163f7c7778d3b1a7e1fa46b0906927963f02936cc450d6e4e5480e4d8fa65e363c70f529ba7be415c41c8cb321fa3bbc9a14cab988a1adc9ca901ca2a345443748bbf1ea630ec72b9069202232ac9f0932f1c3e456484b8f4099573b3c7ac8f53237a3f541bd937b224232ac94d5151988a1adc9ca901ca02708f479450718b7a3b449ca901d152a4f7c82b89a710724c748388bbf20263bbc9a15071a1fa05d4838531d9da21e44516931ca2df36bc76e8ed10f221ffc8b74f8fa7c23b447768c3324963e3c87e915102ea3dda798d00325ee3cc47a0926d1993447c8f54cc39876395c622904527ce4312936cc3b212e387c73f86c526b5447e6688c331f1e387a729cedd1b5e3c2c8ff90fd1df6404c7298c39223d385e3748ecf145a46f441d8cf11e6a1ba476791bd1faa144c516883b19e210542e384d306ce48d49f484610b323f049289094a08b311435b9045272a385c9368cc319923ca46718c4b1bfa36047d3901d269638ec6724fa7a1223e9c82b940f104d411682293549ae74d1c6b98009104e3f346bd516f8e6245ba822d0450ea61b448d750459d9641149478f3b1cc63c549ff8c53193a327c2bd82f718ba3e447a98f59246600247e6930d224148ce90a8eef1dee48cc9ea8f031ed1314e9ff928f208a398c78a8ef318a64ffc94790451cc63c5479d8c450d6e0bdc62e8e8318ce314478a8c450d6e0bdc62e8c671d0631ec6c2939520024e2477890930d1e166487e909524ca3e946245093a1264c7c9ea8c3b1c9634bc6448e071dde4bca628cf591bee31449ea868f222d314e9f084e918a60bdc62286b7272a40049f08c5d23e607cc9e14c539ea647ac6298c93268d3c0e74189cf26c210247815233987648ca611cf0d0d1e3e2c72690fc9f233cec62286b720c631747418c7b1de6382c6fb8f9127aa3bc47258c23190230e489f8e1b1cb631cc7af840b268d324e0048fcd261a4482633ce83188a1adc7a991eb1bee361462893d51e1a166472593951f1643ac84a90011f73024470353ffa51e41147318c450d6e3b2c83190031e824ffc8228f3b188a1adc9478ecb20c6400c7a08e631e2a4bdc7dc8c97193a327c2bd8c67272a40049968c5d1926472c7548f59186e3b2c6ae8ef5263e4f54932920521fa381c76f8cfd1f2e3ed49ee8f711a9e3c14315915524b63e728e5cecb1f863f0484992150fe200247e68d831b42472a633cecb20c63be47a991eb1f561e447544fb9a08a3cec62286b7251e3b2c83190031e82398c78a8d5d1f72319c62e87912822311435b8f4118ce31743c88f151b0a3fcc74e8e77274a3f0274ecc450d6e4e5480090371e8230dc63d921d1de2424c98f93d518c6381c6448d2ea8233d64a0893470012209c6008e9d215e43a47b68eb91ef93ee68228c450d6e4a3c76590631cc63c5477c8f5323d63eac7058d850f223fcc9d29410a7ff4f8427493ff186e0b5c7778f54a7ff311435b8ecb20c6398c78a8d5d1ea647ac70594111f864d1c004882727fe3f347dc91091af644827ceccc51c1d4cb662286b7186e4e5480093892466) (ReplayFast.packedGroup 6 0x49ac9108c450d6e4e548008bbf1ea6454469e8e7d2092304462b924d20463fac8ec4c579b1a486c90c8b171c3640a462b8cad0b264f0a62bcccb18ae0afc6608cc71e7149ae60e8e1ea5bf47ac66e8cdb1c7e20bc13a918c9d9f3bbc95c5221a2a22efc62286b7272a400482293e725aa40b460e8bbea5ab31ec7a08c33218934f68229068a2a33cec622904527ce454469e91e125aa48849aa8c450d6e4e548008f7321863c7c76792df1e3e49aa96fccd325bd488696a8f3b188a411469e8f73218647848a88f1f27ce475c8768c450d6e4e5480091b71f6a488c91093e11ce239d477b8fc1269246dc9118e6124424c149fa8e072626006c6e1534985b246f441d93490829334e20a8fff214220ec62286b71dde488c9108e751dee3f0416c8cea9ca739fc92b9222a5bf4b7c0538f1f1ca64482935ceef24464c147308e07187a43129a4d0a11ffe33ae6098ceb2295370e0a6913aa5ab31148228d3d1ee6430c8f091511e3e1adc7a992d51b8631147b990c31d9e4d2478f8f53188a1adc9ca9001236e4c149108e07158630d46b25349a692475a6e1cdc320023f04760934923ae46dc98292232442381c0a6813b186a4c4c9358cd326e94d268f58d0b1e3e3d4c96a8ea7188a1adc9ca8fc120020b649a48c5d21ce20ec20a90a11ffe3bbc9108ef71826452c6818df9211237748aa8ed51bb24d6269ecd3d19ba336c8a88f1f208a311435b8f5323d635fc94b82af12724a2483492d51f823c1c41d90571f0245341c1800f0b26426a94bd29726a935fe62286b7272a407269ed045188a4f9c5df8e5718764312729ccb11e2a28b484688a327c149163748bbf27be46f46c793e0a1373d2c84d5297a52e2b2c5e98f34a52f3c7c7a99045188a41a496a91eb19ba336c35b9297107645342699297082a3ffc8508fd510763b3c3748bbf1f820f242309089248a454c8308e52a2a345448f08d3d1afe4d546f8922e9aff37c469e904522a24d546228f73218635fc93790009aff47846bf8acb17a63cd26bfd1eb1ea6478462286b71afe311435b91e119323b3c8f58f531f121efc3258551241a408420a8eef1a22344c85093cb19da3f0264cd3e11ea632649818c5d272620ec82b92e3107246e4659870721fa3a4c9e14c99a3c23d4c62286b727963f0464c90e29aff383c986837b0d123f549c98d7f18ba4c0c9e54d7f9afe422c94b92e9282a33829b0cfc911563e8296fcc450d6e4e548008ecf27264b7c90692e918ba3bc43df8fc11cfe495c9f0932f27aa10249b08e5d1c9240648665257942e495a917d22f15962f4c79a522fa08a48bc8fd9001188a1adc9ca51fb9dd231148228f7321864f9c8fd930318ba4e4c41d92e323721c1c72c51fba3f6311435b93cb1f823c6476782d925d220ec20a905725c620e46178eed280e47a49b78e071dee053461e934324763fdc87e8eaf278621248744c2f98ba32cc87e93431c0e28d4617870719224f0a8fdd1fb1c1d48be917926f200148be7ac922f1faa0dec82d922f20ae20e420a91891ffe20ec9718f591a163b3c7538c451ee6430c78c8c471b4a36846bc8dc720263df475b90e91c02249483e82d911163bdc83f921b237239fc72c838718b9311e9179057107210548508fd510763d646228f732186329c6238e59225a45547778ca7188e396478c8ecf188a1adc83f8d47188a1adc76c8f0b1f8243f412590649a8f3cd46a390fd1c6a4d0c80c8fc0a0b74c3470750198496381a832d3431c0d48be79d8c450d6e3d647678f7321864ba49179393241a3f0462e87bf1cea4f8499791f327aa396420492e121fa419479a507fa4424dbc7f18c5d0e0e39628fdcc450d6e41147b990c327963f049748fd506f647ec6d08d9f21f147ee62286b7208a3dcc86193cb1f824ba481b91fb25d2415c41c841521423f5441d907f1e7a32cc8a990191c6a45528fdcc5d280e381c6528c91187a4d0c99d91fb1e6a4f0c82d90fc9cb332449e15303a80e495a69ed35522a2475c62290451ee6430c8f086b71a7a3d4c8769303272a40047da93e1145a31148a891e1208a3dcc8618e59188a1adc9ca90011eb23d4c9938f0503962ae40a0823320f633c479691211f8236ac8339316a60747849818acb17a63cd2981d1511e76478469e8f5321da31148228f7321861adc9818c450d6e33d49ca900099eb454479d91e11a7a3d4c8768c45208a3dcc8618cf527024c9a981d3e126064e5480053039ea6478462286b719ea0b5c98182d71f6e4f549758fbd24054c0e70793031eb236ac7a98ef525d248249b386c71c5d4c0e7e08cbf2606381a7dac2d71f6a0b5c9814fb59f6a381a76ccecf1d4e4ba441d905710723b62678cd6f19e220ec9cf9120a3af3cec62286b71e82400c69491d6a60712dc7aa4e599cb24c0a9c0cf591ea6478462286b7039605041198e0f20f636ac9bd906724124c5e62e8cbf0d8a4c5c7035327988a1adc99392e910764b8c9c08f54a64f3f0465f8e07096e3d5269ecf3b188a41147b990c30d6e34f49938a2d27c23cc49ca9000a64f3cec6228f7321861adc9ca900119ea335c9fa8f050396050483d932724e534f66488f3b188a411435b8d3d198a4e548008cd721c62b2c5e98f349a7b34f45658bd31e6934f68f58f3b188a41147b990c30d6e34f479d8c45208a3dcc86191f923d6)) (q (ReplayFast.packedGroup 6 0x35747638ea7207a506c6b78deea837506c8879285172e20ec20a90571faa3eec8198e2b264a3e6c85089a723ce446c8a58eaf21fa376c6f08d11206242ec5d58e051f8139b67368eed281a3f6462d93d49cdb009c6b88c450d6e4e54800922b10764a0c939532ba7c24cac78f903d169a4e748eb82f718ba3a1c26190d11cda3bbc85c532b9b664d748f3932b1b664d748f3903d1f7235c48f58d5d1d8e311435b940d18ba1a2c80193af249643f47508ee51d4e344c8d08f0b07c249ca9d7d3af1c4e34146808db71c9e49ca7dcd1d705ee31748638fb9216d4cae9ea932b23ae342c93983e12506393c3d48689201e36da995c9af26564baa9ced39d2079316e62d93411c0d5036a06923f1c0d36ce6b78dee9ef747ac39880271b5e35c476385af1a161efc906883b1ef645247dd90331f36489c4205405988a3dcc861940527c236cc96c91211e7e37bc7f94f3f9d8e0b8c79f93d12106407a9e8cabb24154b669f08db31fe647ac6ae8ec71d4e40f478e8f1925b24f4441d90571faa00240de92db242a35142f78d7922aa36c48a78d0b187e475a9e8cdb3207a2d3479d8c450d6e3b1c831900323d63c749e8903d188a1adc763906320063b8c5a683cd22793b8e7718f40a7a34f5461f8f411a164f446cd8c87210e07cc84a53d1988a1adc9a382f703e63bbc7e08c5d27a242526cdcc450d6e4e548008d5d1d8e3a9c81e88270816366c9928abb1d5e439c7af8c5d1cf62f9426184091c72397472491271c0d30fe5a683cd22793b8e81e82f71dde317485bce4b216d4b66763906323d635747538f3b203e37bc6bc92d91e7e415c8aa80091b62485499285ef1dc6453c87e8c3f1a16475c92583cd21964f526d9d03d188a1adc6c38fc11b6640f473d8d6f1e76311435b8ec720c6400c6f78eef224a3bbc81e91b31e820bdc62e8e4b184544969ea91251e820bdc0f98c5d27a2479a6d9cdb307c249ca6d9d1eb1b5e3b1c8318d5d1d4e3c7480f93251f363b846d990a924e5407e763883b104e407a6c3cd5d1d8e4d1c6c39334a80b31147b990c31d8e418c35b9395200231548f5940523d63b1c0138d311ae247ac41d90571faa40cc00492db223534c690692850f7e3f62a02ce291f8250147f98c451ee6430c763906323d63574753903d1bde35e40ef8abb23ee3cfc41d90571f0245544d380091b62485471593251a62443475d8ee3221e344456e90fd172e3ddc84a8bab144e3812a02d1211b564dec32b837b280a4cda702ce0524523892714d34705b238a400453338e62009c2d787bf26654cfe99f90fca11b32c44518b4d2119393e0d9809d223149167639244a2a341a48a88f1f188a1adc9ca90111dde400480e90912752415c9a793e11c9e3e0c7a08bbf1c364ea481e940920521a2c9db8e871bf545468a88c450d6e4e548349011203a48d49f093a9207a322460e8bbe99133e0c7a0939d224206cc04e91aea73b2d349ce4e4f977e30e47278c891cae40f485b913b27523d04988868b22b142de7438c22a46b1ba476391eb19ba336c2e3934f1076105482b8fd5228a3dec8a4914d1ffe00240e284d32162422469d9235254e42dc6b18daf0e62009c7cd9033244e446c1378ddd1a95454677791509bf740b46fd93b6a2a3311435b939520d24044800901d21224ea4374905724c24d3c9ef93e1177e40f48a88e87259a30cc6b28ca512964dd28a8cbbf207a45445df8e571912393c61c8c2322764b328a8d02d1c3e37ee7a08e4b1bf544ee6b28ca5129644ea611c4c31f1540f662286b7207a308c78f91511cfa4e548008c6b18f641149f3921b2546454463d8c45208a4f9c90d8bbf18764312951ce07187a431290dd03d18463c7c8a88e7d24363634951503da08a41a2611d355184640f47ac8c1b188a41147b990c322a23b149108c290ef24f8477785af0f223c5476892b924d23f8c9498e31235d488679d9221207a306c6118ec51eb231148a890451ee6430c9f391671e2a3cdc77785af075a32cc87e916f0f22311435b9395200239f463d92192686381c8798c7504963f048788c3b218943c69ea90f1194e32a479a8e330fe24a1c49f907b1cde082a79bd3e109d23bbc79b5167988a45448228f73218639f47f852698e0e396279bd2a31da23d6462286b7272a400473e8c7b257248648628ef7187630f43a5861914364f5470390f1263e3094879905f1f823cdc786907b0fd249a4707930d22ce1c5c1bd919b1e6949a6934870727853b166229151208a31ec9f390ed218930a673e923098473cec910903d1836311435b9395200245448228f73218639f49f38c5d24ae486466692a31dee4d5478a8c231de2311435b932f27aa4c7c6148fc125c237d476290fd1e1a43a2611d3e11de23c5462286b718f6308c69e93d5263e30a47e090c91d8a393487e90e99dbe43a441c80050c56471c8ca8ceaa07b3cec6229151208a3dcc861903d183631148a8904518f64f9c61d90c4a07b4fbc9ea4cb38f2232cc192903c9837454462290451ee6430c73e92a31b1a3bbc90c52df98f64312767ce7d2092495c6c69218a4d73d4c73e92a1236e4f3c9ea5221988a454463d904527ce2efc9108c3b218934f661d90c4a443488449c91eb22a234f45df926b10fe3b3c96f93e11836341c13a8f15226a3e8470e8fe3195e4f0a935cbbf2022) (q (ReplayFast.packedGroup 6 0x4e5480050e1a07a3c8c8f586e921c204bc2aa80211b8a383c72c8dab0cae3c7c7e550e1a07a3a047779222a5a34b4460390e1204e4524819912f244d501664894049e7f3cfc707535da6ba39626e2cdc5213d49d693a8f3f22415016a029199280a40bc834909120ae4912817cc450d6e4e5480e5199a3c231147b990c31eb23d4c8cc8f1f205e45fc7638c450d6e4e54800922b1b263fcc3df8ea7271616bc6858f1f1aba40f441d8f811efa003c7dd8fdf212a3bbc17b80b30dca4c1c62e907b1c0e026c19990f4a71747dc6f7517fa24206cc04e91aea05f4f8481791d722fe4e2c17b8c5ca333311435b939520023dcc8618f591ea640f478e919927c24f4417b8c5d23e607cc96453d19ea63d646228f73218646649f0903d23ae4f447a98f59188a3dcc861919927c21adc9ca90011f8e3d4c8eb82d7207a2d3489e4fc79f8e0f849394fc79d4e3b1c7e3920d1b0e35c48eb93e11d8e35747538f3b1c9a4b6c16b903d1e763f3497390fd0aa62bbc925905f27aa49cc5448ccf20f54b6e00492db145e446477091131a263562726cdaf18ba3a647268e7b16b54f467f993d105ae2d3489e53d1a2424f441718deea7a344846d593d110763f541bd8e1921f236848a953d19fe6448476393d11bdd40be78f903d205e45fe89081b3013a46ba81cd273266706cc04e91aea05f2d348174d938f7e16bc6858d6f004e1cc46c99333207210547c089bd22fe003c9909236a457475c91591d71ae2009c6d991d71e3e32c40e58ca720e936ce9ae8db323ce4a1441d9283224148ae91591d71e3e32c40e58ca720e948ae9ae9121212a36ac32b818b03664a147ea8f8106f64e6c7065285957240f4942922b2706026c9948c489f8f35c48318d5d1f8d46667638ea7233216bc3df906f1fe6446c8fb8deea33338a476390631e76311435b93952002357475391d72332475c0e590ed1dde3d528ccd1991c523b1c8318d5d1e7635c46d780270e6241bc5cb8c5d1c9a43f477292e71f364f4c8fe814525b64644921883b0a863af28ccd1211b56195c9bd837b0d123f548cc8f511c5647dc942922b1d7a452c8a98e4d1a2a3df487e846f173611ec803511b9a16357441d90571faa3e047be8009001e485496d8fdf22362afc65b4e4d9c9a4be490993d4a0df3b1c8318d5d1d4e35c4013920d1f8f3f1c41d5091a12244d45df8cdd19b63d4c808924510761054374868b038a134c7ff906f1b1e42246ee93e11a76393c2e39186a48b3d4c8089244a80b3114a02906922a2311435b9395202240747878f1f1d4e35745df8cdd19b640dc9d486e9248a20ec20a8e45229a3df434592831b1e34ec9f085c7254e41ec98c91209e1f40448489057248950167b991e12186501478792111fe641049a08f1f1d8e407c3df93191bde41ec0ef8d950926292c41d8fd52286144c8288e3d206e065476b501fa24206cc04e91aea6834f849a09121036602748d750419e1e475c8209121036602748d75405988a3dcc8619405203e50146228f7321864e749958ff3280a3c7c8f58c451ee6430c6ae8ec71d4e31546858def157647dc9b6883b01660f5422b907b229e42544288c870ece41d262ad32b280a3c7c79d8c450d6e4e548008f73218635747638ea7207a3c748eb8c55188a1adc9ca900118663dec6bc91f710763eec84a87ed2522307c7034c55a7aa31543458b971ef635e48fb883b20ae3f547dd89a7212a1fb46eb8c87194e41d29ced121036602748d7501fa7c2407c78f939d23ae4e2c17b8c5ca03f44840d9809d235d484662286b7272a40047878ec7242220ec80f8ec71e1e484441d8f1f207a423482093e11b26475a80fd35d1b66479c80f8d9327c247cc17b8c5ca03f3cec62286b7272a40048eb901f188a1adc9ca90011e1e43b48eb80271ae235747638ea7189a3bbc9244c4da6ba36cc8f38c4d1572307c34592851c0e20ec5b392831b5a4c5280fcc8d27c1364e0138d92a42335c478f8fbb250644849e18ca7242139ee7cd90fca0833c7c65881cb194e41d2787cf0f27c24d048208f0f27c24d0479d8c450d6e4e5480093e1191a475c6c38fc11cf60f848904e7ba07a39ec6c38d5d1d8e3a9c79d82f7203e3174923932f09864f5420492e11c724dac87e50419fe6448479f8dee991b323482093d4a68340f44518b4d22793c3e7638f0f26821efc89086570a46483482b8fd500120dec90a891f21ad4d0678791d72682009c79d8c450d6e4e5480090371c52407c7e0929f281a4fdc9ea5341a242195c6ae8ea7206e407c79f8e451efa454a9fbd3f726823c92787cc450d6e4e548008f0f1fe632c4763903d1e3a40dc7ca8def23ee415c00492151dde154492481f3212a4bf451386e520f641d42498f16a493475c87681cb1ea93c3e0138d711d8e418c6ae8ea7206e407c94f8f0f0f7e48347e3d05700124b6c8aa8dad9b5a3b84992529f9c52491c8a480271ae235747638c5d24564a7c82b800925b62b748aa8fc71b5a3b849245031a2a6301a9c5d03d1dde4e2a6ebce2b264a452c6eb903114d2490262ad1d718aa47ac62e8c5b1fb13dee6f78ff2a657501479d8c450d6e4e5480091eb1ee6430c6ae8d711b5e4caca028f3b188a1adc9ca900118aa47ac7b990c31ef6475c7368f3b188a3dcc8618f7b23d6009c6d78d711e3e1adc9ca900118aa) (ReplayFast.packedGroup 6 0x475c71f8225201635346f792f525a23fca666d405270a45cc66651d7a80a4e147448c7b1e76311435b91d7177e50149c28e8925be404461c8f8325a9475e8eb9395218a400461b926a9a0f4f8445a8d06a70b40f4a0293851e764cec9ea8ff1226a31147b990c3231a38749c38f1f280a40f435b85231bee3d6468582f718ba4204747836927324e449728efb21fa273c7e150819e76311489a8f7321863fc48c6933b27aa37dc7ac82f718ba420470e5385a70a4f8299dcc450d6e3fc489a8f732186463470e9405207a476c9ca900105ee4cea7e1cdab1f823f0c75f93471a463acc8558827204e368439f9154a31b40f4a028e8522e648c289acff1226a2efc7f89405207a3c748c691db202245cc9398e65202e4f0c3838c1d1c3d3fc68348ff1177e40f4a028d651a3a4e1c6a88d6522b63d646d59405177e40f48ed8cdd19b63c7c742919f031638bc95a901106f633046638d331fda259c16a93c324f23bbc7258f8a9a3b4f8445a8d1c9fe33fc464691729fe3501481e8e851fe135966b28d51a80a40f47209272a70f40f4a028e851e3a3cec62293871aa24e1c89a928c9aa33dcc8618d511c3a48f49ea8c2d05ee3cec6a8923d27aa37dc7ac8e1d18ba36ac2918f3b27aa3c6481e94051d0a311435b9081192e3a3c1b490d125ca026c4e7935d1f823f0c75f93471d6600246d085151b0530b69f088b5185a37ac261875118ba2b7496450819e76311435b939520024f5481e9333233e4c341bd81f321024f0c9a38c4901363f04003811f1be937dea028df705ee317291ecd511c3a501481e91db188a1adc9ca82f720024cee62e81f31c964f0c99d923d1c0d387662286b723d650147a98ef31c3a3c54999930d22e20dea6a8d03d280a3a149189173a80a40f406192729c3b501473282f718b94b463d48dab1a161b0471f89c30e624b4289ad405207a4e149f09069233e4ccc291816d226a38747e691731aa238ba946d405207a4e1c83492730186311435b9405272a4004732816d05ee4a328c6ccdd19b6501481e91eb270a4f8471f882f231a05b48345387988a4e1c9509387280a2efc9bc915b1eb236ac81e8cdd19b641a46608cc71c2a3fb478a88b527c2062c717837b0d1249948c98d3321fa071426992d7225e46bc6a48f34a5433dcc8618c8d991a3d646d58f3b23ae4a848769405207a3a1462286b7263e311435b939520023074703902d18c54c7e9ea9231116a4c7c90e93e11f8230946608cc703163afc85e8e151a46050483d4c8d9e76475c62286b7254250149ca9001191a4f849d0907b00d63bcc9b18ebf233e33046638e15268e348c83188271ae64582950d405207a3a1479d8f532542382c9ea4fed9c2a2efca02903d1eb236ac66e8cdb1d0a34749f0919f031638bc1bd91931a663fb493281c509a63bc487e8b1d25ae0c148d7515ba0d240dc62286b7280a40f49ca9001177e4e149f08ef31982331c60e8e15205a3d049b193a1268e41ec84082d102a601ac8ad519f9172270c79a5379a70e35965df8e0b20d145c6840934726c5382e62286b7280a40f47a99395200247ac7428ef31982331c60e8e15205a3d049f68e0b26c645c461988af1f863afc78a8d65217a4de41e38e58a70f40f4a02938724e538367538da51b4238341bd8fd527c6467a7cfc65715763e7c6a65405a07a5014a0992231ede30d2a09cc450d6e4e5480e4c35986a504c79e8c450d6e4e548008e5319a63b3462e4f3da44630d4a098f3d1ea6311435b9395200240f47408dcb18d6394c7038c5d1d1a439c6e282d90cbe3f02911cc3528263cf47ac903d24463c7c09785550042075c7078e591e524abc974920d27c2311435b93951f824004774903d1e76495c85b84c327aa10246fa5223a07a3a047779222a82730d47ac8f3d188a1adc9ca900128262efc7a9903527c24cbc94690111c3e4a049fc4f6f8042075c6e24f43855e3d0c7b790311e954fe62c98e589e7b30d47ac8f53207a43b479e91d727f23c7c09785550042075c7948dc51c1e396495792e9188a1adc9ca8fc1200232fc70391b71f6a4d0c9f090fd0cae4dec90083250d12298c6d391529e7b2efc72b8c351ea643b474490c49dd33ba462e520187c24802774cee91e7930d661a8ead1dd240f47918e8121c204bc2aa80211b8a383c72c8ea7188a1adc9ca90011e7a317492b921927963bdc7e08ec105b24ba441d84151f024b8c8508fff2476304c7578eab22964c946fc8da927354ba676082d925d2482c1f08f34a41b36ac6858ea70f7e195c9bd920d26c20dec758919ea1c340f47408eef244530d65df8e571d123ab461a8c3b218930d681e8f2323d630d409780211b8a383c7a18f6f1e6930d681e8e811dde488a756d03d1d5a475c7408cb924de400265cccb91c0e46dc61a935a9d5b3a245df8e571d5a43b48624ead977e3ab481e8f2323d6438481e8e81025e3bbc91150e1a1c23c7c2aa80211b8a3ca47078e59255e4f7c80893e11df240f46648f411f06456458b90b6a55f261c6d5883b1faa0dec957940321aa36448a950e1a07a3a0477792229d5b40f47918ef91e76311435b8ead1d122efc72b90e118764312756d1d727f23c7c09780211b8a383c32b8ead272a3a2a756c6571df247ac9bd837b1faa3ab49748c5d19ae1b147849000a7f340f462286b727f2)))) (q (q (ReplayFast.packedGroup 6 0x485c8ac926328163d0290bd06918b2334490b4e899d1241a277ccef920d3341c8348fd70f16341c8348fd701be341c8348fd71dde233c7d590b318c93eae68d8d191f5641a47138d3518ba37a4996916927853eae68390691fae1e2c68390691fae037c68b8d3523d6332c7d55069a0d22efc69a8ec726aa4f849778e67187631ec8624ec79a0e345c69a91eb19963b1a9aad35526662efc6588f5926aa311435b8ef325324d8c9a38009104e30047e69273233e3cd41b38f2123813cd68cf8f3522c23b948f65333a66649ca9aad3551f0e32c47ac8bbf1d961bd46f78f150ffe39a47f94ecb9d963d6462286b71de64e3494c93631dbe388c9a34cb199623a8c6838d1706ce2f1c6868bbf24ca43f4588832524e6467c6d5818b1a9a14543448a6304e6463c81391b51b4e3d9c8c282d120e60d8c6f24ea39d464d5672093549d473e1c6838cb10dea3b2c5df92651d4643f27c3cf1d1f0d3a8e5888ea3064a1a3c76f8f4c99632efc6589273261e341c0c58dab1bde2c4475191db1d960eec225868f1b91476e9aa91db1fe6467c973530fa4ca43f2973d2e7261d32c65df8c3b196241846d791290af642626d7cdef25ea36ba830ce4126a936be7f987311b5e3b2c8308edd0ffe209c69091fd23461b448c84ec781be1e2c7d54d359a6a47847eb8d071d8e43ec41d91d723ee3a646ca51d79a32346c68391d721f620ec74a8009237644147358d531a32346c6838ec721f620ec8dd8e6b1d2a49846ac904d1d32483a6a9cf591aa6369488a91c31b4a44546f78ec7202a46f4013935509c23c2c858921521fa479c7778f1f207216545118f62a3874f848e18d071d8e3a5400491a317a644643688f60a3874d548e190391e3e228c5a68ca72055470e6838ec721f620ec74a8009242a3a64270920e9d33341c87d8b5b01be1e2c74c4fd79a0e3f5c8e151d79a32346c68391eb1ea643ec41d8b5b237644147358ec724c2354c8fb91d71b2934d68348d071a2e2efc62286b71a6a454c62c8d35177e34e481b8d5f188a1adc9ca4d5fa002357c6839037269e20ec8a28da3082a171c5df8c3b0dd2037c8e68c450d6e4bdc79f8d7903be42fc953907b25fa32549d0935d0cd2307c7a092750cd20ccc65a809b023e499c87a8e0f158a371293ac78b22b14d769ae9274a743316492e93a11e813cfe683934f20ae20ec2e38bbf1876037c8e68ec7188a1adc97b8def26aa3cfc82992531a0e47346588dc11a36346482b93089b83479c372931b1b81494e939916124a641ec9c1866924ce307c7bc53839a36346498491e6a0a7341c62c8bbf1bde47349aa8f3f01be49747a0926320a64e0c21091e725ea42fa6afd3e11abe4b34912926319ba4f7a966cd0701be3b1c62286b725ee3d04966915919ba321269ccd071a6a34e49f0878b01be47345df8c450d6e4d5492f8c450d6e4bdc86391591e8230cc7779352a4bf497c9ca9000a2a73d4c7ac878b22a64f8499791571ade341c5df915327c2037c62286b725ee1e2c9979159244a3d026b7d029272a40028a9cd071da61e2c68680df239a3a9c5df8c450d6e171c9a7883b1faa3df4289837b217e454c6b781df06ce35349f48f0d224230549ca9000982b311435b92f7182a4b1c72593551d0e43aa963d1591e82072c963927b2636506448a8c7721e9305662c8c450d6e4bdc632925d24c63d048298c1508424f0a8a9cdef26aa454c8f380271e164cfa66ed05719ba336c345878b22154a9e68b91851ece0b4430d92a71cde35d43fb8de4a4cf311435b8e4b0136047c9338e2926d24eca714c6211c523f0279fc78b1a0d32566f68c951e7d497e62c8d1723d649749318ccb24bd34e668391eb239a311435b8d391df637b49ca8d0720024d3c0ef8eef0b8e0d9c7ea851327d23c343c580df177e311435b92f71f7e31645df93a32812498a7dfcf411f7e45647258e8721d53bee69c91eb188a1adc77d939520013bee6838c591df6341c6bc90bf1cb2171c7cf8e0f03be0d9c9a78fd50a264fa482b83fd082a3d9c3c586e9239a3c143b393309df7171c7cf8e0f239a35e485f8e592636077c1b3934f1faa144c9f48f0d082a3d9c3c580df188a1adc97b8efb1e8249748ac811f21ea3c44199907b0bc60b4430d9072a6634cc483d832505a2186c73792a720e61fdc8694efb98b22efc61993a324c61fb460f53a3977e30cc82993a31df64cc269acc450d6e4e5480e4d599a32341c7698ec71d4e0b646ac8d351a6e444c8888d9f1b164452930cd0721f620ec5ad86ed209a49848ebc0df0f163a626a9cd071da634346a991111b3e44527dfcc591a0e400492e80df1e8134e67698d07269e20ec75391eb1a1a3df48a987311a723efa68bcd171a0d316662c8d069a3334646834ed39da6341a68dcd1b1a0f341c8eb9405270a3a2481e8e8518f63cec62286b71b964f549188369272a40047678f5324de155416a93c3218a1c1c61e8c5d2582495c0ff8df4a4df3b3c7a98c450d6e40f4a0293851d0a4e548008d071d1231ec6358e07187a4312767d405270a3cec6e593ef27a9372ea0293851d1231ec6e58c3b2189372e81e93851a0e475ca028dcb0aaa39643838c5d1d9e49bc8004dcba80a4e1481e8dcb1b1a4fb2683d405270a40f46839385280a2efc6378e8918f630ec8624c6fa80a40f463791eb199a) (ReplayFast.packedGroup 4 0x40ec7a98a1b1eb1346668d8d1918b241a46838c450d6e3b3487d883b1c4e42cc9ca8c65200237a470391b7197e3f0416c91bd27c24bec4d78b631cb1458e62291631c0d415668c90551be61adc97b8c64a817502c5df8e891ea630ec72b90c4a8173a24a058bbf1cae30ec862540b98b247aca058c450d6e4e54800901d24ba341c9ef8fd506f63a9c41d84150dd22d8c54a90a31a0e41a451a93df20ae269c3748b63152a3b3474f8c450d6e34346d58e0ea14737c47698d0720d228d462286b71cb2383c92890a306723e4c7e08f1f22da17bc1ea87b9268a358292ed25d1e823a245df8e57186643126d5cdab1d0239d46f68f331f8136ae8348eef2431383e8348e591c1e249c8514d0d9a0e34346d58f9f0cae062c7e48e0d107610547ea911506f640cc7239190a8173164834940b1eb23d4c5df8c450d6e4bdc9ca9001203a456462c90691df2345c5df8c450d6e4e54800926521fa33449978e4b1e824f8492e85c7142e4bcc7e091031076415c7ea91471ea2051428992bf21ed45668ac926323be3d02a05d06918b22efc62286b725ee502c62c9069177e485c61d8c450d6e501c9ad8f4124ba4e54800540ba2b23d04a059263272a40029add0691cfe1b149ad5217a3d62efc62286b7242e4e54800521798b241a462286b725ee)) (q (ReplayFast.packedGroup 3 0x41a4a0591eb177e311435b9395200240dc77793cf220e486481480bf209246b28f5cbbf23d630ec63d8e89218939f6a058e7d20d131ee63d940ba8164784a058c450d6e4074683837d2815407680e8df11a0e3b4c8348c591cae47ac2838f53188a1adc9ca90011d4e24e46848e5924a23f04783883b1efa3d0c70791e924c540769ca901ca3c34784683906921f6346462e916327ca501c7ac8f530d12311435b9395200239648f993e11fb6394a9f2c5071a0d458e62c91629a330df46834e579d122efc61d8e572189502ea0591e11a3631648348c450d6e346471390b320aa4e549f286c5200239fc7038cb925f6) (q (ReplayFast.packedGroup 2 0x30ee61d8d171dde441a61dcf5318763a2268bcd1722c5415682a8d1aa61b43ec9864c6ba0d239f4635540ba8164fbc8344e899d1231ec8625107a816441c8345231a81639f49184d078a0e341a87dd0fb0d11346e68b8d1b1c4d43ee68b90fb1a0d345e63d8e89177e345c7a98c3b2189345e73e8d171a0e) (ReplayFast.packedGroup 1 0xc3b1ea63d6468b8c6b1e3e48c478a930d1cb23f8c8344e599a0e39627a9cc3b1ea6345c82a8c3720d239f481d4c3b987642cc632940b27a9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x180020000000000000840000000040401000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x180020000000000000840000000040401000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b24 : plus l z d 24 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ _s 23 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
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
    exact eq.mpr (j2.mpr trivial)
  have b88 : plus l z d 88 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 88 = true ↔ _s 23 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  exact peel_all [8,34,48,58,66,102,107,161,175,176] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b24,b29,b33,b51,b53,b80,b87,b88]) rfl
