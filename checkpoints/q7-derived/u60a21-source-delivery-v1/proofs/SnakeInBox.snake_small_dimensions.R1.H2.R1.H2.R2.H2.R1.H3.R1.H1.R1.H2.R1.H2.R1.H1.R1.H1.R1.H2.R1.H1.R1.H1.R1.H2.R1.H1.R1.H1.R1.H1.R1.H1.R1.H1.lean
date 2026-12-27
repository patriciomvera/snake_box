import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 58384687)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 30239724199943)) (leaf 58384727))) (.fork (.fork (.fork (leaf 460020114175) (leaf 461630923525)) (leaf 48933703852103)) (.fork (leaf 58384693) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 35736342749209)) (leaf 56171187)) (.fork (leaf 4530727) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4555261)) (leaf 139104127393965)) (.fork (leaf 138003407855771) (leaf 132506252353681))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 441898509007)) (leaf 1015176725534081272640691126410)) (.fork (leaf 822053845287203943693542834188) (leaf 43432789794823))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 55040553)) (leaf 70926889394241)) (.fork (leaf 70926621089897) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4489713)) (leaf 114912724066449)) (.fork (leaf 56187573) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4506083) (leaf 4358455)) (leaf 5218911)) (.fork (leaf 86322065793051) (leaf 1143923699357457876775989264462))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 140200686117023)) (leaf 645)) (.fork (leaf 123709085573265) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 42817151055) (leaf 649)) (leaf 42336097181701)) (.fork (leaf 123709622509721) (leaf 1178595087880760525202285363292)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 140204444672215)) (leaf 35737953542169)) (.fork (leaf 117111747322053) (leaf 131405532487823))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 4506057)) (leaf 24740957888517)) (.fork (leaf 473846227747) (leaf 130305886871629))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 451026428647)) (leaf 98416693764227)) (.fork (leaf 44535388905489) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4407727) (leaf 141304358904033)) (leaf 455590388467)) (.fork (leaf 4424129) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 43435608825863)) (leaf 141304224555201)) (.fork (leaf 31339638497305) (leaf 4424081))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 1188490447982663666200514658400)) (leaf 440690401997)) (.fork (leaf 55401045) (leaf 1138976170883411369896697168012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 92919001391241)) (leaf 105015105904807)) (.fork (.fork (leaf 16480603444543774819) (leaf 55531042086981)) (leaf 5021748))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 105015105904783)) (leaf 134705544077493)) (.fork (leaf 110511187435657) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 70926621089889)) (leaf 693292364427837485998026178568)) (.fork (leaf 990414902064898750246514917392) (leaf 16512158879041675419))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 53762445)) (leaf 4301323)) (.fork (leaf 85214231748619) (leaf 50467438656))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 51132727140421)) (leaf 58384717)) (.fork (leaf 1010214688548219814063071363096) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4243781)) (leaf 54122937)) (.fork (leaf 53959077) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4538849)) (leaf 866625127531766708720460546126)) (.fork (leaf 58022805) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4407791) (leaf 119311441666201)) (leaf 1124119076506712518494186946630)) (.fork (leaf 114912858284177) (leaf 66527500738633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(monoC true 7 4 (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 70927023743041)) (leaf 57645927)) (.fork (leaf 4473317) (leaf 475322802985))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 34636696870927)) (leaf 4571537)) (.fork (leaf 132505178595533) (leaf 16512123694669062235)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 1084509830141125496230477217846)) (leaf 955748349207967563039883952259)) (.fork (leaf 53008689) (leaf 135804653068439))) (.fork (.fork (.fork (leaf 58384741) (leaf 132506252353737)) (leaf 57269049)) (.fork (leaf 437603017411) (leaf 70926084087873))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 688339999733990172990103502854)) (leaf 4522397)) (.fork (leaf 647) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 56367819) (leaf 46173003905)) (leaf 1138976170883411369896696709196)) (.fork (leaf 4555177) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 141303419347177)) (leaf 931005867666333555936184696888)) (.fork (leaf 120406926319643) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 4587973) (leaf 136904835899561)) (leaf 4489627)) (.fork (leaf 822053845287203943693542785036) (leaf 102814740275227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 100615985504407)) (leaf 4407759)) (.fork (.fork (leaf 123709622493337) (leaf 585)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 53331750395921)) (leaf 653)) (.fork (leaf 52212482138) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 57072417)) (leaf 58006419)) (.fork (leaf 99515801968661) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 43756789853) (leaf 43433863536647)) (leaf 792339655980340863884071403552)) (.fork (leaf 105015105871919) (leaf 226))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 762606125262424593148619816980)) (leaf 54876693)) (.fork (leaf 123709622509781) (leaf 53746059))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 72018481422339)) (leaf 56138415)) (.fork (leaf 458543538941) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 1218209169838954549289179250796)) (leaf 121510330736837)) (.fork (leaf 1143928535577249675705230868558) (leaf 4440565))) (.fork (.fork (.fork (leaf 4342109) (leaf 1228113899115955198962762645616)) (leaf 476799378221)) (.fork (leaf 792339658304644129070137081888) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 53331750363153)) (leaf 29140078370853)) (.fork (leaf 4292909) (leaf 681))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 139104664461493)) (leaf 1049843277800734667185996464168)) (.fork (leaf 53331750035473) (leaf 822053845287203942044074016780)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 69827243663455)) (leaf 1138976170883411369896697167948)) (.fork (leaf 14844279480323) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 29139004465157)) (leaf 35736342700049)) (.fork (leaf 455456154355) (leaf 4342021))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 58384753)) (leaf 139103322218701)) (.fork (leaf 4276505) (leaf 58384695))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 1208304440598833875863278780520)) (leaf 31339772813337)) (.fork (leaf 4497955) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 1178586625400023222798062420060)) (leaf 140200686117039)) (.fork (leaf 53332555767837) (leaf 4456873))) (.fork (.fork (.fork (leaf 4424109) (leaf 7129)) (leaf 99513654550581)) (.fork (leaf 767577834835439090877182820374) (leaf 4407683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 136904298930391)) (leaf 54494462076)) (.fork (.fork (leaf 7194383321030331514884) (leaf 841863304062557166928214392852)) (leaf 121510062301381))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 15971647750865510403)) (leaf 52231030431771)) (.fork (leaf 4407711) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 45099130993)) (leaf 43432789811215)) (.fork (leaf 58384725) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 4571523) (leaf 53332555702301)) (leaf 4268551)) (.fork (leaf 101716973658265) (leaf 4972590))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 881482221023039860632889884708)) (leaf 4440531)) (.fork (leaf 124802288099427) (leaf 4588013))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 121510330736797)) (leaf 4440493)) (.fork (leaf 101716972740661) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 72019286745091)) (leaf 822024830477183337389646970892)) (.fork (leaf 53823291506) (leaf 4456897))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 87421711769627)) (leaf 55827081)) (.fork (leaf 940910596906454227163330347068) (leaf 1084492905179650891422031331382))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 132506789388489)) (leaf 4497955)) (.fork (leaf 623) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 129207850852451) (leaf 1109271653573455062323789299776)) (leaf 18144022437905)) (.fork (leaf 96218744217647) (leaf 124801751228515)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 140202833862863)) (leaf 120407194820635)) (.fork (leaf 131403384741935) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 65427317907527)) (leaf 119311441764553)) (.fork (leaf 80823433846787) (leaf 138001528610971))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 85222151577731)) (leaf 66526426865737)) (.fork (leaf 136905641205941) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4587983) (leaf 4260135)) (leaf 136903762026697)) (.fork (leaf 4473315) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 141304224686305)) (leaf 105015105904687)) (.fork (leaf 129207986053219) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 42682916941) (leaf 657)) (leaf 127008828055651)) (.fork (leaf 141304358772929) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 53, 113, 117] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 1158785629216065251710269030484)) (leaf 5014110)) (.fork (.fork (leaf 57465681) (leaf 103916265447477)) (leaf 140204578398331))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 2163392811492445440261135065858036871672676356)) (leaf 55958169)) (.fork (leaf 4588027) (leaf 734096635537178628)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 112705378295821)) (leaf 443509318355)) (.fork (leaf 140203907735727) (leaf 4555183))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 66528037642313)) (leaf 125909315919971)) (.fork (leaf 1223161534459014884902752075886) (leaf 1247918824308831417896466317432))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1238016210762704572061983604852)) (leaf 46732801122309)) (.fork (leaf 1064685864255900868649226977326) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4489723) (leaf 1049843277800703140339202981928)) (leaf 67627280851043)) (.fork (leaf 132506789388457) (leaf 96218744414351)))) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 107212249784323)) (leaf 4522491)) (.fork (leaf 45636067449) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 55220799) (leaf 437468783299)) (leaf 54335955)) (.fork (leaf 4309265) (leaf 136905775440055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 123709085573325)) (leaf 4505993)) (.fork (leaf 130303739125805) (leaf 15935667331822084195))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 30239724216359)) (leaf 137996964552795)) (.fork (leaf 138004481728715) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4489645)) (leaf 114912455172233)) (.fork (leaf 51132995575877) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 120406926254107)) (leaf 1178595087991454503742496538716)) (.fork (leaf 139105067245805) (leaf 4538781))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4473337)) (leaf 134702322458677)) (.fork (leaf 100617059377319) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 68726792429613)) (leaf 1084509830362490931463398277174)) (.fork (leaf 46734143692805) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 42334217674757)) (leaf 138004616012003)) (.fork (leaf 123709890896077) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 4588021) (leaf 54499815)) (leaf 68725718491165)) (.fork (leaf 4522421) (leaf 99509359501349))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 18, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 1025081454921766890906921844766)) (leaf 4227353)) (.fork (.fork (leaf 120407060602907) (leaf 4456849)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 96211495673871)) (leaf 99513654485013)) (.fork (leaf 68727597867061) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 136904835670185)) (leaf 62129454227497)) (.fork (leaf 1247920940039705221736103870584) (leaf 56498907))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 138005287166179)) (leaf 72018749874179)) (.fork (leaf 48933703852101) (leaf 452637237995))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 466060649233)) (leaf 140204578857083)) (.fork (leaf 673482905652448238364382035976) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4440501)) (leaf 53331750412365)) (.fork (leaf 861672762837928402911926845516) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 123709085556937)) (leaf 4210999)) (.fork (leaf 693292364427837485998026178580) (leaf 466194883345))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 1129071441495734758279226654792)) (leaf 136904835915977)) (.fork (leaf 72019286728707) (leaf 455858856691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 119311441666247)) (leaf 68725718556749)) (.fork (leaf 42334217707533) (leaf 4522493))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 4522395)) (leaf 599)) (.fork (leaf 62127843385361) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 5218508)) (leaf 16480616639220310139)) (.fork (leaf 4571549) (leaf 4407751))) (.fork (.fork (.fork (leaf 4571561) (leaf 58384705)) (leaf 1064700371882249584611865968782)) (.fork (leaf 57449295) (leaf 62129722662957))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 50064736314)) (leaf 4309253)) (.fork (leaf 4587981) (leaf 47834057990151))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 113810124972175)) (leaf 4456945)) (.fork (leaf 4555201) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 469148033815)) (leaf 4407799)) (.fork (leaf 29138736029701) (leaf 89619526868995))) (.fork (.fork (.fork (leaf 55614063) (leaf 106115288703129)) (leaf 57731139264581)) (.fork (leaf 1064700371365736244199323451438) (leaf 29139004497941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 42280214599)) (leaf 99517413531813)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 112705378295877)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 127005338443943)) (leaf 53942691)) (.fork (leaf 95117218521101) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 131403384938543)) (leaf 4440573)) (.fork (leaf 48051224604) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 66524279119897)) (leaf 54680061)) (.fork (leaf 4432411) (leaf 4473299))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 708149458509379421723259224078)) (leaf 137997233119347)) (.fork (leaf 812149115309177476872504115208) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 4588005) (leaf 48934106112023)) (leaf 69823350956087)) (.fork (leaf 655) (leaf 1124119076801887445271303995462)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 14844950634499)) (leaf 47833655336967)) (.fork (leaf 136905775308983) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 141303419248833)) (leaf 141304358985919)) (.fork (leaf 54532587) (leaf 122610110881991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 478275953455)) (leaf 827006209981051255601953816590)) (.fork (leaf 51407077454) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 99509359386645)) (leaf 139105067163771)) (.fork (leaf 1188499817268455153417153937504) (leaf 1064700371882249584611865968686)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 127008828350631)) (leaf 53332555767885)) (.fork (leaf 53332689936415) (leaf 478410187567))) (.fork (.fork (.fork (leaf 450892194535) (leaf 125909316690019)) (leaf 822053845287149898848545570828)) (.fork (leaf 35737953558581) (leaf 48933972287513))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 139105067032699)) (leaf 35736342749201)) (.fork (leaf 132506789404841) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 4588009) (leaf 106115557138605)) (leaf 970605442699177659059233914888)) (.fork (leaf 58384761) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 53328528744465)) (leaf 985462536780692576485103419406)) (.fork (leaf 136904298930329) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 4440533) (leaf 1262776220732490710621275799678)) (leaf 4538755)) (.fork (leaf 434515632827) (leaf 4424137))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 4522393)) (leaf 4407703)) (.fork (leaf 54663675) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4538775)) (leaf 30238650343447)) (.fork (leaf 4506031) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 443375084243)) (leaf 53332690018385)) (.fork (leaf 140204578660475) (leaf 133))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 4465183)) (leaf 4506085)) (.fork (leaf 35738356211759) (leaf 432904823479))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 133605898084451)) (leaf 44535388905541)) (.fork (leaf 444985893593) (leaf 56711925))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 35736342732825)) (leaf 139105067180253)) (.fork (leaf 56908557) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 4358445)) (leaf 469282267927)) (.fork (leaf 25840603750407) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 119307280507017) (leaf 4260113)) (leaf 1183547452611514839356069757022)) (.fork (leaf 1119166712108040132263515553860) (leaf 66524816023605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342111) (leaf 43891023967)) (leaf 4587977)) (.fork (leaf 53205321) (leaf 4211015))) (.fork (.fork (.fork (leaf 54696447) (leaf 133606435217507)) (leaf 4424093)) (.fork (leaf 70927023611969) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 438945358537)) (leaf 4588001)) (.fork (leaf 4407767) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 4571585) (leaf 1158785629363652716749034913876)) (leaf 56351433)) (.fork (leaf 1129071441495703231432567619656) (leaf 34638307647519))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 40266702889)) (leaf 70926620958785)) (.fork (leaf 575) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 476933612333) (leaf 124806046703747)) (leaf 1129071441495734758279361364040)) (.fork (leaf 101716973494325) (leaf 133606166782051)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 16084304263614980227)) (leaf 70927023743073)) (.fork (leaf 4358441) (leaf 139104127590573))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 980510172086854270676569718796)) (leaf 55024167)) (.fork (leaf 16516627844052246619) (leaf 132506252353741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 72019286777859)) (leaf 139100905971885)) (.fork (.fork (leaf 4424177) (leaf 473711993635)) (leaf 172))) (.fork (.fork (.fork (leaf 673) (leaf 673482905652448238364382052364)) (leaf 136905372803301)) (.fork (leaf 130303739076653) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 911196409186092210183895384112)) (leaf 45501833335)) (.fork (leaf 34636696870935) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 693292363247137775041065943048)) (leaf 87421577486363)) (.fork (leaf 4342047) (leaf 137997233119339))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 30239321546759)) (leaf 464718308107)) (.fork (leaf 21441483431939) (leaf 43085619283))) (.fork (.fork (.fork (leaf 58384681) (leaf 1247920940039705221737177874552)) (leaf 85218258313243)) (.fork (leaf 16079734143533146123) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 119311307448473)) (leaf 58384685)) (.fork (leaf 138001260109979) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4538769) (leaf 110512261243017)) (leaf 113811198828687)) (.fork (leaf 56531679) (leaf 62127843434569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16084282273381965851) (leaf 1188499817268455151218130681952)) (leaf 1183547452611514839355532492894)) (.fork (leaf 58384665) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 85221748859011)) (leaf 55056939)) (.fork (leaf 16516663028424859803) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 76424849481731)) (leaf 140202833862815)) (.fork (leaf 50601672770) (leaf 54483429))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 140203907735783)) (leaf 41877512257)) (.fork (leaf 1059748007188411278803332268172) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 51133264076869)) (leaf 55253571)) (.fork (leaf 1242966761957119472988094644342) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 86322064891931)) (leaf 25839664226311)) (.fork (leaf 48856629288) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 454113813233)) (leaf 123709622509769)) (.fork (leaf 128106594902153) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 4407695)) (leaf 136905641074869)) (.fork (leaf 24740152582149) (leaf 4555249))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 53385567)) (leaf 141304358985975)) (.fork (.fork (leaf 130307497500845) (leaf 4407779)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 140204578889967)) (leaf 103915996995637)) (.fork (leaf 437334549187) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 67627415068771)) (leaf 127008023060679)) (.fork (leaf 137997233119323) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 826977195171021643198180671502) (leaf 4440525)) (leaf 58384669)) (.fork (leaf 16079778123998781467) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 140203773255855)) (leaf 98)) (.fork (leaf 461496689413) (leaf 4440451))) (.fork (.fork (.fork (leaf 42145980485) (leaf 117110136348821)) (leaf 727958917284696619459446849542)) (.fork (leaf 99517816021045) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4227369)) (leaf 629)) (.fork (leaf 4489725) (leaf 44535388872717))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 51129505521691)) (leaf 15976151900248694787)) (.fork (leaf 58384647) (leaf 53689057392))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 7] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 85214097530899)) (leaf 4407731)) (.fork (leaf 453979579121) (leaf 4243715))) (.fork (.fork (.fork (leaf 4424173) (leaf 4407755)) (leaf 452368769771)) (.fork (leaf 931005867408065628105368862776) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 70925010329693)) (leaf 4325661)) (.fork (leaf 53330676293663) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 122) (leaf 137997098901595)) (leaf 39033669476355)) (.fork (leaf 1228113899115955198964373258352) (leaf 85218258280459))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 124807791796355)) (leaf 57088803)) (.fork (leaf 55528894341157) (leaf 4440517))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 141302345474265)) (leaf 52232238784583)) (.fork (leaf 140204713140347) (leaf 17044242358287)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 105014032031887)) (leaf 62128917192777)) (.fork (leaf 464449839883) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 53017886822) (leaf 458677773053)) (leaf 1109271653573446052925511303232)) (.fork (leaf 132507192074449) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4211039)) (leaf 53331750395977)) (.fork (.fork (leaf 107211712913411) (leaf 138003542139035)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 1242968575382764907675556167798)) (leaf 111610833232003)) (.fork (leaf 118208171548823) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4243717)) (leaf 4555181)) (.fork (leaf 64328477483107) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 4407775) (leaf 643)) (leaf 4522465)) (.fork (leaf 48934106505241) (leaf 140204578791547))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4473305)) (leaf 132505178546321)) (.fork (leaf 4210971) (leaf 4424141))) (.fork (.fork (.fork (leaf 51809779796) (leaf 138005018534011)) (leaf 136901614280857)) (.fork (leaf 136901614297269) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 87421577420827)) (leaf 51944013910)) (.fork (leaf 44535523123217) (leaf 57826173))) (.fork (.fork (.fork (leaf 40132468775) (leaf 4309255)) (leaf 96218744414255)) (.fork (leaf 4424161) (leaf 96210421899279))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4456951)) (leaf 4506061)) (.fork (leaf 134704738771141) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 4506097) (leaf 577)) (leaf 250)) (.fork (leaf 105015642808479) (leaf 12645390409731)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 127007486189767)) (leaf 4530727)) (.fork (leaf 1079557465668652625655670014100) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 47380054034)) (leaf 121510062301261)) (.fork (leaf 635) (leaf 131404458745903))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 26)) (leaf 52822711)) (.fork (leaf 1124119076801860423673539772486) (leaf 65426781003799))) (.fork (.fork (.fork (leaf 62129454063689) (leaf 1010224360840251973481320742936)) (leaf 123710025162911)) (.fork (leaf 4424105) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 53221707)) (leaf 1188499817268446144018875940960)) (.fork (leaf 99509359501333) (leaf 58384765))) (.fork (.fork (.fork (leaf 96210421899303) (leaf 105015105872015)) (leaf 1168690358751333830316596461656)) (.fork (leaf 139103053652125) (leaf 4342045))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 138004750229731)) (leaf 136905372803303)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4473257)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 455724622579) (leaf 136904835915945)) (leaf 56892171)) (.fork (leaf 4210951) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 35738356146207)) (leaf 1084509830362490931464203714614)) (.fork (leaf 44) (leaf 124802288148579))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 99509896421429)) (leaf 1119161876109595754168954421316)) (.fork (leaf 665) (leaf 123709890863261))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 55531042054213)) (leaf 124808194449539)) (.fork (leaf 42686259806) (leaf 102814740209691))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 53025075)) (leaf 846815668756404478836625424406)) (.fork (leaf 4210975) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 4440571)) (leaf 122608365592731)) (.fork (leaf 1005271995260933923337441165334) (leaf 4243813))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 56515293)) (leaf 43488321625)) (.fork (leaf 4210967) (leaf 42951385169))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 55974555)) (leaf 52229017165851)) (.fork (leaf 1178595087991454503741959667804) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 4563499) (leaf 46734412161093)) (leaf 911196409186092209084383756336)) (.fork (leaf 122609976533143) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 970595771292620742025836265480)) (leaf 46843117578)) (.fork (leaf 141304358969569) (leaf 55990941))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 141304224768237)) (leaf 114912455598217)) (.fork (leaf 51129237069845) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 55237185)) (leaf 4588031)) (.fork (leaf 4473267) (leaf 4325687))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 53331750412305)) (leaf 89620063739907)) (.fork (leaf 4506001) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 4292891)) (leaf 96214716899343)) (.fork (leaf 114908697059465) (leaf 62129856700463))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 33538661785629)) (leaf 990414902064898750246649135120)) (.fork (leaf 68726792233005) (leaf 4309289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 135805324288227)) (leaf 54303183)) (.fork (.fork (leaf 67626206978075) (leaf 4243805)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 54139323) (leaf 445120127705)) (leaf 101717107974313)) (.fork (leaf 1158785629363652716749034520660) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4440477)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4440475) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 119311441272983)) (leaf 46440415236)) (.fork (leaf 121506572230797) (leaf 58384719))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 39058595863)) (leaf 129208120270947)) (.fork (leaf 141304224751841) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 58384737)) (leaf 132506789159081)) (.fork (leaf 119307280507029) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4243741)) (leaf 1158785629363639204299945443412)) (.fork (leaf 443643552467) (leaf 442032743119))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 66528305913909)) (leaf 62128917192781)) (.fork (leaf 80814775779332) (leaf 4571565))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 931005867666333557035696324664)) (leaf 53778831)) (.fork (leaf 1252872095844639916863203786938) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 53598585) (leaf 827006209981051255601953849414)) (leaf 4456953)) (.fork (leaf 4538777) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 1257824460501553204927940493436)) (leaf 439079592649)) (.fork (leaf 99516339658901) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 48453926946) (leaf 464584073995)) (leaf 435857973953)) (.fork (leaf 52883652708) (leaf 467671458581))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 1049828770395719859609753681960)) (leaf 40669405231)) (.fork (leaf 58203051) (leaf 137997098901611))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 812149115899509319876720754696)) (leaf 5218380)) (.fork (leaf 55073325) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 625)) (leaf 4473241)) (.fork (leaf 4588017) (leaf 4522489))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 732911281978543932467369508872)) (leaf 38655893521)) (.fork (leaf 615) (leaf 123709622395033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 648721082183211673325238550535)) (leaf 62129453998121)) (.fork (.fork (leaf 56548065) (leaf 140204577906811)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 807196751205662006868865245250) (leaf 4342041)) (leaf 4596271)) (.fork (leaf 1228113899115946189564484649072) (leaf 4440469)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 56154801)) (leaf 44535523123271)) (.fork (leaf 1049843277800734667185862017064) (leaf 4227345))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 57629541)) (leaf 4407803)) (.fork (leaf 136905372803273) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 1109252612881106658073752371264)) (leaf 95111849811981)) (.fork (leaf 106115691372719) (leaf 4473289))) (.fork (.fork (.fork (leaf 435992208065) (leaf 5021876)) (leaf 140204444672231)) (.fork (leaf 583) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 139105066770555) (leaf 58384671)) (leaf 436126442177)) (.fork (leaf 66527500738601) (leaf 47830433718279))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 132507057823917)) (leaf 4522391)) (.fork (leaf 52232775721031) (leaf 43433863553039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 16084238292916330507)) (leaf 99509627953173)) (.fork (leaf 4571573) (leaf 4235779))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 56875785)) (leaf 123709890928845)) (.fork (leaf 58399683) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 66524279136309)) (leaf 4440557)) (.fork (leaf 57105189) (leaf 57730333745223))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 130304812884013)) (leaf 141304224751809)) (.fork (leaf 123709622493385) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4588003)) (leaf 105015105675311)) (.fork (leaf 827006209980988204657079271438) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 54352341) (leaf 443777786579)) (leaf 67626341195803)) (.fork (leaf 55530505150469) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 4309295) (leaf 21442020302851)) (leaf 58383297)) (.fork (leaf 4325697) (leaf 51129237069837))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 871577492225609516479219892256)) (leaf 48185458718)) (.fork (leaf 66526426767385) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4440541)) (leaf 58186665)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4489665)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4506029) (leaf 58219437)) (leaf 53332689952847)) (.fork (leaf 631) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 66526963769429)) (leaf 69827243532351)) (.fork (leaf 127008828317795) (leaf 128107668906121))) (.fork (.fork (.fork (leaf 53926305) (leaf 4456841)) (leaf 732911280207620468745741565960)) (.fork (leaf 70926889525345) (leaf 124808731320451))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4506059)) (leaf 1247920940039705215139034103928)) (.fork (leaf 4473321) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 55450203) (leaf 125908377215173)) (leaf 4505997)) (.fork (leaf 112711552868493) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 46574649350)) (leaf 131407277777123)) (.fork (leaf 124805644050563) (leaf 39192829977))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 99517815234611)) (leaf 4325657)) (.fork (leaf 732911281978543928618877485064) (leaf 693292364427837482149534138376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 140204578824415)) (leaf 138005018599603)) (.fork (leaf 47834058006599) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4563499)) (leaf 4596271)) (.fork (leaf 114912857825423) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 43431850270727)) (leaf 136904298930377)) (.fork (leaf 139103322218653) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 54843921)) (leaf 122606218076311)) (.fork (leaf 970605443289509498214958530568) (leaf 136905775325399))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 95110776004621)) (leaf 911196408632676376074215096368)) (.fork (leaf 457201197817) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 4456857) (leaf 4366867)) (leaf 53582199)) (.fork (leaf 130) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 130306155323469)) (leaf 114912858317001)) (.fork (leaf 4432411) (leaf 1138976170883411369896294056012))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 85218258296859)) (leaf 132507191861423)) (.fork (leaf 35736342732817) (leaf 16476112489837125755))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 673482904471784551806394269704)) (leaf 457066963705)) (.fork (leaf 732911281978543932467369525284) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 4571575)) (leaf 1109271653573455062324326301760)) (.fork (leaf 141303956250817) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 62127843434573)) (leaf 639)) (.fork (leaf 95115071037453) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 4538779) (leaf 18144022454287)) (leaf 55433817)) (.fork (leaf 4440461) (leaf 53328528793617))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 990405230067978467210733617168)) (leaf 134705812644067)) (.fork (leaf 70926621024345) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 57285435) (leaf 53332287234073)) (leaf 4473301)) (.fork (leaf 30238247673863) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 114912724066501)) (leaf 39035280089091)) (.fork (leaf 641) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 140200551833759)) (leaf 85221614641283)) (.fork (leaf 4309317) (leaf 119310501748873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 95118293082253)) (leaf 132507192058031)) (.fork (leaf 53330676293661) (leaf 55777923))) (.fork (.fork (.fork (leaf 4260137) (leaf 990414902064898750246649167888)) (leaf 96218475782191)) (.fork (leaf 85214097530891) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 1138976170440675999679115264076)) (leaf 4276521)) (.fork (leaf 15940171481205268579) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 49796268086) (leaf 633)) (leaf 673482905652448238364382052360)) (.fork (leaf 132507057627309) (leaf 54155709))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 52642485)) (leaf 67627146567723)) (.fork (leaf 99509896388629) (leaf 53401953))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4268551)) (leaf 16476099295160590435)) (.fork (leaf 4325725) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 4424089)) (leaf 85214231765019)) (.fork (leaf 123709085556881) (leaf 102814874558491))) (.fork (.fork (.fork (leaf 53565813) (leaf 53975463)) (leaf 1247920940039705221737177612408)) (.fork (leaf 812149115899509316028228730888) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 2 (by decide)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe6442f862717e700345f8c36909cd2f961a88ad715a62f843ad89ab0ade289c5eb867f17ca12ea5f7c8e717762cb42d1893897db27e428482df0d822a94550869f104606243ed82e50e2629141204beb97b62f542868841132202cc2b789c517692f461d38bd103e52fa64448b4d11ea07ca5f3c9910ade27125f2c8eb07d92f8e5dc8547072e0d8c05081910c8a087a5f0cbd506a202cc3ad86c70ade17dc4e28afd047a288a5dfc7a30fa5287e49585e70521288e4ad8a23143a287c46784bb00f211aa511cbab10fe03a43ce8079119e288c25d4bdf97b62f545ef850d132215bc42080b3176a271411e8079177e12ec5258af505192efe324850d132215bc0598841177d2f7e5ea8bdb108214340598a4f14aa2f761468af10bed2f6e3248bd583fe2f66409823d12b62f5c5ec8a1f14462f525eccbd905621c8c4098313047a26ac03c8acf09752f66074846b10fe2eac50e88ce97af28845128bd59756233c5e9c79d10fd2f4626e87a6979f086c3c84bc795ee2bfc5e34bc9884e0d44083873d13ca1634066894110f60384291887508922bdc57f813d00ba17143df8bc8979b0b645c98308979722242d888f50f4e2f025e4c9ff005e17845e3c5f714960a325e2c3ed09752f0e0af84730c3613745e0c3a7167e07ca5dfc5f7176a2bf44e284bb047a01e25dec23f00b52eee4ab8bb6977318445dbc73b08092ed65da8a4b14a60a3457989aa976b17dc5788afb051a29344d54bb388322e043a84bb197622e0c55a841897632a5416c4baf921e2eb64f4833697571a742c34ba9905e14aa5d3c17f0a552e96489852a974717342954ba18e8e14aa5cfc4130a552e762ae852a97370e942954b99937614aa5cbc66d0a552e56113852a972714ac4a581b2972314ac30281b2971f14ac14e81b2971b14ac3c581b2971714ac22a81b2971314ac06b81b2970f14ac43681b2970b14ac29681b2970714ac0dc81b2970314ac1b981b296ff14ac217878896fb14ac05c878896f714ac4ca878896f314ac326878896ef16043014b758426180a5b9c6fd0c052dc61df860296df013c3014b6d93ae180a5b5c7890d2614aa5b4c789064a14aa5b3c789103614aa5b2c78909ca14aa5b1c8ad0f112d8601c878896bf19dc3c44b5d900e1e225adc4cf0f112d6622f878896af03743c44b558dbe1e225a9c78910ba114a5a8c789127a114a5a7c7890bf2114a5a6c789051e114a5a5c7890efa114a5a4c789088e114a5a3c7890196114a5a2c789135a114a5a1c7890cc6114a5a0c78905f2114a59fc7890fee114a59ec52b039a035259dc52b0702035259cc52b0026035259bc52b1416035259ac7890f1e0dba599c78908b60dba598c78901b20dba597c78910e60dba596c96d0c052cae06a82c30a552ca606a87b90a552c9e1d18602964b180c018829a9647180c4db829a9643180c181829a963f180c112829a963b0dbc04c878896370dbc4be878896330dbc3178788962f0dbc1678788962b136c06a4b1391e60352588c5af01a92c3e1c380d4961b110406a4b0b81aa03144354b0981aa26944354b0781aa196c4354b0581aa0bc44354b0381aa1fc44354b0181aa12e44354aff81aa04d44354afd81aa232c4354afb81aa160c4354af981aa08544354af781aa1bfc4354af581aa0f044354af381aa01444354af181aa27644354aef81aa1e4c1b74aed81aa11841b74aeb81aa037c1b74ae981aa21e41b74ae78d8a180a572c34f0c052b8e41f860295c30dbc28580d495bf0dbc0c680d495bb0dbc49180d495b70dbc2ef80d495b30dbc098800095af0dbc462800095ab0dbc2bd800095a70dbc105800095a30dbc37a8000959f0dbc1dc8000959b123c0d94acb915206ca564c1ef03652b1e33881b2958b01a40d94ac38366285c2954ac183661b942954abf836614942954abd83660a4c2954abb83661e0c2954ab9836611342954ab7836626cc2954ab58366199c2954ab383661ffc2954ab187f60a6a557c08505352ab64b2829a9557188c14d4aa98f6a0a6a553c45308fe06ca552c45301fe06ca551c453112606ca550c4530a8a06ca54fc1a508a52a762fa845295370a2c2294a9988a604e43c44a9788a616143c44a9588a61a6c3c44a9388a609643c44a9188a61ce43c44a8f836615dc4354a8d8366081c4354a8b93f60a6a544c29b00ce180a543c60705352a1614d829f0c052a0e14d84570c052a0614d886f0c0529fe14d86e30c0529f6214829a94f714644354a79833621aa53bc93110d529d6141886a94e71dcc4354a71887621aa537c0c110d529b64cf886a94d719544354a698dee21aa533c3bb10d529964e9886a94c71a344354a6190d6020c06a4a5f90d6258c06a4a5d8c4221aa52dc86b0f66035252cc86b01fa035252bc86b0a86035252ac86b07220352529c86b00420352528c86b13de0352527c86b067e0352526c86b10660352525c86b09fe0352524c86b119a0002523c29b061a180a522c1510535290e472829a9483168414d4a3f846a0a6a51ec71b053528ee1f1829a94730004154886a946f137c0004a3591ee0002519c5b3000128c61218000945f1cac0004a2d80320002515c00111460dba514c1e70001289e000880306dd289600088d906dd288e000859506dd288600083d506dd287e000806506dd2876000894906dd) (q (ReplayFast.packedGroup 6 0x1b4330822d0fa60c4469f4d13950233e431f85050202225c41d841f15462a8449d86d300da0c446898a1f001a10e432b86f919a62f8c23787d29a7f024c2f78a1f1a7b121c69dc6e11a730e342044d37954a2a8469ac00914861ca2699c89b0b1131de65b81d318e631dc698c85709f22c9a697c92f06e934a65998b2f16ee130469487e09a5b264c695c7c9142934a613a8a1f1a4f145c2984d259952324c1b2800900da159c3898d1f09822edc5bb899308561d7c3cc899d050224bc50a8471091624fc0e9833918ee2c9a691cc1b1506300c111870d0cc214e44c18a73103d348635482549a3f2ccc597871316ee080268ecc9319b61ec44538b6f0fa5346e5538aa1148e2a1a68cc799176d345e3e481ec9a2b2cd45978c930296318403b866f03a6157c1b480ee9a27330c1e8822d055a343a688c95f0c71343e5528aa3198219043b14d0795c6324c5528aa3006e0abc2708d0709d61a7c66180cf0442333c036822d11c2249a686cc93154a2a8c53680eb0a7229c401b8661055e13845718d0709d6342e66182211a131d8c1164d078e1223444ce892f110e0dd40e98c730be5341632b8d0386d2003267dc77b0342324c6658cfb0f22340c53680eb0a7229c401b8661055e138457187cf19961dec5788c2f188a30dc6828bb910320c84050898d0ef534162f980a1037e132c1b086d9095e0bbc4ce806d083a02a444384cd05b6074c40b855b18d632bc66b88b09a07332c31c4d0186f612ac0034cff943633f61b48a0e99f7220461e82d497cb2b5c56989ab144e294c5eb84bb17ca0fb45da88eb0d8e33dc33f4cf999e20f8401d871910f6148c224813d00ba17141d482a315a62b5c56c8a23034e08f41638beb06a2121439e89e50b1a03344a080e110ea2bdc57f8be7051a1d6c5f2856f14a627144d54be7949629342fb89ab0d8e2f9a67bc9910add33c667784070d4608744d785fd038a2504066858d13ca1cf4083853310ea2bdc57f8b03160e33d41468bc7149a1b1c4d589910ade33c267ac10706a22f543ad86c70ade17dc5298cf3935633c65118bdb938a08f2677c55119de22740c78bda99df2fac0d3823d19db2b445114bcd979a33b43c4821108a533b6676852b096a06ca676c4530c4a06ca5e6cbcd19da114c15f81b299db14ac3f781b2979b1e242bf845297872f0c5e68bb1086208145e18ceb19c233b25e6ca95157e2f32676c1f5014a20ec44b873713b61fcc49b8a91156a2afc1848b87083217242448a03132e0ed45e5851b0cba0f0c2de84810d761d5408d82a3168a2d341d381f311ea03c2675cabb157e1d445c7830897631b2c2448a9515762ecc16883a117620b642e48b8b19cd33a620c82d9175a0b441d04ce799c21d425e1c1f5014a20ec44b873713b6269c28d8a9117860d7422183c30b7a120435d875502360a8c5a28b4d17a1339624485c90831338e5268a4b16022c145848b0b0bee26ac5118875047a27142b789910d8e041c163873d034e279456c858d054603342b089410e320382670c9e90d592eb65d6817c975f2ebc04d4cdf90822f6a5eac0b317a92f6645e8bd899bb1a744824bb784b62eda66dc09112e1336631482c499af1eec2414cd582062262669c39b005533464fc86c0999f0d3441e4ccd8a120622665c9210bb533261388758998f10840564cc59316190a661c2df0fb5330624f8120997f0eac01f4cbd937e19e265dc30f101932e62698152996f239c2d14cb584721c72659c3e700e932c6072887c995f14d40e54cad94121b3a655c357108d32a649585e6994f09f43b64ca58a222eea651c195177532864948bba993f178c5dd4c9d84f22eea64dc7651775326634e859a992f1a743884c958d3a0f72649cbbb0806180a648cbbb011e180a596cb2d1775323e2a58bba991b077c5dd4c8b87322eea644c0291775321e4fa8bba990b1af45dd4c8386962eea640c507177531fe0c38bba98fb0aac5dd4c7b97761e5c5dc4c79977611945dc4c779776038c5dc4c759776071c5dc4c7397760df45dc4c719776003c5dc4c6f977628145dc4c6d97761b345dc4c6b97760d4c5dc4c699776144c5dc4c6797761d0c3014c65977610343014c638d3a01c2630c9531775317e3068bba98bb0a9c5dd4c5b8d3a27f262cc69d1175315e34e856c98ab1a741d74c538d3a12c41b74c518de22ee2627c9c7177131363408bb898970c545dc4c49977200b414d4a8b95162ee2623cbb90d860a6a622c98d1771310e3228bb898830b845dc4c3f8fba2ee261ec4a1177130ee0918bb8987322dc5dc4c378ad22ee261ac1fb177130ce1d68bb898632eec3688bb8985f2eec1ac8bb8985b21245dc4c2b977214545dd4c299772065c5dd4c27977224b45dd4c25977217a45dd4c23977209fc5dd4c2197721dbc5dd4c1f977610dc5dc4c1d977202f45dd4c1b9772266c5dd4c199772193c5dd4c1797720bac5dd4c1597721f945dd4c139772273c5dd4c11977209cc14d4c0f97721d7414d4a7d94fa2ee2606cbb905122eea605c445177130260648bb8980f26a45dc4c058cbe2ee2601c2f5177130063fa8bb897ff1a740ea4bfd8c7e14142a4873704a6225c0a5883b1186107c0364bfb9792049a5fcc3b1024e109c1a882c7034d2fde58b8b1b164d2ece5d689e904ce1ab40be8ab515762eca5facbbb1022) (ReplayFast.packedGroup 6 0x324c5528aa3154234545738c5d192628fc6a781d316ee2ccc5978aa5154611c43d28281125e10ac4c087e11aa600dc6aa83311ab1345633081d308e20a0421587e119860bfc26086a5006e01b411682ad124e343c11782190996290c29084d9095a052c0b28d149a3f347c215828108e2074a6a6c73719f218fc282854904a6050c228878710d234dc0808897069220ec20f87131a9a22d45db8799112e33e431f83490e2634dc62e8a5514a62cd45988b2f19261414080883b083e291c5218a3f0432198416e81d3110e03bc4ce8439142a157c6a08d451a8600dc6a388b5176e291c3cc889719f218fc1a48713154a2a842568d1302b935366a68737112e33e431f83490e26317459a8b2f192614142a48253020220ec20f8aa5154232a457181d3110e03bc4ce8439142a157c6a085ad04820a946a34d4d8cc23524661890904c205ec085803700da1f4c11687e716de23e42f789c91a9a13aa6d1ca5514a618043c384510986088c1e98aa515421dec6d1877b166a2cbc6498d0d181a30140a580771946131c2af843901de074c6138c231a3534363bd81a115ae33ec6868881187a260a686c7911a1a068464989830c7230bc6228c37188202840df8363193616dc2f98a0f0872219414a80d1059a2254265838b00d9368e10c8da3199a01dc1f5814b1a6a1c4a6d1cc0f136a130c3868c931b462cd45978c93156a331c6308ca3098e157c21c80ef05a634945418c470f2231dc5928ae3114e19840b184e10a721f4c690803698ef324c0e94d25998e318459a8b2f1946131c2af8439016a303c5538aa11a36347c5218a869b47052c6d18c03181e018c5418d251806303c573871300122ffa692cd231a4a2ffa6d1cd1b1b46290c2b387131a3e2edc5bb899308561d7c3cc899d050224bc36c8471091631dc3c88881187a34ca6d1cc0f154e2a845434da1845a362401b8221024a17ec69d87c09b3f2a9c550881106c629f45434d9d89862ccc59884510b2633e431f8505020236745728999148a2a2c52f8b35165e324c3158d9b10be35fc50a820d133a07b46c04d9d9b2236226cdc62b148a2a2c5998b2f154e2a846bd80371b2e1dec408836314fa2a1a6ccc92f038535ee57282ff1af634b6696893e9b2f30045228a8b14be266403d820c9b2329145458a4f149a2cd45978451136a130c1118897107633e420f8d9306c6204433e877b00da30046ca8ccd14ca26643b580370296362c651877b1b2226f40f6899d0e1213ac66d824709c202843c88c4500b536565528aa10e5211741204d93954e2a8453e8a869b23332c3798113188a02826c7c85108ba01b437c820f19a6332c25783b709c61f9c050814b09961dec6228c4f066630240db866b0f9d36360a58ca3137a332c379820901421dec62281129b171e1c2288897107633e420f8aa51542330c06785ad1a8601b429082189b1318ac5228aa5154226641208cc30aaa171c11687d30bde121c20482ef0dc217ea6c3cae505fe35ec69682909b0b2b9467c863f0a0a1524129873702022a945518d83133a285442f8a1f12ea330c6bb4b13847e01ec42f87910ef62c4c64388569b072b945458a5f192607b46c08d7f041936066068c090296328c30a84c69aff18ac11f807b10be1dec0e18d2f1ac935f601b823f00f635943bd4d7b95ca2ddc23482ff0fc135e65f787909aef09dc1164d7595ca33344cc803705fe0a4469687e09ae7121c28b81789ac304943e04d5d8fce01b26b5c369143535c65458a4f149a21a4261870d19262a9c55085670e262edc5bb87991ae22ddc5998b2f10d2324c6b58567176e1e645bb8a8b14be293c5268b33165e130c2c9870d154e2a8451e8a8714fa303c61383630432158c6af8d5d133a264c2548ccd08d2083439280369ad71984572862b1ad62b945518aa10db2001c4ce828113260dec45f885f1986130433288111ac135ae6b28d671ad535c63bd8d71195228f430b8a87181e35bc10c4d718ace2edc330862b15ca1e645518aa11ada330c17f84c10cca359c01b806d0fa61e44076846f02ea336c4488cd3082e2fbc05083630db2283c6448c65133a10e42ac8a1b164e172c2944d6f8ac6207a6b6cae516662cbc6b5c93f1a5a22fa6b4c7c91325359e5518aa119860bfc33280370fa61ec40764d658f22321c6b1c17510ad358603687d306c6105c2374d5f947a32a466181729abb322c51e8ca90db2207c6adcc9307de1c943c885f309c200da6acc22d0932355e15687629aab324c55a8aa315421f4c0768cdb1122229c64d80a09aa732a45528aa3104a08b424c8d518ec629c44814d4f98ba324c661890904c205ec01b806d0fa61f9c47c8d4a9a9b04ac255858a9a97074c443899d0e1213aa6a4c8b5176e1e6408e870d02e5351e0a58ca3098d350e67c863f0a0a040444b883b083e2a9455180cf0442350a6a2ccf90c7e141408088971076107c5528aa3052224fc18880931a8701b41168d3f91c209da6a0ccc3052224fc188809300da078c1164d3794aa294c5998b31165e33e431f85050202225c1a4883b083e2a945508ccd055e01dc1f58b0f006e052c45a8713176e1e6469b82191a8228fc3308d1302ba330c20585550b8e01b411687d3062234fa6a0c89719f218fc1a487130a0a040441d841f154a2a8439482411276330c48485550b8e))) (q (ReplayFast.packedGroup 6 0x32dc58c8b1719262a8c5508ae30be6336c5cc8163177e2fdc66988a51ad614a26b1c28d1ac633d26b0c3631ac2349463f81bf124a30bc53e858e9a4b32dc2f94d35834e2e2443a8737112e20ec0528da3047a35c415185610e3203844a080cd0b1a279439e848517be03a4235887f175628744674d0d981e30bc6428c7f06c606fc492858e9a270dc46cc81aa9a8f35ac4604d4599520fbc12a4d59947e32a4228870d154a2a841208d550bee2bc41468a6504a93556654870d023a05ca68acbf70ab2043c4ce82810db218d45334d1f89c205d45f7832d1a9b0dd409d88d09b1b221c3e486d894cf11a45bb8c93196e13846c7c5f31a6f31d44534d8b99aa23e42f789c89a532edc3cc8ad1144608f456a8127176a23ac5e289ab138a15bc4c886c706a21d6c4da880109861c346498b130e262ddc6948cc312f60ca43548829045a1f4c03685ef1b1632a4261870d154e2a845278a8b147a2a1c60787050ac6207a6c5c28d15ce2fdc2ac899d0aea272402281630a8e1e4451c83629a5332a4694879919522bc42fb811d0f3e16fa694c28d147a1c9412a4b13976e1e6465484510e1a2a9455081f9121228fc1208999051a2bc42fb811d1b0b1e7c4814d839916219a6bacb19162e30bc61f852903b602826c4c79112ba1dea6cdccf90c7e14142a4808d00a6276c39b8101154a2a8c667856b024a132c1168675131202da58ac62b19262e0449f86e1142a0dec177899d050205840e885590b162fdc5ce8b9916de0cb458d8b1915462a6458a8125070a16d26c3ccf90c7e14140808cc30442350c4c4822c9a57324c5bb8ae505fe2fdc49f8d2b0ab136466b083629aff2a945508b7716de1c4c3e98a451332171c1204d0b80c6303c521800917fd2f5e5c48875112e20ec0528ad90546158438c80e1128203342c689e50e7a041c1a88ad1144608f456a8bc9024e2ed44758bc5135627142b7875b051a33c41198cf90c7e0d243c88a3915c62bc46778b8910ea225c41d80a515b20a8c2b0871901c22504066858d13ca09741b18cf104661e44623873d020e2f246498cf90c7e14140808349156a2a94551856f094e264436385f711362f5c5bb8b9d17322dbc38987d31b0200dc6858a5514a62b8c6238aa71542307461f8c3d150e02843bd8a4305da31743828d4b05ba330c6a14d0b8436162407d8a6d110229c4050877b05da31746858d4a97af2b8c6238b19162e324c5fb8559021e267414086e908e218d45eb8ae3188e324c15781d318f63174453877b19b630f4440870697af00dc1598589079230bc61f87b10a5202840ed87d2978b289c5e28bd69b03311c15987b1079128e66238127176a23ac1a88ad1144608f456a8c93154e2a8c61d8d931472291c25d83ed17ae26ac4e2856f094e26443ad86c7051a2bc42fb889b0436162453686ed1102075c01b877b03220abc62e870503a6290c238871305022ddc0878bf6976b0d4433f83b10ade26443ad86c7176935865518aa119b6058c2db8bbf0fa6027c0504d7b996e358a6b2ccf11076029456c82a30ac208cc3c88c850e322f245688a23047a2c6458b8ad519f218fc1a4841f149a26ac4e285f3094e1b64507899d0872156450d8bf70a52219c572854703b62044389806d01421dec6ca8c4507ee30045328112945f19940d54d73916a2eda6cecc9315ce0fac0e94d239a461dea6b8cad31445368e2cf8b8910ea1e542918449027a01742e282c706a2109c09384510986164c111873719f218fc2828101112e0d2441d841f014a2a9c5508beb090a1cf448389e50b1a03344a0886101c21c64471856105462b4c56b8b2f16622ccc59a8a2317ca0ec44e281570ade129c4c8875b0d8e368c5268a4f15162f9c6b88a451b3a29145458a4f149a2ccc59884c3154e2a845438c0f04322a2c5228aa109862a9c5438c271952164c3868c930e6e33e431f85050202225c41d841f1ae632a45228a8b14be28bc649861707de1c943bd87911aca00dc1b0837508d21384177892f081223446bd8ca7115e08b44128d609af700dc6548a451abe05cc27582611ab928be10681cf04a935ce45a8bb70f32158c40f81730c2e0fbc661817b02161dec6b287d3045a06f42f785c31ae536763308d9d194e28bc5458a4514be324c67c863f0a0a15241298ae51af600dc4cc8d970ef6367c42f8a15133a07b46c08d7f041928be45a8bb70f32364c5438363181e309c60e8219131228bc6d088110cfa1dec036898314ca36526cec4c30e6e225c41d8cf9083e18fc1a48d710cc2164c5998b2f0a0a15241298d9d006e36446cd8d869b231cdc67c863f0a0a15241298d91148a293c5268b3516662cc4597836d05321e1c2288593044633e431f85050a92094c39b8101112e20ec20f8aa5154236245228a8b14be293c5268b3516662cbc6498cf90c7e14142a482530e6e040444b883b083e2ddc5728d751b0e00dc6c18d85133a285436c8b13041a3024603814b04321854694885f00da25d4470822c9b1318ac6c480371b1617ec50a800d133a10e40f686571a6e363c3948ccd14ca299c3b58d8c9a6f29145528aa10b5a09041528ccd14ca299c6c64da390d21e1c22881430e1a324c67c863f0a0a152412987370202225c1a4883b083e0a3457885f71b46317469b8d4d15ce347c5bb8ae718ba29545298b33165e) (q (ReplayFast.packedGroup 6 0x5d41778161048a329c0b94d2999522e2443a89db0e6e225c41d80a515b20a8c2b0871901c22504066858d13ca1cf40838ad1144608f456a8bc9024e2ed44758bc5135627142b789910d8e0d443ad8cef04ba33c41198b19162e130c6498cf90c7e14140808349083e2ad45db87991a5200dc69b89db0e6e225c41d8cf9083e18fc1a48505020233c40528ad9054615841198719179233bc5c4887501c22504066858d13ca097439e81071a5200dc5db879915a2288c11e8ad5024e2ed44758bc5135627142b789910d8e0d443ad8787136a2004261870d19262ad45bb81f9161e00dc2348ca915a2288c4ed8737112e20ec0528ad90546158438c8bc9024e2e2443a80e1128203342c689e50e7a041c5da8351047a2b544758bc5135627142b7875b19de0974678823319f218fc1a4841f154e2a846618d9b08d22b44511823d15aa049c5da88eb178a26ac4e2856f13221b1c2538c9314be2bc457385f71b1614e4236877b0f22317464384e103a636342f94d8b95a2288c11e8ad5024e2ed44758bc5135627142b789910d8e2bc42fb8ae714be330c2348b7716322c5c56c8c93156a2a9454c8bf703d21564087848b05de2674140892f12661ba436c85750c6a1d7c2b887751b161f4c19a806d14ce1e446c78a390f21363e623889b06c61624617886705c614a26cdc28d149e2a2c5f38a3d150e303c38285631b36347c3c883ef103d2c3e587803708d232a45688a2313b61cdc44b883b014a2b6415185610e322f240938b8910ea03844a080cd0b1a279439e8107176a23ac5e28cf1046608f456a8aa71542293c5458be7147a2a1c60787050ac6366c6af89031a3e0fbc3c84b0f851a2bc457385f7161e0474654870d08da16fa587cd150f2134de3898a3f1ab2330c130817b021601b43e9822d16de34dc5b78ad1192632dc2708d8b0aea04ac4ce8281073e1564246800717ee316c5878d8e9a6f23e46c587910aea2304623899d0872364c1cf8559091a286c1b18bf70a8e316c5878d370a512f5e5688a2313b61cdc44b883b014a2b6415185610e322f240938b8910ea03844a080cd0b1a279439e8107176a055c3308ad11446276c39b88971076029456c82a30ac21c645e48127171221d40708941019a16344f2873d020e2ed40ab8bd713b621a44a389b50986164c2b388b51a3a22d45728b770ace2e2443a89db0e6e225c41d80a515b20a8c2b0871901c22504066858d13ca1cf4083835115a2288c11e8ad51792049c5da88eb178a26ac4e2856f0eb6324c67c863f0a0a040455a8aa31542334423482ff162a2fdc5f3810f051a0a0423886351a5636740498c7b045a229c66d88f90fa6227c0764d1d806e2b945bb8b8910ea1cdc44b883b014a2b6415185610e3203844a080cd0b1a279439e810706a22b44511823d15aa2f240938bb511d62f144d589c50ade1d6c2538cef04ba324c5fb8559133a285468e8af10c560a345458a451b2e217c6cf877a9a3b2ddc6498ae5171221d439b88971076029456c82a30ac21c640708941019a2fdc08782810c6a11c40f482ef0ef216344f2873d020e2b44511823d15aa2f240938bb511d62f144d589c50ade264436384a719e208cc67c863f0a0a15241298ab517ce17dc58683eb1a3a074c63d8c6118ba229c0a5877b19b6058c25680f501d61f4c2e386be9a3b2ddc6498ae517ee043c140879105660fac31a84711b3a311c63d8c5d1a3a1dec61e805a97af2edc4ed8737112e20ec0528ad90546158438c8bc915a2288c11e8ad5024e2e2443a80e1128203342c689e50e7a041c5da88eb178a26ac4e284a719de0974678823316322c5c434878708a226d42618593044633e431f85050a92023402982530692107c5538aa10f322f5c5278a8b17ce18ac6c48ad515a2288c11e8b8910ea20ec0528ad90546158438c80e1128203342c689e50e7a041c5f3862b19de09746788233192633e431f83491afe35945728bf70ab2267450a86d91ac232dc0ba8d7b127232146c84d6195ca1e446b3893e9acb33e431f83491afe2a2c52f8b8910ea20ec0528ad90546158438c80e1128203342c689e519de0974678823319262a9c5528aa10e2629144cc8a871b26090461383630b8e08343e9823f1aca058c3c84d89806e34ac3898a45150e364c6078c27183a0d8c3828d87162a2c946cd8d89199a29946b08cdb09c2016c3c84d618e6e225c67c863f06921c4c5228c930a0a1524129883b083e2ad419687090b162674140848d06f6229c2fd8ca30cfa052c036876b1b2936265228a8b14be11442c98d95041a01b433e85fb001a10e450d8867190a322c6c44bd7912e088c3cc8b8910ea20ec0528ad90546158438c80e1128203342c689e50e7a041c5688a23047a2b545e48127176a23ac5e289ab138a15bc4c886c706a21d6c2538cef04ba101c351821d135e06b4678823310d218043c389b51002130c0a183d3192633e431f850502020d2420f8aa315420a345788ae30bee29545eb8d610db2283c4ce8439110e15644328bf716ee1c4c6b18cb714aa2b8c56a86010f0e088c1e98c9319a20abc0e98c0d18c231740a58d0b0e0a33ec6834d63973a2e645b78b9b006e074c3e985c7181a31cc6308c5d01da11bc0a5889119a6342c05080d119f61c126b0cc931ac232dc56a8ad1192632146b18c851962) (ReplayFast.packedGroup 6 0x30bc61d86610fa61e443328e3b96e2388a6d2ca7d151629146f14d7f99f218fc2828549011a1a5454a8bcd05b22afc55d8ab5161635fc184848905e6280c49b89971b492f065488bc09c73130c6f14e3791c61e4271ac2670c61382659685f3026e215a719ce33128a38240268b6316a938ce0c28b551c632cbc598820e9c5f0bbc5098b549c5b2cb41fc8821034538ae0bb89769c5332dc59688569c4f0da44324d0b9a162192712c1751c1537fe0ba81251c1635344f04dfb996e2cb44e68dfb1bfd388e65b8b2d09d20204142851f139238866b1800699bf121466f85f69bc306146f04dfd996e2cb427084691bf92eee2248bbb06c5387e6a688229c3b2c7458c81bf065620243ec896b11fe386e1c680a89c33317c461862696530e8413382d097a32a445e84d37965a1f4c0408b71050a2c9c0ad89c89a431c645e48a5f15a22b5458b8b191a42288c4d58233047a1e444e28b2d0ade129c4c8877b1a6e321c1b1886706d6286c17784390ef2283c59488569bbb12246ee83b49c27384c3c84bcb9796146a70bc2850b693856444851a96532ca40ba8b0c9c270e746df4e118fb206fa707cd7f091134662b38d189c172cb47054e0d96ce2dac2da4e0b996e215a704cb2f16621be26fbc5ef066237da6f8c05f1be1381e6638a189c0b145c0de4df7965e2cc45998df31bee121a6f8cc650bde151c6f8804497d32fa428d4e0399ae1d02700c5bd0f6e08b26ffc9cd09d537f62758dfb9a9a17ca6fcc8750f2a148a5d6c0a108322eb43184df79a72192a6fac4890ea220b42074df389522c940944c77835a31da6e1cdc3002d33be12e8cee9b83370430d4bb1976213725e1cbb1178537c66a382969bdf265c50182d89bdb0a8c6f5c5610e312f5e6498b771946229c5eb82d31bd30da42af4de79916189c433881d1bcb12ac0014d219a422b44511823d15aa0714299894110ea033457f858d17ce279439e81069bc72a845538a869bc322ac0264ddf871a0f2a6eeca03132d2f465d88b47169e2f426edc0c31bb304ec1b84aef9a721fb2662ccc515dd375e23385c103f137561b4865698b72b6c62d4dd38ece1f4a6e8c0ed0fa5373e16087d5004e17626e6c2c70d8d372e3e487089b731aec6dc4dc98502268269bccef10f6148c224813d00ba292c12e890713ca041c2c68be10d8e34dc0664d159a2a25026e3cc93114d360e6328d829b8b0e3415e4bbb827a01744834bb999662ee2566c9a713b52b265648acd17730fa438f8bb9025a2eea6e1c2b71b832ec40af4dbf986616225e3c46306ce1dfc3fc83cd02ee25dc4ff8bc69b7b1aec3aa4bc7884e17841a8802f058e2f1c6d9cdb30b8936ee2de84809b7309bc0364baf87422ebc0504db7925e1f8a6dac9bd18f619ba6d9c05d10ea04f43ca8523089136c6224813d00b92cee1c6816095df2bbc59a8b3b16fa06ea6d7c161071a080a6d6c73d019a16344f24dab8f4e146a5d8c205176210c26d4c38d06c1369e1da8bb10ecd369607883b511e934ce66a846e9a4317f463bc9af043a1a8c2038cee9a4b225c41d4d078a2e06d267dc3c90f21342e1b488c09ac712ac0954d91985e30ec1b18c6510cd358662089e6945f2b945174d6598ca06ba6bfcb89172210643a88ce10b913626594825719e721d40df879510c1362e5338a21143a362c2b788cf08d62f7c242873d13ca1634066894101c221d45818b0719e5367e56083d89b3b319c5a38b4506c21b64177899d0fd215646298adb15be2c9a5f0cbd517c21b1c4d58afb0bed34ae2b38a0d11692c5651d8ca9066a34760b98a6d04a928e65968bcd15320dac50d82ef0872165c5078b9509d2215a6c7c9e706c5299e6c5856f1792049c43d8523089204f402e85c5058e2ed44758bab10fe03a45ef84850e7a27942c680cd1282038443a8b03160e2f146794d8d97b626aa6c5c87b0a46112409e805d0b8a0b1c1a889910eb614343638485178e366e39e887513ca03842c68941019934c665b8b2d142a0dec4ce82810ab2001c6984b0f8ade1d6c1464d3792822f1c68ac0e110e9340e6818a1a9a9f276c39b88971076029454a8bcd05b22ecc55d8ab5176210c41028bc3132e1d9c50184890c62103c2e4841917022e243a88875105a34d45a68b4f0546069c2b0871901c22504066858d13ca1cf42428bdf01d211ac43f8bab143a233a68fcc47181e2a9c5508a3b150d356e2908a43181e2a9c5508a871a53308c5ff4bd7998e0a844618c5f028d34d667c863f0a0a1524046805313b634d43868b8910ea276c39b8cf90c7e141408088971076107c0528cf115a22b5456c8a23054608f42b0871904662f240708127128203342c689e50e7a041c1a88bb511d62f144d589c50ade129c4c8875b0d8e2f5c6548d290ace22d42e08a3f1ab628fc5688a23047a2b544d589c50ade264436383510eb6130c2c98aa71542330c0e78909021600dc11684691a3e242401b846916ee28fc6498ab514be2bc457385f71a9e1dec68a8539195226d43868791188e30f42c48a77103d347e1468a8b17ce049468f879107de2a1c613820c9ab7356c65484c30e1a2a9c5508c47150e303c6a2828d15e217dc52a846d0e0a07dc4814d5b8f22356c6548af10bee34dc53681729a6f32a412a4d5b851a2f9c12a86170ef6321c51f8ca916362c642338d5b06c2)))) (q (q (ReplayFast.packedGroup 6 0x372c5f68cc31362336c6e84e4d8e2639346658bfd076e15e42dc877b006e02842658c0100f6311436b82d49c9b159c5db879902861c3472686611c92158c01b8d5f094614dc6e54c2799f2225c41d841f0c7e0d24282810100da38f46138a45163e29141308e411bfe35ca58fc661163e35b452289991b2a07e42e084669adb00dc2518d871ada333429b8d949adb372c66582090de609243bd80a10996300462286d70f9d2c7e3cc8bb70c5622d45728b1f1b2e102c7214c278ace1c4c5db879900ae309c2b38bb70f322ccc5978aa31542291c51e86610c5638fc6b6893f16e228541bd87d3133a0a044c980071be614dc01b84f31ba2336c3d88d78984f309c654856302e60cd441482cb0fa600dc11685371bed309e2b38bb70f322ccc59786610c5638fc6b68a8b1646378c6138ae50c562a2c49f8a1506f626741408993000e37cc66685371afa0832742c14b1d0a0a34604878708a226d426181430b26088c3868bb3152a2f3416c8997140618c467c88971076107c31f83490a0a04045998b2f1cae0a346048a8b08a2130c2c98b3316622a945508da1051a302454584c30b26088c72a803705d2393c5228da51b2e08341b1877b047e1c9464589c30f2219844108e0b0982394a727c28d19a20ba47248ca909822b943158e4f133a285449f4da18e261dac5228da5048208341b18cc31b4200dc3f3877b12ba185c3c88661190a382433e862b06ea36642fd4e5780da38f472b8d3b0ace2edc3cc8c29199a29a45328d6e9853159c5db80570f32332c5458a4b19f218fc282810116662cbc6148a47147a298c3308e3f0c5624fc3708a1506f60bbc4ce82810632264c72780071be6128c4b9881517de32ac70981bf101218e43bd4c298ace2edc02b8799151633e431f85050202083472c866115ca38fc315893f142a267472784a30ace2edc3cc8c651516292c5998b2f15b22b5c5e68ca91b0e2b94315893f1ada1b8450a837b16460bbc4ce8281063210cc4aa89930d92001c40a8df31bc625cc6148c1517de1e444ae877b05da322c1a38809108a02ec63e4e859d0a30245458e8716662cbc6668a6914ca1dac2b38bb70f3235342b38bb71ade1e626a6c06d1c9a19842b1881e9d0f3a1c71e8d4d16662efc71f8799176e34ec2b34bbf966634ec5728ca915462a843158d6d127e2dc450a837b0fa626741408bbe9a9b198451e820d0e4a185c1f780370ef61e442518c8b07f238b46a68bec9d0f2a2c0368e87151628f410687250c2e0fbc01b877b0f22128c46a8c8707f2387c7164e878cc213045728e871516298c718867d1b260d8a743c20d148a159c5db8e4d0f313a163898e570ed629146d2806d04820d8c6618da1006e128c7228e470cc13a0e10c8c0f1482378a740ccb7188e29c453d85889cff29f451b858e9a7b32a45998b31045a024c4298d3d127d39f65738c9114be12444c18ccb12be303401b879b1a9539ee65888111a5939ae72d877b1022322c65b8cb1188e2b9c6488a5f143e34b450a8265133a06fc4438c330b120acc4408e6a9cb732dc6238e5a9cf329f43bd8c551882300c65e89e719a615f46658e778f9e18240894e75800e0a040958e689ce700240a54e7199521e44642893f1a0238226abcaa5154633046ab4e6f954a2a8c17f86a5006e355c1164e6d95ce324452f879f0a7239ae01b877b0f3631740e94e6999aa2dc414280811391399e6238cb71136360467d87d319b62dc414289c89ccb1e441fc8c910f2213a449c4e6399aa2dc41428961139139863898c0f14862ffa72fc49b012e0b6a72ecd2d10221dec72dc881187a1622696cc6510ce340c50f4d05981e290c6f14da989d232dc2e3889f006e08b41fc88b90126214c08489391b52102269fc06d03c634fa5dfce4f0b16128c5f68cdb1ba205ac5df4e319c62341450f4d6f9ade159c5db879919522b9471f862b1a5a04a26b7cd6f0cc139662b1861707de39046af877b0f220cd46458e3b9c761f4a69dcaa515421dac522893b09b2330c130873f0816078c33087d3006e08b457284a30eee25d40848d3b127d395e389876b148a36526d0c8b508a2164c6cb8b130aaa1dec33083110c56368272acccb0fce12bc271877b0142132c62286d70f9d394e5728e5186ea366450f4e4f96662cbc4c9880f0b4a37ca725ce4b185e31046228c3d06c602843c88c650cfa225451c82969c9732b40894e4d99521304572862b1c9a392c1b1831114fa06443bd8c410b1d39262b38bb70f321c343308a3d0ac61c947248903199a25ec354822d1bee1f4a726cca90cfa1304572862b1c9732f47188d050355392654584c30b2628f41068c271bc5391e33e862b1c6234142fd4e45998632f45998b31165e05ec08587d3045a151c14285c302122bbe577857c9b97331c59a8b2f1b6a27846e581ec963f1e645db88b515ca18ac02b8b33165e00dc17f84a30a6e24fc3708a1506f60bbc4ce828102c2264c2c587e1065a2c7c5d0807c9c8732c4632877b1022322c62f885f17ea003466581650872132c50d84cd052e334c0434d738f3235ca6ffcca904aa05cc1f786170e4a22bc3c8877b006e08b464282090a6e20946ff4e419952158c0b94df78b8637da71fcaa51546330c352822d131234fa71eca8b06c629f46d285670e262edc3cc81911b261c2c2c78a3d082e) (q (ReplayFast.packedGroup 6 0x2cc45978cad1102396c02d8a75113629ec66d8799176e159c68288850432343c4f38e7d045a334c248806d0126214c6658aef090d34f63bd8d3d1c6229b453b85889c6330ec7408cc114fa32dc6238aa515461d8c05b8885092e159c0368bb706221e64718858f013a1f9c2c482b3006d39d65738ad9034e21d43ca8523089204f402e85c5058e35c411e8be5138a15bc4c886c715e217dc5e384a715a6049c5da88eb178a2fac24289070e7a27942c680cd10c22a8c55087911cea31946588e71190a3824507800708720a0450d837b143e204433e877b00da39e46698529194e32145528aa31c76024c132816b045a06fc3b18277186e147453886b7092139e671d80931a661f0c1164e7595ce29546488af115b2069c6b8823d17d6121439e89e50b1a03345988b2f15ae0d8c53e8e751cf229f46178c890142027c4f34e799c120d8436c8a0f000e0bbc4ce84390502107405488870162195c1bd8a1f1cf233545738c9114be2a8c5508c5d0622074c036879b082e00dc279846e9cf31dec62a8e79188232f410c89e70b1e0684669809f195e210c2be80a1037e3624345810d05b6159273ac7d3010239d427489389d0b3a1433087870e1a2a0408e8aa51546330c6c2879f14e200dc4128d089b0b330c08e85be9503198408e8ae7192221a44da880109861c345998b2f150207e42e0846695032a0408e8b33165e1e6c6f98993133a1ba436c85751cc61f4c732846d1b0a047452a8aa71546311c65b8d1f08da226c10c858903ae064461e8caf06c61dec4e18d909b0b01b419a85be950300dc3cf8a81133a264c45f8b710fa61aa42df4a818f3e2a8c55086d90aea399c3c884e91cd21f4c354846f1ba20d0466d80a11912147a742c799176e130c3308567147e1e1c38680631d0a2a0465b866115ce29546488a5f09861c345998b31190a361465381f7093208641168d0510a6348c62e8e0906c21b64177899d0812221c24385ab03a536166428a3f1b0a28fc0bd81729b0b1f4c71d87fd1986361401b4a8186c629f46f18c231502330c6a980370f3e0952540ca8114fa159c51f8a5503ee29b410c8bff1a560952540c81f02e614e40bd877b190e38ea742ca3f14aa1e4468f846d043207dc40f4d4995e217dc434878708a2034c4da88010986050c46b822307a6018c67c88971076107c31f83490a0a04045998b31116a1c4c6a48af10bee32445718e851502333445a8bb715c632a43cc8cf90c7e225c1a4871314aa324452f8cb511361ef43c881bf18fe215c1b086d9000e0dd4177899d050224bc054888706f623440e98c0d18d631840a584ad054a00dc1fc8e610432361c49f832d0a7e2e9c24d4a81999a22d45db879915c633e431f889706921c4c52a8c9115e2297c56b8a81116a2edc3cc8cf90c7e225c1a4871314aa2a9c5518c47196e341410c82dd03ae32bc5008a35032206fc1b18c811cba32dc62382b3109a22cc67d4e5d806e361c72e4a818f2213a454084e915c61e646488af114be2a9c55182dd03ae32bc5008a35032206fc1b18c8118ca215c51c83610db2219c177899d10221074054888703a631ac72f87d8950308646078a431a1a341442b8c230db2267444381d318c2052c0048bfe9d0b22d45db8ca90f3233e431f889706921c4c52a883b083e14140808aa7154a2a8c5508e85198609040ae8a811486086416e8d43006e35dc16e8cc3154e2a8c17d84a500da24ec0a58e4b1952204472180eb0342257c6888c1f0921392e1b181910e16075c0c18a75102d35de6bb8cc3195232d444d87bd14f61e440df8d0f18fe08b442b832f06ea366442f4d7783ae32bc5008a37032206fc1b18c8118ca219c50d8439001a217c0498d769d0b22d45db879914aa2a9c5518e85116a2edc3cc8a5516662cc459784e91c9622d45db84e9196e32a43cc8aa51546335404082851272001c140837b0256287c49f8683194e024c669822d1a822a04521821917c634fa6a0cca9154a2a846ca824100da350433e877b06c629f46b04e4b8fa6392c3e98cb719522a8c550873f1ba211bc66d8cd3082e24e41b1800718ca32141408a3906f614a429f893e9c9701b46d487d3196e2a8c5508dd108de336c66983411272028450784390cae15f437c8ccb095e15e43ef803702961dec60280eb1c953a163c88c471136341410c82dd03ae32bc5008191037e0d8c6408e5c9a9319845898a3f006e3524661826102f6042c03687d3045a0a144b088b90592102417782030d06334c2a3839706c6028453e8c4313cd3a0e2618d71047a2f944e2856f13221b1c1a8875b15ae0a345278a8b17ce3a0c14688690f0e114426181430b261c345d98a95179a0b644cb8a030c6233e428d8abf0612269c4ed8737112e20ec20f863f06921414080854904a6023434a82f310aa014c5998b31154a2a8474288690f0e114406984c30286164c111870d19f2146c55f8309134e276c39b88970c7e0d2428281010a92023434a82f310aa014c6638c27197a39346d283631b9633446cb89990ef6322c4618c5f1386189c6328cbd198e2cd45978ad9179a2a6447f816f103a0bbc4ce8281142607b44078003134236d471985ab0475372e5228cbd154a2a8401b84a3076e372c66685370482330c7228e470cc1372e01b8cc7165e2cd41db8db503da26743848aa31542) (ReplayFast.packedGroup 6 0x225c41d841f014a18fc1a4850502022a2c5278a4d14ce2f9c5268bf915a22b5456c8a2313560a8c0ab856107621c645fd4bf9975621fc07482b10b4e29345258bf9159e2bf44d585f7138a069c2b782c70d8e26425fcca4d1496288c0ab867f0ade26445fc89ab15f617dc36382c7034d2f9e0d38ad115aa1c1451189ab047a2f9c4e2856f094e26443638d9319f2225c41d841f0c7e0d242828101154a2a846d28cc31b462b946548aa51542330c17f84c1006e01b471e8e3f0f322edc3158567148a26646cb84d91c862f1a6d1c8b50e262edc52282410f3226646c380369b4b2c6c58c8da51b462b945518aa117da32a4653898900ae36625f6c0570c562fb4470867500da132c72a86e1001a3514323862b00ae1b841bd82ef050205842c585b5050a2e843e9862d006e138c4114d4585de10e40b088650b6a0a145d28ba10fa634cc0768cd3068202843458c749cab32a449f4bed8c56015c6608ae519522a945518277016e333c2878037127e1b841bd81c305de0a0449781610b161f8c2da8e6317421f4c5f6832d0f8614dc036814b181239526d1c22d12ea2b94654893f0dc20bbc0b08da29b4b1c4c5228da506c6015c3158d45165a32146bd8d0306c20dd4408867d05de24bc3bd806d02c223446cb8d950b6a00dc6668ba117520cb26a2c8b5176e18ac1b18799148a2c7458c8a8b0f22378c60e8d45148a2a2c45a8bb70f321e446f18c1d0c56015c58d8b19177a00dc5318b25179e2c6c58c8cdb01f61f4c14289c91b5e16d25e7cbcf00b60e74532895d037e36543bd8c8100da20443f38e1c94c71e443158057195224fc53186e101f60bbc3e981611c2d35160508c8d1a8a336c68188110cfa1dec0368d9712ba365401b8e13199a128c5f58ddf06593516646879115162f3c02d839d047e257401b877b10220bb470e4d938cc228f46c986610e322f241468a4d14ce069c56a89ab15a2288c11e89c5094e293c3828b19162e130c1118da506c63514661826102f6042c484806d0fa608b401b89610a8e1ddc34188c10872286c2948c2f191632043bd81bf1802185c1af89829a8b0a3451e87191792293453381a715aa26ac5688a23047a27142538a4f0e0a2c6458b845101a6164c3868cf104662a2c6a287911bfe32142518e2d07f2283c1ba8439125e02c450d88d10a52219c5f68cd30d1e315c665820900da2f1c4b34dff806e1c945898999116a08346048dff0295364e2b38713176e1e646c983630cc2158c6a48a3d19e208cc40f877b147a29341f78e591a42270c0364da989d21e645db88b50ace0d8436c800706ea0bbc4ce8281125e05842ac812b11a21cb41228b271a6e214c5d08ba905f61e84021822d1b52355c19680369a531cfc6994e5f837e1a646408cb71c1228e41b0886705de204420e80a91cbe384253cc791188e226c7098589037e30bc61f849b021a028273acb1b162e1e645db8e75116a2b9c2b38a3f192214f40f48e6d164e240c5b8817b0fa539d617789e302c22f826dfccb509d21a643c881bf188e11b46df4e85998605ec3548713006e1e6c1fc88b906592f8658d8b1915ea2bc439682450d42329c2764e6f9cde1a94053822c9abb324452f80370f360fe40e98df309d6318465c8167192d352e5718c0f1922297c6238cb71ace226c72d8d811cd61dec01b836318ba1e6c61d8bcf13ce336c20b8d5d1a9537766078e09190a32241b180a113ce13a404f893901021f4a739cae3181e2c6c58b8c9114be1b644ce88870ab22c9c02181d3181a31847398bfe99d72a545e682d9157e2ad45d887a70a361fcc4d38937061233ac0788b8719c223d420c85c91bb933d65ea850d020e12145da81a711d62b4456a8bc519ea29845f04d49947a185c40f4ddf9bbe02a2681cca916322c5c2fd8d0310cd298e3c88ca9151630fc49f805b001a298c4ae84391b261dec50d83631d0720446c14da380ae214c2da4beb837e277c641810d09352ef65458cb7187e11f45de4c75889e31d44a14d99848a1a146cc893e978f24ec0a54ce3952a2f3416c8abb156a2e1c5c784190ea233842e484891406265c1da88f501e224dc3f989db0e6e225c41d80a519c52f965e1859f1afe21d43ca8523089204f402e85c515ae2b646b881a7047a0b1c1a88be5138a15bc3ad8bc715f22c045f3828c978f2b640d38bc30b3e35fc43a87950a46112409e805d0b8a0b1c6b8823d17ca27142b789910d8e0d443ad8bc7094e2b4c0938bb511d62f140ab8beb090a241c39e89e50b1a03344308d8b11c633e431f85050a92023434a8a95179a0b645d98abf15762a945518aa117621e9c28d8309134e0bcc4ed8053126e215439b825301e2225c08088f510760ed46d3841f132e353c50184f719c218c403182230286130c4da878710d2368c3a88e8315e217dc52a8d491d0a39d466186650d4a130473787d3045a01b453c8641014e34cc49382190f32060c6078bb70ace34145218d289ceb2b9c56c81a710ea1e542918449027a01742e282c71ae208f45f289c50ade26443638af10bee2f1c2538ad3024e2ed44758bc517d61214483873d13ca163406688611cea311c65b8d3d196e311c5738cb11cd629bc53a81e1037e09946408e7b0ef630f402d8cdb1cfa01b433e8d2c9a7b0d8c53e8c3b1bc634f46238a7d1bc630ec65b8a551666))) (q (ReplayFast.packedGroup 6 0xdba5dbccb114fa249461a858e978b336414a4d719ae208f456b8ad30cfe27144758bc513552b6667a8bdf15b212140d34d1f99a625a25a2ccb70be52d365a68b4519d52f062398dc117622f026dfcca9001a23042fd82b900892c6e307836697ab2f541464b1795ba2b7c2da4cf1995a094263bcc47020a086a677cae516e219940d58317176b36dc0e14a6794be0832639c73518e625aa69ac9c50b4d33864bf870f150d353e02c83c719b92d1e2c884be969f2d3c5a38ceb95220e9c67581f29b4f1cdc44b4ce394fa087a5d7cbaf05b1349605287371a492f962488c1f0c713a0e6588e8297bb21ec2918449027a01742e28a4f14aa2f74083873d13ca1634066894101c221d457b8aff051a2f942fb4cf581d211ac43f88cf143a2eaa5e8cad90546046c3aa86bb090216f41e1865d17a2146a5e4c727078936c66d885c497bb0d444c8875b0d8e2f725f2c7bf005e1d6c2b789c5047a288a6bfcb2d196e215a5e1c0611842209a675cceb13b61cdc44b883b014a2f0c6bf8b45168e0a8c0d385610e32362a5e1cb4f034e2d341518ceb13b61cdc44b883b014a158438c8d8a99f312ac1bd4d7f9afe21d467c863f0a0a15240468695152a2f3416c8bb3157e2aec5d887a717862f941518ceb13b61cdc1298897107602942b08719179203840938941019a16344f2873d19ea338c57c830905e624dc42a80f111ea0ed46d389971a9e280c27b8ce10c6234d43a88a6710d21e1c4da88010986050c1118af315ea0a8c44b883b014a158438c8bc9024e21d40708941019a16344f2873d020e2ed44758bc513562bc467a8cef18ee33c41198cf9083e18fc1a4850502022c5c58c8b1b163a288c11e8157138a15bc25389910d8e17dc52a8dbf10d21e1c4da84c30286018c68f8af10bee2b8c6488bb715c632a46078b1b162e32445508a991a0a290c6118c4718361e446ee86d9000e39cc4ce82810ab212dc1bd812b164e3984464852119aa0a14040806d08960a44341867d19a6363a5dbc5670e262edc3cc8d4b0cca2dc45fb8559133a15d47348e630f2200dc1598e669a971f4c6a587911a1a38241b086d9000e0dd4177899d050224bc49988870ce6264c1bd88d11aba330c7374d5d95c632a457c8af5154a2a64148893f194e024c11687751aba18b46ab4d1f8cc2347c3c886611476130c68f8c0f15e217dc58e8b1b16322c5c3c381430e1a018c6488af514be2f346f18c251836348c62e8c871bba0d8436c800706ea0bbc4ce8281125e278c0b0888712aa1b2409588d118fa13a45f0811d08ce17046a888531aaa330c74287d31c76388c0408713164a1a0c6ad8b1303a601b401b839701ce21126a8caa5154608b427685b5050a1f4c04a8d509b7f1c146df8af10bee2b8c6548cf90c7e14140808e6b194e190416e822d0f32214c5db83f5116a058435282ef0dc224fa735caf10bee33e431f850502022a9c5528aa31cd632c46b3819103ae32d444d87bd14f61e440df8c7f1c120d8417781610152126c0868ba5014216d462180931cfe02dc1164d67996229f45718ca915e217dc5528aa30f322edc2b388b51ace1e645db88b50ace2b8c57885f71922399436c80071b522674140855906f62c9c4778a1e9ccb13a465b8c9115462a8449c8e6519b6020401b8dd10b8e1f4a6b3c791188e359c61d8de31d0239fc4428193045a024c42983f502c20bbc370893e9cd72bc42fb8af919f2225c41d841f15462a841b18e6b15f22bcc5788aa7154629d45718af915e62bc451a8a01013a06fc64086991cbe1e4472d877b102239ec6c18d8706d600dc17782b3015229e253ac1d714ea226c3de8e5f0f2139ae3cc8bb70ace22d47358cb7190a382451c86d9000e14a4433899d0502334c1718559025601b46948d369cd71e645db88b515c61e446238d671cd629bc53a81e1037e320473d877b187a016c66d8e7d00da19f46964dbf95e217dc33081f7163226d4400870d15f22a9c5518dbf1cea346c236879f0a7229bc3c880370ef6075c7328c8703221b6451c8363133a360c44389c31cda01b438982611ab1346e3868af10bee19840fb89b51b7e39d458e8b1b16322c5c4008d1b05de278c0b08dbf03ee2a9c551841d015229e4708819106c6207c6428a3f0e2632dc6488af515e228040df85bf0936330c5cf8ba51c76147c2da837509da24bc4688e849c23075c65b8c9115e62bc45e68a750f7a06fc63f849b1c2204345cf80970a3e0b6c36c8c5d133a221c4aa86c918fa30c44228d751922297c573895903a535d63898a3f103d346e23385c115e217dc33081f716362c5c4da88010986324452f8aa715462a8454c853d06d607a41b081331a3607a457885f703ee1c346488b130e262b9c5938b710fa61aa42df4d1b806e39946238cb71136396c0eb85890ef6064460e8c5d06c6346c0e98d75164e1e6c4644a679b16069a671cbe505462f0c2cf8d7f10ea1e542918449027a01742e28cf90c7e14142a4808d0d2a2a545e682d917662afc55d8bb10f4e146c1468ce30612269c17989db00a624dc42a873704a603c444b88f510760ed46d380a5132e353c2b08a0309ee338438c863109861d44070894118ee03342c689e50e7a33bc0838a6714822a2c6078de294cf0a3438c8bc910d21e1c22880d3136a130c0a1859304461c34678823319f2) (q (ReplayFast.packedGroup 6 0x1692524ccab149221c2771cc47196e1c1a770cc47196e016a76fcc47196e0f2276eca7d1962279a76dca7d1962163a76ccc47196e086a76bcc47196e162276acb7b19ae242a769ccaf0aa53b465988cbb0ba13b3e65b8b2d0a3d3b3665b8b2d12713b2e6678b390bb93b266678b3908453b1e6328cb110cd35966588d649d8b32c463282969d8732c46328528945f32a45174b3d966e33343904cbf966632fc59e877498b7291c255854f18b53b0602c84bb119e19fc7094c63981a1f2438b8c629d7f291c3e4839f18b5325e65c8b2f192d326665c8b2f1931325665c8b2f19292f8654b84ab0b3a2f8275eca9706d208c45f04ebb952e1f2438a8be09bbb2a5c0a68be0963721d46ee8b1a9b9b069c6e685f699bf337c0d34e2b9c56069a75cc1a7058e0d4275bc1a7090a143275ac28d0ef617842534bd9851a1dec3ad8bd895af0a342f0812696532ca416c4dc1874e0c246e08ad69d670e9c01b8dc10da936ae6d583a69b870c2401b8dc308853ac6184847315ad2b3656683089b7b0a8c6de811a9d5f17dc08386c69d5b00bc2fb4e359c6a0282755c71313e60292754c8f503e52ec65d881f29d4f00dc23986d49d4b1c9c4e5881697ff1c9c23a8bfe9d471c9c1ef4ea18e4e1fea74fc59101e62ffa74ec59104d12c9e09d848b164d2d5625581c116a93a6e255810f164d314e255877118a53a66255884e9d2f12ac01a4e9589560c72749c4ab08493a46255842a9d1f0da41bc8b5498fb0da40398c7c9d1b0da405f8c529d170da41274e8986d2212a70fc3690f192efe1b480b0950f25bc46e8a869a9b25bc4e04e8792de0bf260ac52f046e31f25f7c52f0f8e2c9a6b7c52f0332314a534c52f123d2b0e1c6801b15852e561c6859717292e861c6831917412c361c68779161930a61c684f49a770e340c54e53871a1ad2705c38d083938ee31b835b1c75297631b824b14b9393e31b831b102d368631b880a9caf18dc31e4d7d8c6e0f6a6fbc63709a930b62cc8011185928a62cc86331451299e2cc88c714cd35e62cc888b17fd35b62cc8a06963f16644a84d5f8ef6109c2534e498ef626445ec4cf5935619841d881569a6b26ac3308d3519e92ff63e488db1729391e3e4800b16a939163e4895518f938ce3e48559164d372e3e48287161939363e4865318a5309e3e4880e9ac31f2422c4be38f9219ca6cfc6eb1b3d34fe1808c2c9a8308a45434d1189862a1a725c3831c7535de2598a669a871fac5334cfb8b26299a72ec8fb14b931ae02388169a570f4c40b4d538f522ffa6c8c06317fd342623d8ac29b0b05145ca4a81860a2e52538c4c5172939e643b8b549ce30f9463e4e31914a2c9a577c19f1619343e2f88b0c9a7b24d45864d218bda314a72cc83b014938b623183669bff21ec2914ddf820e0d425f5c427024d2eae26b8baa9c2723ac5d5c3ed175536fe66a8dbe9be332c46f84dfd99a237f26f0ccbd1bc139de6568e769a9332a46a44d1d9952347270cccad1c31385e66a89c89c3b33543414a6599aa0eca6d7ccd1065933066608486979f32b44c14a63995224fa5decca90bf52ea6654885e9b2b2a244644d039966047a5d0ca6110293516654881e9993332400e4e55996615926ccccad0f9d2fb666c84f09c8732440e94bc799b21e12663ccc71009365e66381469c7f331c1834e3d99a2208a6d1ccad08013696656808a9b2733442754bfb999203e25fcccbd07792f9e65e89d49aeb32f41074e11997a01326acccad0c4d39b665e857c963b2c7405d4d1b9966055273accd90bfd39f666c80d09a6f332c2f54d2999a227da51cccad022529e666c83329b0f33643534d83997a021a73dccbd07fd397e65e896694eb32f41264dd1986221126d4ccc10859399666a80ec974b335429d4a7b99a21afa6b3cca904a939ae65e8732962733543d14d5b952e2162711cca9120538ee530884c9d0b32a42df4d55995205ca6a8ccc104ed2f86633806e9a4732f437c4c2599aa01126f1cca903552b0e56189ec98932cdc66688e8968b2cb45a24c77996e31da73fccb11cfd299e5458a6699c732c46714e09996e3822564ccb3159136d66638db498eb336463a4c73995a31ca631cae918c52ffe6078bfe9b3f31246cf4bc399b22f0a5f2ccad17c9355e66a88829af72cb46bd4e25990e3892682cd05078d39be7378d5701aa0c8c2954d579aae06cc1fe852a9aaf21ac1c980d49cdf39bc6ab886b004603526abc1b30e6214aa737c0d50d2214aa6aecb2d190e2d12686ccd5062d399e0a58901112d39a665987d897ef19945728a1e9a9732cc24d4d8f99520fcc15c85fa99fb33f44324e61941e39ce1b487569cb7226c72d4dcf8996225c380873697bb03ac07a81129bd7314c1c687e897a733040844cf5856233d2715c77f0ff20f347154ad786ba110a6eecddd029d362e6c587190ac22b5c1514bdf97be2f4a6c5cd8b17a72b540d34a2b945637ac5e94a2b95a60a8a568cad117bf33d42428bde97a7362c568cad1034d2eae5e98baa97832f6c2b78bc114562f725edcbc117b628ac5114bc1944e34144d54ddd9bba2f041ae80c7042e05c46e74bb397660b441d08bcd152a0b626eecb4d054534166828ddd01aa23f41b74ddd9bba21ac41b80d49bbb000448c836e9a0b34146ee80010ba60dba6eec86b06860352682c0d502d2) (ReplayFast.packedGroup 6 0x3d864088ec49ca32abc7974d5d9aba0c447284f5598fe3d527afcc411db53d7604f8edc9eb72044741853f17513d66621874f1db93d5e0a085471a192ef67108d0c9b7f307460d8d10976b2fdc5da8d0c9d1720447458dbf177a3b1a6c7cc3d1dad2ef6446853f1c2e2ed45de4dbf9a0e35ac173800d1b7e363c70b4acf96520cf42a08ace9eab095c6bf4b319652187c2db8b309ea72dbc64d8dc69dfb34bc77e4ed19da233ca6caca451b29367e6278aab086a1acc6cf4d019a022d125d3cba71c793d4659483f909c22cc25efced7122a3512568cdc51ab13bc66428b449da32edc5dd4d09823a351269bce0516892dee0408163063e38d2692ce2d1636167c5858d2496fb30f47704d9598121dac67d4bd38ac63522591c70d04462c8a614cc01185133261428a649dab38147674d3d9d9e33fc59e4cf19d8a376c6914e619cc23952765cc031743290c5fa4b9b83422f92591ce8514e62f9278ace1d1a8e2cf2588c9b5147a2c447704ec98126378a6f8c9c31be1371663d8e7c965f13f41c788911e392cd637d8e64998330045228cfa95632ac46cf4b11983e33ea598cb3119d13bce6e68a4b1e7538d65d68e3516632acc6734c29948a266467d4ccf91363b7a5fdcce719c934e668e8e85147e047468c4d25959a34940fa4bab99ea28845128a2717552c3675c8df91b6133f664488a10c3e2f1467e8b529a772ec46d54b39823a388a5fac5211b212cf61328ec297c32dd40358be09b5f31047764b9995fa2bec7264b9d980a3662780cc8d1d853a265008d1a96a713a47674ad395ea2bcc6294cd19abe33445ec4b33921a3b0a717ca5114ae37345ea4b19873a3b62792cabf15222ec459f8dc09d172c946458811143e00345f88f1f191620445928a1f001a35ac7628b571a4e12f47458a15184e34b41328f2519f21b846b9888d0712243429f8b1916ca38bc5998ad316a63a247808b57173a2e645b78d9305da1f9c68f4f019e0223c42a38daf19522cf462f803317e936be6d78b391a762e442518b0c9a7734ec69c8e5317f6333a744cad3191635ac7628b571d122fc46148b31171e2e445c08b0d1e0223c40ed85471de631cc1858b1096632ccc69c8b3119822d4c59a8ad3165e322c6b58ec516ae389c7458e891baa2fc46148d3b1b8a394c7058ec91e2a2d5c7458d3b16462c845b28b0115fe2e545cd8b6f163a31f41a38ba11d96012c4e88d1e9e2b3c546788d3d1e02076c76a8b351666076c2a38cc89d9334e46608b57185234ec6e28e531c16322c5b28c731ab235d463d8ec916022bfc1858b951c062e645b78bc51a3d3b265ab8ec91dea2f4c76a81db1a7a3652717cc8b1ad63b145ab84bd1d122fc46138d3b1b8a34e47298e0b16462c845b28e4d1c5e2b8457e8b7d16f22dec5c18b8b16fe31f47808c5f11e2076c2a38b3d199e33246398ef517a63b2419d8cc097f72c0457f8b949de730a47798c5f068e2fec69b4ef399e2261c588cb111de634225fdc64717412c766098b7f06d209ec58e4d3d970e2e2469e4bd397a63b445fd4cc998be0d1c69b8cc90f9a33047644cc997a63b446644ccf9b2636bc1908ccf1de2330256ccad915a22f7c7264f4f9cfa342c6864f4d8bde385a7a5cdbb1b713d2651d8a0d1a393d1e6e68bd49e473ae47914f4598763b6a7a1caa1154e33827a0cd450e923cfe61d8eda9e7b064476d4f3b9d722c3a79ccdbb1cb23aac79c8f2d1ccd3ce66dd8e591d5600247334f359d723cd279bccdf1d6e292c5ea4f3597b23cc47244ad797d627fc7568a4b15ad3cce5108a251d8137fe6ff8db11d722bfc57b8cf7161e3cc65258dcc9e5f31447834f2d9486302c6c84f2b8126298a794cbb11d4d3c9e68a8dac9e332f6c78c8a21144a3b02792c00d17e21b847058d7198ba2bc46788f151ae1365e652806b0a6e365a791ce4917b22bc46e64d7198ba356252ccb29159f2b3c6744bd194a22f545e88e6f14b2295c7568b0f1ae23c646de8dcd0b3e36ca790cdb11b7a3c6a78fcae915d633c278ece35175a2b3e5c08ce69e332b5478c4f139e26373269acd35159e198433f8156959f2b3c5114bd19cde2c6c3df8e2b1b622f4478dc59f1bf13c666c68cec9e2f32147634f15930e3bd2789ceb915e22c3a788cf1114b2295c5288eb91b9a2bf457d8af114462c3c6c64f1194b2294467b8bd519a32bd45798d8d1445379e6588c651bcd337602c8cdc97eb32b45fa4d2d996234b26fdccd11bf5384e02c84bb119e26ac1d88e129757016425d88cf0cc201045d54f0f988e32dc1ce85889c87297c29782b51c853c36609863700921a226adcc110b321b6c6ad4dc795821f242468dc69ba32de43e486c91ba136565b287c9096e3652785cb7f0f921da458e4f0994be1f244438e429e0f30440d88d5a9e0b2b0431a8dc69e072de40f28dd09e032d9432c8d949dff297c29e8e429dfb297c3d28e429df7297c0778e429df3297c2388e429cc71ff47314d13996232345728c65195219f426088951a260a5a5ebcac10c2a2f5a77bcaeb19560b6a77acaeb19560462779cb7b19ae098a701cb7b1c053bc665d8b3104d53bbe65d8b310e993bb653e8cb1079d3bae53e8cb10e153ba653e8cb113cd360665b8d80999f333c59c80ae9dcf32ec08b4ee59972036a546ca8d199a0d52547cccf151e134259bcccd166e))))) (q (q (q (ReplayFast.packedGroup 6 0x245c6de859f1bf236c479d8af515e6288c6f68db914a628a458682dd032206847278beb19ea14e469c8501173533765298d191f12341466e4f099c2236b475b4a939c9236f42cf8b0d1526357c5ed8f3314963342549cdcd1bf236c2587cc03188234645258b0f15ce2a4c0a188d3027e3a1c7cf8df7122e16c473b8ccb0f5a257c7338ea718c2256477d8f091bd21b646cb8f551b5633cc31d86dd0a3a24947eb8fb718322a146ad4a9395ce300c6208d1914fa3b745db8a930c7636246798e7718fe1eb44af8e671f363f427c5cbdb1a6a3e2c6358fa117aa36f42cf8f0c98d72f6c7c58d19160e31ac5808f9298d7047429c8bdb1d823e847c4819103423c9c4698e871bda393c38189171b7234e42808be49f1f319c5ba8e9a94bb292c6fc8db11d723342580c70d1f3e2a445e54f21949e29547908f129c2334546de8e36985b2c1c61681431f3e3842616cdbb1b7a167c67b8d19176e3c346dd8dbd0b3e292c6fc8cf31b623d5479d8ad3000d38465488bca97f32fe446f8e109e1b37346fc8db09e3737346d88dbd1e352a4e5108223082a173c3a58f9f17962a4c54d8a9d1e1a2ffc5418c2c9f3f2c047cf4bc19b763f4c6d68bc11cb231046588d1917b634d47998f8b14ba2f6c69a8f8b1b763f4c6d68f331a322c1c6de859f1f1e31ac5ed8d351f16310468c8cb1176e3b7465d8cd3180628ec65e8d191f2614e467989dd00aa3d5458f8d791d3a001c65c8a9d14723a4c6e48ee5199603d47e888d51fa932ee5ed8df91b6237347d08bd498d738dc68a4a5d9d823e847c481911e4e36f44698e871c6e167c6fb8a5d122e1c0c68c85630a7206847428bcf17ca31ac6618c17180a332c65d8e6705423f5c6c48cf318fe3e5c5df8dd518b235d27ebc7bd1a353e3e4698e870e063e4c52e4f8b9a323e2c7c78ec09fab31645f34fd39d6e337c67b8a4b14aa3e846ef4bc19ef237b45e08f7b1f423c9a7e8ceb31d4e3f3e59f8bb09f9b29146038bf49f97078c4708d829e2b320478a4eaf9e323abc67b4b1998662c62757ceaf1496377a7e4cc351f912c1e5a78b069bcf1f9c65689c31bcd342629c8d089f93210c76d4fab9486301c1f78faa94ef11b453b4fab9f5636426f8cc8b1be13f1e0038e089cc33d5463f8e609f5f328475d4da78ffa3432788cc031b212c1e5838f111b4e39645158d8b14463ebc7b94aaf955e34427dac4c11f693f164f8891b1c8d3e6661d889b1dad2bde6798dac966b2aac59a4b07960e2c0c57b8f9914453f0e7b98a229f33369c7b98e591f313ede7db8bb69f833dcc5114fb59bc600346938d6b1aca06147da4fbf987a3b6a769cc471e8625e409f874b1da63cfa7decc0d194a39127ddcaab0b8e39927dccc851f0a35ac7cb4fb79af204fa7dac0251cf13db60858f6c9f67226c7d8c46d1dad3ebe7cc8ded1ef52dfe3748d6b1bca3d045bf8d849da73e0c7694fad9bda3e647bd4fab8e1a291467d88511acd3ea65fe8b411ba13e9e51f82611a392c065808b8109ee2ad46724a779a8a29dc76b4fa588da2ce27cfc3b5157637d47cf4fa397122bfc580c3b51f3f2a545e68dee9ed32e946ab8a851ed12b365668e1699c730d46714f7d862236247be4acd9c423b3a671c92519c52e1e11f82b31e8d2e3e23683ef1e8d3dbe66184ef1edd2e4e5c98b8f170e0ed454a8def15ff2ad455d8bfa95ef19741e18dbb16162bdc57f8bd115993bde6798d891c17382c70d8ef696132ef47674b0596ee38ca5cec7ad173938fe6628e3e9e2319741e18dbb1e222b345828b0914463dcc7cf8dbd0b3d36366de859e9ee73dcc5138d8c9e233c446d88df91b7a167a7cfccf71f3e29445258df9159a36c45808dcc9f3f3e7c5668a571bf236c47894f9f95f236cc79d4e2f9f4238bc57e8afb1f3d3e8657a8af31f3f3dcc5114d6d8b9e1d2c5e48d6c9f3b34645efc70d136a2f7a789cf1319ed3e6e3cd8e2918c23bf27cccded1bfd3e5e5078d7e9f2b28e44318a8c9f2728ec08e85391a893e4661b835f179d3e3e7c48e870e062f4a524c8691a6535f66b3839514713e3662b8f169f0b32147c24ce19a0e3772533cc0f1e853e2e68c86171482303c6008a8b18823e2c5db813f1d0e2c7c5338d790e06245c6a28d6d14721f2c4318f8d19c13e2e6208d190c2e290450e8c0114963e2c6a287491db6234c7438d7d122e29227c6ca9f1dc93e2e6008a4b0d2e01546be8e9d14913e266208f3c9d1330dc1af8e889f0b3e1478b4f879d8e3e161718ec29a8f351c7614ef79a9639a40518ef6949328e45e7894d14913e0e61b851d179d3e065738c6112b23c227bfcae505fe287a7becae5168e33e464380071afd2d1e2608a1e9adb28f468c8d451ace1f2c4148c07181e2a2c6b68a67168e33845628a8c9ef3292c6f68f789ce320a469c4f0b98263c2a5bfcb7916fe39c27abcb711ead3c9e7938dde9b37366c6ef4f7b99ee3c9c75b4f799b36337a7bbc3651b213d065b58b651c652d1e1b28d789e8b2dc41988d0c9ee31f5c7b84ea19a323a8448a809d1a8a3d145a380549e1f30cc7874ea1947630ec68c8ed705ee3a845e48f409bbf2f546ef8eb7161e3c627baced70dda3b627b9cf331b1934d67998d349ee30b2c6aa4f2d80123cb27b7ce011edb1f5c6aa4f6b9bca3b127b4c4fb1aa93d9e3e88f65955e3c1a7b1c2e919f5) (q (ReplayFast.packedGroup 6 0x2e9a695c72f1a5528862818a20976b19945da4ea9993a3aa25bccb7917263ea25a3cae5168d2c8e29c8b229ec730247b14a25882e3b727cec5a91f393db651f8f6c96230fbc5884f1194763c427a9c72f1ea533465128cd09bff37fc7bd4eaf9d5e3cda512ceb514492bfe57f8ea49f432f6c7d04d0b9a1631d26e0c63b1c5933ee3928cfa9de73bcc67b4e6995d62bb47344eb19d623f3c6e04d3b960e2d045a48d3a9f3f2c1c27b8f9f19ca16c46f78b431b55337e66f8ddf1bf22eea66fca4b1bf22eec66f4df199aa37c2583cb4d160d31de61f818118ed3ad66af8a4d14a63ad45788eac967b320459e4b1b987e3b625e5c9c31b192abe6088aae9c5705ec5d24bb596e22ed25d3c8c11ac6389c2c58ba718e934ae64d8b6f1e9d29b65368a6b1a553c965c98f2496ff2e4c5bf4ad79c562b5a6e1cb93157e370a6e0cb931b81374e6e98bca9d5b38ac7564d0f9726343a538cb9314e136165c98d8495032e4c5404b9597262e525fecb9317f92bbe5c98aee9b972e4c6e54eb197263ac275acb1b1d6937be6f78bca97eb290c5fa4b3198763b725bdcbcb1bde2dec6e98b31175d3d766218f5c975b2eb45608df9172238d25d6cbad171237e25c9cb4d172539465088e50944f24447194f9d94761c347888c3d1ace28347ce4ec18c163aea5f0cca517c137a66f28de89b4f2dc46d34dfb990e37ea60dc2571d9d2a7e54e8377153e306a72bce571cf9288664e8b6d1e9d2aa63e285d518e928b65d58a229ec71c947b14f079806364260dcd19181e050c76e8eeb1842306c0f58f07145a3442628cc511552216c08a8f069b1b322c7624e6f9d9636e27d1c67d1d892fa65e28b5d1cf9349636e81430c763b746108c1f1e0e2a146c84e2d83523d92585cecf07123b0a754c503191e39f270ac15916f92e4e5c98b071c2a3aa45c98b070b622cfc5488daa966b227c59a4f2799121a1c5a24db5993a1bcc5f08de98dce39f270fce1f1bd233146da4d3597b634d2744ccf71c2236b475b4f259e4a3ac26a7ca5514a61ef47c18c1718063a246a74f7995ca2b8c7558f791bda3c9a5e5c3b517952c6e4ff8e2b969e38ac58d8b0b078636ec7168d2516363e8c5f44d25963639bc6924e2d9b1a38b2585cfa30b6239bc5858eb09f472e447d14a25944a28845138ec09c1f3a9455a8abb1c1d3a9654a8bcd179637bc1da4bcb95222d345e58b069a9b2a4c6dd8d1917b634d46a68ea51d463a946a68a931b76337c6d68e111b762f6c69a8d6d19be2f6c7998efd1966297c5738af315f22cb46dd8dbd0b3e36b451d8c031a32397468a8df91d3e37b45dd8e591b72319464283651cce31844ac8f811c863bec77c86d9163a35fc7048b4518fa13e45bc8b971d362d945404efd97b63ccc66f8dad14be2b9c6dd8dbd0b3e28ec6018e5d1a2a33cc74f8ded1cb236e41b28e6718c2256477e4d6d9ada36ec6de859f19be36b46fc8f9717753a8e7608fa11d46337c6de8dad0b3e384466f8dad1bf23e5c5dd4a2b9456362c7e14d6d986e36f42cf8cdf1b5a28ec6018c0f1a3234546fc8ded1b6236e46e68bd51516185c6b68a3912be1eb46be8d791aa62ffc4ee837f1aee351454687cb158a2a1a6becc370c2e35b45458a3b1afa299c4ee4d7d9476300c6be4efd9dfa3d52752cd4d1a322f6c69a8a931b76292c29c811d1d4a35345ed8d35180634647c98a3b13ba35e46dd870d1f3e292c5838df717b63e826fbcf271bda36e436e8bca9d4b3b047d081a11e4e377c6de8e371bda36b42cf8db91bf22eec7cb87bd14023a9420a85cf1bee36847278e3b179223842668ac91ce22a3a752cf8317ca305c744867b17923a942808d389f2f32146798d8904ca3e5c5df8d6b1f1935365ed8d35152636ec68c8d4d1dce35345498dbb19be36b47088dbb1b7a167c66f8bdb1a6a28ec6018b071f722f6c7d04fb99f7230dc7258f790c2e37e472c8bbb154e321468c843d1baa341c5dc4aa7954e185c5458c371476300c6078cbd1a323dbc386822319f635146b38a3901561f2c4318d11158a2a7c7724f6f8c2e2a2c61b8a3b1806303c68c8e151f3e3dbc5458c0f1e8627727b7cf6f1a8a1f5c3e58e01179632e454f8ea91a8206144558e9d1cda332c51c4aa79af22ffc4ee874b1aee359c51c80ab0c2e29046078c0115162a845538ab51e862a1c3a581c91a863e546a94e4b9b7a167c5ea8dcd1bf236c2773cec11f42337c6de8dad0b3e3a8c7dc8e109d4736f42cf85631d462f5430b8c011a923e4474e80549d4737346fc8db09dcb2a347728ea306fd2ee67cb83891f093ee666f8dad1bf23ee45dd4e579d76149a6a6ccbd1a322f6c69a8a931b76292c29c811d1a9a2f6c69a8b071a323e4c3868f9f15222f2a6a6cec11f4206847938ddf1b7a38dc6d6859f1bf22eec7dc8c370f7a28046a684150b9e37dc72b8e4f1c762f245dc89b91a7215cc7734d4d97ca3e0c60b8fd70cf63534725872701ed392e5e48ea5007a392c6848d3907ae29fc2b9849d03ae2b2c5474fb999e636241328fb8952736ec5498dbb1e1a36ec7e98dad178230b47084f0d9c9236f42cf8b0d1e1a357c5ed8f331b7636f42cf8a5c95272a4c6dd8f8b19ee3c246dd8cf71e3633dc6dd8b071f5a3adc6de8e591b7236b42cf8b0d161e3c3278dcf1b1ef6292c7908d1919ba234c09f8e870e06) (ReplayFast.packedGroup 6 0x3bf46cc4bed9afa2fb276cce9f1db13b5e74f8ed6978735f45e14d1b9cba346a694cf971a512f9677e8be494733bf451c4a799afa29e26c1cf811b0539ee7c08e7a9cbf3e0472f4a759f0229d258ecb1d1b5139966c58e64974b362c5d24a7b9f2e29ea6b3cf331acd390e72183f09cd73e047354d579b16355a589cd8b1625388e7998e229d0b3ccc7424d559e6635526a8cb1d1aa12c567998b149c2b3a7c5678e1494b73c4c52d4de992362b8464686f31bd129665e68a591ba5295e5a78bcd16ca2db47234d859c1e2f345b382851b09370e5c18a2b1b863f4452b83c3189a3d2a699cd8b174a2b1c6994e0798fa308460f8e0695631ae47604fab9f562e0a72cce5914552b3e5e68acf0f62374a7bace9f1ee92dee5e68b8319b6374c5bd8ab119d137b630b8b831476303c7bb4a2b94562d3c6f68dfe99f73ccc5c18a41181e2a2c67d87251a322afc6a24a57956a2aec78e4f13969e294452b8f12970b2e145c68f2499f72e0c51d8999180e33ea7a4cf33170634645218c0f1ae634d47a48d91184638e277ccf3302f63472630cae718c23be2737cb831cde3aaa7e6cfcd17052e065c08ce69aef2e0c6078a8b148238e25ffcbcd14b2374a6cdca8b1b3536ce5a78db29aa72d3c57a8af31c99352e3e28d4a98c72d3c5748c6315ea39326bccc9b1ce935f61b68b829b1721a45c14f97928e2e0a63ec29917052c763c38b829c8711445c14f8181a62e0a74fc9b5170539763348b8295f3050c5c14efd84462e0a799c70d170535b65748aeb1b493a8e5a78ad3000e3d5275bcb4f1d6d35ee30f8b529b0f379400386e91936361c12b8e449d6b2d3c75a80071af52e265a78c8d112a344c7628add1c9a1ba25c8cde51f093dde545870d1a8a1f2c5508d109817302c51d8f76990f321c5a24e2b955638aa627cc390ec2313a7b4c8690e1a0cd47b44e3595ce3bea55ecb4f1e8d33de5a78c3f19ee29bc55e4ac198a62ba46ac4c53969e33e46298baf95b62b745d44ead99e638441f78f0e95e329946e94dc79b7a167c7684ce5970a2e346738ce494932a845244eaf9b7a167a5c5cdd3179a33a25c0cb81171633a254acb710cca3432752cc471c712fee5fd8ea49e4b3c947524b7b952a2dea5d6cbad1d492b3e54a8ace965f2cbc7524f51952a3d42674ca9519d133966728ea496532a545944f1d9e3a3a92614c07b1851361e2db8ece983731fc60d4c4f989e361a67bcc3f1dc1312e2f28ab198962ac25e3cf0b1912283c7138bc69c6331947184cc7898234b2769cb8314863c1c7968a9f1cce3ac41e14a1d9806303c50e8e5b110234645218ed294e72b7c56e82449df3256477c4a6b94d629cc6a24be79a0e10f45f34cc580d63aea537ca6f1dc138fe647812f1cf929be5378ed89ac333d45114d179a2e358471f8cc50992331a75bceb719ee3e847574d3d84ae34f25abcb571b392e5651f82611c81396e5c189b51cb536de5ba86e1142a070c6db8e63172a23e46e34ddf9706050c76d4ed19b5a2e0c0a18ed0968736f475b859f1b5a3b466fc8ed09f9f2e0c0a18c431db52fee040816317f53266641810d1ce93aa67548651025e326275acafd15f6314a79bcadf15b638ca7bdcc851f0a0e247674dc7994211a46e34a2d95fa2bec5164f0f970626d47874fb1986607847d84b939bca001c7674d0580d634127d4cc8516a633fc5994ebd9d7a23025e3ce7d173e2f1a65fc2851c393c562f78f149d171e047454ae1991a2cca785cc8916a538fe6b08d171c7d2c1e1a28d0c9ef309b421f8a64969b2d347bc4fb5969a3ed26a6cb4d1a993c865a68f209a9f2d346a74fd19fa22c1a744cb4d1d1138465a68e1095272d345494fc5969a3f125cccb4d17312b4e5a68ad29d673acc5834e8d969a3a326f5cb4d1bd53a9e7538b069b7b2d346de4e79969a39e2723cb4d1c8d2d565a68b549d1f2d347474d21969a34826d5cdab160d314e5a68c529c9b2d347264ded969a37b2722cb2b1c89361e4478d869e33253c75d4faf96ee182c7d74e6d9cda30ec76e4eaf9f823aba6cecc671b39351e68c87ab0712351c5324ec196ea32747604e21850a2d4c7108a649b3b1b646ce8e2f95d22bb47224c978456325a712cb4d17321b647124d0596ea32946ee4d6f969a35ba55ec3ef16a12ade7368f3c9bdf2bf45d58a229beb0acc6674fc38cca2b947954d6f95ea2bcc6b74dfb8a6e37ea598ce6d16612afe3e58aa11a213ac655f8eb094b32a5455d8ab514b13cc671c8b8299a33ae46af8e4919a23f0c7984ced97b2357c7d04ad5949a294c5a84f299e522c1a56bcb4d1b793bce69a8ef315ae2b545d58cec96072bec5798b031b6736cc7794a49954629245c14b519e263e845ea8dcd1f832bf457d8fc095732ae45598b8516a233a27a3cf131f863e847a34f9f9bf20b9c2ba8d0715b236b45dd8b3d19e539b60a18b829c3f20445da4dd59baa387c2498e6c97072a545488ab515762e0c7cf4fc395fa2bec7e14b8397022e0c6fa8dee9e4b3c9455b8abd17f530263b58c091c0d2d2e5a48b4b087e2ff45b7816314c93d9e5db8cf29d1735cc6458e8a9cc3095c7304bdd995a30145ee4cef995233546774ea194763a82626cc4d03523d9a7b1ca3d1ec53d866458f609c2734147094a5b94b63c647174b2b95da2cac7854b6996d22b8465f4ba78576))) (q (ReplayFast.packedGroup 6 0x37726e5cd531e6e38bc6e54ddd9de605ec51f8d671a3a37727bdce051a0e3dec6b94b6d9796292a527c95d16a1388e2b18e229893309c6244cd1949e3342510ca21191a32745b68b3d1d8a33240b38eba9443323464e8b6d1cfa395c51086e70b763daa5c2cc9d16ea182c2578e56999b1ec47dd4ddd8c2e2d42782cb6d068a37946838d6b05ce29945838d8519423c146ee8cb91999345668a8dac94ab29545c283c31b7636f252ac59f1bf129365268dbd0b3d29365298df91b61294e5298a4d1e8d3c867908eb1078636ec6de4f218b3e37e25edcbdb169e383c7904ce1990200941328ce11f0d39861328e6097371c943cf8b50949f30a47a34cc5994a331275ecb6d194a01ac75e8da6999315d46648e0295ab3ae45f58ad5149e384c6148f4701d62e6a70fcef31c3e3a2a525ceb919da357c7248a4b1f823732527ca4f14aa3d1a6c1cd8308ba39ea745ce8b1de53b1e3558c9919061a646368d4a964f06447754f538dd2341c6b58f5305ce2c9a5afcec516be3b1a74cceb71a5e23440038e991d2e37947488cf90db22e345968dbd0b3e297c68c8eab169a0bfc50f8a631e562b7419c853f16d22bbc7c78ae916aa36847688c65190a19f47618e451f8a374429b8d93192e37ca6d0c4e918fe37da5abcb5916ad37de5078e73000e3a54697819d0d562c5c7348aee94cf3abc75c4a879b7a167c6fc8db11d712a365f58a8d1bf2167c6de8dbb1d620f0a546cdb11d713c96642890d1f0d3abe7578db09ac336cc69a4ddb9ada34825fcc9c31796376c5fc4be797ce3b126c3cf4116a92dfe5968d8716fd36b66d68eb69d5f3abc6fc4f51939a3d446e94e4389c20fe45fe4fcb8d523f2a666ccc3199a16ac7214c07980e3642624cc491ea538d63cd8e34964f36145324dd196b23742633cc6716ea2c9a57dcae11f521ba457ecd0705ce2d2a701c82b0a4e39f473a87af1c052b3612b85ef15993bce7798afd15f6358258acb151f9a2d42779cef315ea2bcc6b04e859ace3a1451f85631a312afe64e8c671e4e001c6f286d919122cb44f88811167a2f1c72286f318c537fe2798b2f17492b1e64e8d9c9e97300c62283f71ced31362cf8f139bf236c255bcc3b156d3aa600281f1193a140c5b68ea91bb9353e20d8b711a1a29942d589a31ea62ff25e3c61f178d3f2e51d88ed1acd36de3578c249e33329478c4ed382c602045fe4b398f3e2ce27bbcd19181e38441f78f769b1738147784d9b988e38dc7078d9a9bd3327c6f44fb199a23bcc51f817b1df2359c30b8f469707310431d8c7c9ddb09b47614eb195223ac2737c1fd158528ae7378a2a9b67383c6d94a3795f228dc7764f779eee2e0a74fce9f1f61302e6058b829c57362c7154f5d95f23d727b4cf69170533de74f8cf69d5b383c7564dc79c1e371a72cced31cb13a967528b8294df3a7c5374f3d95f23cf27d2cf331f492c6e74f8b1a979b2f347078db6972b3ccc5ca4edd95f23b72625cc4b170530a66148b8297a73ccc5e94f8395f23b7263ecaf91db93b467078ed09697383c5a54cdf9c1e2d3c66f4b199d3e2c62581cb4f160538965a78e249ecf2be47078f669b9f373c72c4a6d94da2e0a6e0cdc11705302663e8c089adf2d3c6b74f9f969e383c7cf4ad5969e2b525a8cb4f16a13d1e5a78f4698ef3a7c63b4df59d3e37d2557caaf170533465a78cd09e0f3c1c5c14d259a4a2e0a7b2cf65170539467288b829f77362c7dd4c5198a22e0a7ebcaf91eb92d365a78e0f16993d8e7b18b829f6b2d3c5e68fb49a9b383c5a78d4c9cbb39747eb4a9f953e2e0a61bcb830a3a30dc11186691f06305c7eb4f819f023f2a7e4caf91f913bf672e8efd169e353a586ce0f169e2c32512caf9144938b67168b8294ef3a7c7998a769c23383c7084f9d9f3a2e0a671caf919c53f165e68b4f1f892cd66c58b34970f2d3c5c34e399c722e0a7dfcaf91f7d3d7e57c8f5e9eb32be47ac4b799c1e2de277bce0f1ded2fd65fa8b829f233bf47c84b7f9c1e2dfa5c7cb4f171d3ece74f8fb29f273ccc7c94fa79e663e9a7b8cf331ee13db67998f6c9e6b2d3c79a4f119e222e0a7ccce9f1f312f7e5ef8b829f132be47c44d8f9d3e363a720cf331c8136fe6df8b8297432e845c14ecb9d962e0a5cecefd17393d465e68f5097332d3c5cc4d399e6634e2667ce9f199d2ce67998b3896232c445c14d959b2a2e0a6cfcd9f17052b4e5a78ad29b5f2be46d74b9b9dfa2e6a591cb2317052df674f8b7c998333045c14f3f95f23cfa674cbcd19d12ede57c8bb69d1b2d3c7464deb969e37aa6c8cd9117053cb67968b829e5f3cbc5c14e679cce3962755ceab145537e67078df89a1f383c6874a719c1e2f345384a819c1e2f345404bfd979a383c5fe4e79979a2d3c73c4e47979a2d3c7234b55979a2d3c5aa4e8f969e2f347474aef9c1e2bba690cb4f1a4138067008e589b7336e45154dcb9c1e372a726cb4f1c9937365a78dcc9d732d3c75c4f3b969e3cea791cb4f1e4533ce7078cf296532f345944e779dfa39da69fcd3f170534466888b8297bb3bf45ee4f3994563ce45c14d159c1e34526d4cf331c8134767998d1c9cff2be473f4e819d3e3a025e7cefd179d3bae57c8eea9dd32be47744d819d3e3602771ce9f1dc53b8674f8ee09dbf3a7c76f4d459e6635127cbcaf91db93b6e57c8eda9b33) (q (ReplayFast.packedGroup 6 0x3d9e7b38dac9b9f3ac46e74e899b762d3c7078e889c2336ec7088dac944f289c5a78e0f15253df67be8dac9def3bdc6d64e67944e399a755cdbb1d5533d65268cf49b7b36ec6de4bbb97763ada5e8cdbb17a138065138e009b7336ec6dc4bdb97b629347094cf399e636b279cca271e7136266c48dac9f9b3f347d38b5099bf36ec75b8dbd0b3e37e45dd4ae99a9a2ba466f861f0b6e2bfa66fcdbb1912334c6de859f1c5e337c7d88a4b1c06322433e8ec51bca001c5a24e039b7204546dd8db918ca380c57d8bfe949736ec7d88a9d152e334c6448a8d1b7a167c7178db31a6a292c64d8dbb144e29345ed8c891a7a36f42cf8e2f165a2fe46ed8ab91cce3c446028e131c8a37e46d84c9b9b72326c6448e2f18ca2cb46c58ef09c0732247178b2d1b162d1264dcc65191238bc5968b4915c23ea43748bfd19362ddc6e54d8b952e001c36c8d8b1ac62d5452b8b6714c939166dd8dad1b7a167c6798f910c2e3a5a7d8ccd31f6232247228c8918ca38bc5968b3f193a380c6e58a5717fd39165ff8b4515f63b740034ab198ca32247178b2d193a2dd46e58e029f6336ec6698dbd0b3e3ec45588e451e2636ec69d8db91e162bfc6dd8c65191238bc5968c9b1c06372c5b98b771c8e3b347558ae1190e379455c86e7179228aa558cdbb149a2f6c5138fb119a6322469e8c65151a36f42cf8e2f1b662cb469a8a4b156228fc7e58ab91c9e399c6fc8f631b623be455e4a2b94562b52701c6e915c2380a785cdbb19122cb47858fa9000e1b645078b551bca389c5638f6118ea3aac55c8ccb1d962b52722cc89165a39145c48ae516c23c2a7d8cfb11fa231946448e2f19a62cb45a280070db238146f28ae11d8a34ec5aa8abf1ef53ec66dd8cd3191236f42cf8e2f14962ac469d8fd11bf236c47d88f2705da001c36c8a0f1c4e31d2574cae91a9a187c2db8afe95d335346dd8b2d1b7a167c6448e2f19be31945748fb5112a246c0ed8db91b163bc27daca271b762ba454b8c891c5e2cb47da8dbb191234f45748b2d1e5e289c5748a97191238bc65b8b2d17f2376c7338e511a3238ec6448d130cfa11dc5c98ec49e5f36e47978ae516c23bc2797cdbb1b7a167c6448e2f1b6634d47978e2d035209846188e5e9e5f36ec5138a4d17b62a346de859f191238bc6d98d3518ca32dc5968d191c76393c7338c5110b6302c7978e13150a2a245568da919863bc400386d91ac6372c6868c9b17153ed67558e511cce327c7668ef09c532e640ba86d91c512d366dd867d1a323aac5a684771f69362e5138a97000e1b646c38b55164a2e346e58dd3193e31447334ecd98ca001c76686d89cbf397c6658e7d1b1600126edcc65193e15e473e86e70a4e3b366f28dcb15c23b32574cae91bb6295448d89f1176236aa52acae519122cb45b08ef09bb7376c48d89f1176236aa6edcdbb149a2f6c6ed8db9151a36f42cf8c891c5e36cc69a8c65161a2cb469e8ab114aa384c6318dbb144e36e41308a3f18ca37947498ec518ae393c733893b1cd628cc6aa4c63800e3bc2574cae9123627c46314ae9951a32245258e451de236ec5268bdb1b723aac00386d9141e37947138ae11ec22ae45158e1315d23ac45a08c9d18ea39d466587af1b0613346e74ae9976236aa631cbb11b5539165258c890cfa3b146f280071de12f265138ccb01ea2f227bdcb41193a2a045b98dca949736ec5268bdb191234f47558d7318ca2a346de859f1c5e2c346d98b2d1a6a292c6448d3d165a3dec0028ef118ca001c36c8de518b63d045708bcb16aa31d464e857918c63912525cdb914aa2e547094d87800e361c36c4ab99b7636f42cf8ab914952e265728c65191219f47628b8915d22dfa5b0cc65000e1b645638de51e822b845aa4bc99cfa327c7334a55944e302c7658fcd1cce393c5ec4ab19b76289c5268bdb191234f46ed8db9151a36f42cf8e2f1b6634d46328cb7165a346471d8e4f1cce302c7098563156231946448b2d1bca3c0457083891d9e1b645638edd16aa0cd47a08a471aa92ac60038ef0958f2dd45634e4f993e317c71f8e450a4d376e6448e2f196e2fe471d8ddb17f222546f28ae11de21b647278ab11c8e3ec452a8db09bb7001c7784dd1956237425fcc89518ca32245968bcb0ca2270c3748de51bb22fe440e8ddb1e6e2dd45e48b7716ea2d944e18327123a391c5fe8493030a2d845b18bcb06d62cec58b86991dea31ca5e4c6e9179606146754e3b9b7636f42cf8f35157337e46d84b8d96522e3455c8ce69813289c66586510af230245ec4e4f800e1b645588edc992f327c71f4c759cfa31d464d8c9d17fa155c5aa4df39a9a187c2db8afe9dbb358c5aa8b6716ca29945ff4bf597ea307c76e4c099812399a766cb6516a9353655a8abb1e392e1635c8b849e6b36ec5138dbd0b3e36cc6a68f34949b36ec5264bdb97b636ee6dd8a279d620f0a638c2e71c0a349c2ba8b2d168a31c45318a271d99374664e8e038db2322460d8f0b1c05340657282ff1a02287a584cb710ffa2c227e2c09d1a312df672d8a4f16f92bbe2368e9096d3389c0064e9187de2d4274bc53916a1375646a83b70a6e375261bcbd3140230dc5a84fcb91da1aa47e58e851c2539ee66d8f57159d3dae0f08ee294a73ae45f58a531de628fc4848b3919a138be5cc86d9168937765298eb917d6) (ReplayFast.packedGroup 6 0x3aac6468a8d1b7a167c5e8898f0dd2149c7628e7d18ae04bc6fc8e671b62302c7794eb997b63ae47558b75193a32346de859f0dd237947bb8b991d761b9c6e98db3197239f473a8d3519961ebc19a8dcf099a29d275ccb3d1d5a3c846d84f9d9bf22a1c6d88ef31d5a2cf43748de51a0e2e6437382e7171e3e7459e8d0705ce37943738dbd0b3e37e46d88eab1eae374c6758aa90af212bc3288e671fa23ae43d88e151bea357c7918f631a693e766dc8f9d17b63a1419a88291ba6369c7594ce9965232347598bff095e34ac6748ab319ce04346858cbe945b2a346de859f147e28b46b04fa5947e3e945a88fab07de388c5ed4d799de609845ca8a3f1f4a2f6c7d58b5099333aac6468c65167a1ba41b58de51c361b9c64c8e470f8a3b1c6bc4c99973232745ba8c991b96324c5fe4f9d9b722f647ce4ead9b7a345471b859f1de633cc7568e9f16a12f465ba8dbd0b3e2e646628db31cce302c69a4bd9992e302c7334d799af22ff27bbcb750dd2327475d8d0705ce2c1c30c8f529caf2dd464e8c8f0ca21ae472b4f9d9d563e7451d8f7717b132266448bd114a23abc7e04c89991235325a5cc1b1b42001c36c8d631695395e3058e569913322430f85b715fd32266448ae91dd6334c5638a8315362a7431d84951b72352c6ef8d73168a001c6b18a9517fd2a0e5638ae91dd6334c5468c8919622a0c5638ae91dd6334c5468dbd0b3e352c55c8c41152e29ac6698dbd0b3e32246a58ab9152e31046e88df91b623d7c6578e0d0af212bc7338eb317ba3342706ce0d1f922f6c7968e67193e39f469b800494d735cc7c48a6b17b615e472c4a839b72105c69d8a831d6e32246808cb7190d34066de859f1bf236c46dc8ab915aa3f445a28d01000e3a4c62a4eb79ae63adc60d80070db2283c7138c7519963e0c55c82ed025e3f447338f39081624ec2568bdb14ea381c73f4a839a323aac75b8cb718353c1e6658579147230147334ddf951a36f42cf8e2f1572310453e8cb1176e3e246ef8bdb195e300c7838a83148234fc5ea8c1315f23bdc1b08c1a9f073b2c7c48bda996f001c6b18a9517fd2a5e6208dbd0b3e34647558f891ba229ac5ed8ccb095e300c6fc8a391cee3acc6d88dcd80f62d42563cae91dd6334c6de859f191238bc6d98d35158e2ba45468dbd0b3e32247178db31a6a3bac6698b0d1b9a2a5c54d8a9d092a32dc6fc8db11f062ae46048b55183e35cc51f8c89165a32cc7e48bdb1e5a301c7338b51193e393c5eb8d1d1c7e2f1c5908cc30a4e2ff47a78b8296ab32246c48cf31c1a3b3c35580071ac62d545b38af0996f32247178cb71a323aac5138651183d37365748a8d1b7a167c6448e2f1b6634d47758cd3165a37346118ab90ca23d9c6de859f1a6a308c55c865119a637446d58f31186a34946794f319b7a167c6fc8db11bae34d451f8a7d1db632bc7068fc917b63d245a88a8b1e613d9e6b98f671836001c36c8a0f18b6389c73e8c7518f23d026e6cae91b7a167c6448e2f1dd6334c65b8d191d56289c5db8dd10ca236ac6928f66958f36e420b863b1a7637e46d88ac7147e09846b38d1d16a237345a286170e4a392400386d9141e3f4471382ed18e92b1e6de859f191238bc7758cd3165a34647558bb71ece362460d80070db22b1c6b18edd1bee2d2c5ff4b83971a374a7c1cdbd0b3e28fc6fc8db11ebe3e0c5ed8a3117063ccc6a44b839d2e351260fcdbd0b3e2edc7758495152e334c7b38e0d18361aac44680071ac62d54578cb65171a2bc2535cbb71bbe32bc7064c23947e29f46de859f188237e46d88e3918462a2c5a88539179e3ccc5354d259c1a1aac5d84eeb951a32247758d25183e352c55c8c411f2d34966dc8d2517b62e0c55c8c870db2283c6978bf11c4e23445938d191b8239440d48c211862399c51b812f18be39ac5e28be91b46330c2058f291ae6345c3588e3c9f070ddc7834eeb983e2a347758f831b7239547c18db9151a307c7758c89165a353c6448dbd0b3e31047658daf17b628dc4218a351a76360c5ce8d8919960e2c4af8e671d9e373c7e88c9f0db233f417f8dfd17f9353e55c8c87000e1b645638d631b5634ec5d88d4f17fe1cfc5244e559ae62fd65fa8b2717b53e0e60f8d4b157231047c14dd1967e37426a5cc89190e0c443288007141e2fc45604eeb9b7a167c6448b2d1a323aac6718f711572321c0038a0f158e39cc7138dab1b1233cc7758bb1195e1f146a58e691caa31b462981dd17d13dc66208c7c983f2a346de859f191238bc6d98d351dd63e5c6108c1f1ee236445ed8191146234646b98a3f1eca28346aa4f71951a36f42cf8c891c5e36cc69a8f97183e3bac7b88dbd0b3e32247cb8c41157230d47758caf165a19446c48e0d1d9e2d5c2ea8bb11b553dc66dc8f71147e2e841308e989ee33e5c61a8eeb191236f42cf8d19032207ac3a48bdb1b1228ec7678f711b7e35540038e011512330c19a8d631e9a2ffa6c8ca3b153e364274ccbdb14623552706cc891b1233cc76780070db2283c74a8e731c4e39a463a8e4d15ba383267fcf6119fe321a56acecb12be2b5270fca4d1c3d36ee6dd8e9894cf36ec5334a879b762a1a757cdbb1d5e3cea779ca4d1de53dde6dd8f771b593ab66d68dbb1d593ade75b8dbb1b8d3b467688eb695f336ec7078af9169e2d0a56bcdbb15ad)))) (q (q (ReplayFast.packedGroup 6 0x29144428a950cca2f6c5a882e71cfe28c47408d27163a3cac7004f979b7a3e746448d151c6e30ec7cb4caf9b7a3e746448a7d1b3628b471c4f07951a2b0472b8dbd0b3e37e46d88f9d1912345471b8c3b1b362ae45278ed716623cfc65a8d4d19a63c1c6578dbd0b3e3b2c5ed8fc9146a33cc5ce8be51906399c6658c9e9e0f36e46578cd31b7a167c53e8f07175a2f6c7e48a3519e62f3c6418c051cce327e64f8e7d0dce00142938e9514d229ca560ca8d1b7a3e746448d151c6e2b0472b8dbd1f3a322453e8d9b148638e2560cab717b5323e6478ac11ab21b9c6e24e57952235345468f9d1b7a322468a8e370b3e37e46d88fbf15723a845818eab1876395c6478db91cda28946698f3f1f8a3dd47e882ff05da2ecc6e98d2b152a2e9c57f4e57951a3e746de8c891a2a38dc2cf8df91b623a845818eab09822b9468c8dbd0b3e37e46d88cb11f7e2ae418886511cae36ac7688bb115522da450f4fbf98763efc5278fc51dad3a8668c8c3b1e7a2bbc7508bda975b290c71c4f9d951a32247ce8cdf175a3b846a68dbd1a2a38dc66d8c8d1b7e3c02770cbad151a36f46448d151c6e337c7ce8cdb1b362c0c5168dbd0b3e37e46d88aef1a3a3b8476f8db9185e30cc65a8cf315322bbc7708c1d1dbe333c7d28b51162200546884a9984ca3e1c3748a9906d52b164088dd91ec136fe6de859f1bf236c45a78ab9102237625a7cc3d149e3b82780cf010112336c5a78bfe9533386c59d8a739cd229cc7264d11822234425d6cdbd1912345471b8cdf1f3a336c2cf8d1916322eb46de8d151c6e323454c8cdb1a3236f42cf8df91b622bbc6678edf16a2245451e8d4495332a645814bad975a36c46798c8115322c0c5778ccf1dc23b7c5a88111020a28f45888f1d158a36fa689ce83102237666f28d6b1bb220740068bae9533336c68c8b191b7a167c6fc8cf31b6209945be8ab91d0620446f28d6b1bb220740068bae95c32aac39f8ba4969f2aac6698895174a1cfc6dc4f9d99be3e745a78d4d17662b825a7cbb31f3a32246a68dbd1a2a38dc5a78f211b612d3e66f8b4f123627c46754b4f9d56346466f8dbd0b3e2d3c66f8a99191a3aac5728d191a2619f4260853f1a592a666dc8eab1a322a646b38ab910223d843748de51ad62e64373800d170e325c7bf8e6718a23f4254cccdf1a3236f42cf8f0f19e62a6464c4b4f9ba62a5417385751a0e3d845a78ab91ace3c3a5a7cb4f1c1e2cf457b8ad899df35943a28cee9f2330cc6ca8f6b9ed62d42780cdbd0b3e37e46d88c8d1ec23c047628b3d157232bc33e8cf3187a293c6dc8ecb17b60d7c7c88c17180236d468d4d8f9b7a167c6fc8db11ec23b1459e8ab90cfa33cc6dc8ecb17b6293c6c78f9103c23c7a527c881149d3c7e6008b50975f2ebc78f8d2095c32b8448d89f119d52b866448ae1154236c46de859f1bf12a866548dbd1912345471b8d9b154232346b38ab910223d843748de5173220743738b8715a23ab2550caa11b7a167c7878cf319aa32341328b3d0dd20dac6f28b99103a1b9c6c08cad1cb638546c78b51196a04445228d951c162abc7338c6d1fa21bcc73e4d819572204464b8e671b2a2d4444d8d8115a22a447e84aa19542374a570cae11e4236c2570cd7315c2341c1738ea915c235ac0068d7315ca2a346de8d151c6e2a8c5528ccd1d5a0bfc7958a1f14c6380433e8811194e227c6a88db9157223847658bda9d532a546e94db583c22d42570ca8d1b7a167c6b98c8d1a2a38dc59e8ae11ec23b146798ab90cfa30cc6dc8ecb15aa2f6c756835f173a399c6da8cea954336f42cf8c891a2a38dc7878cf3167a341c1738aa116ce2d945324aa19b7a167c6448d151c6e3c3c6798b3d1bae2a8459e8de50dce0dac70d8d070dd22a347548e1f192e391c6248ec717f92a8655c8e5b16a22a845488a451b2a30a47828ceb1fa237a47334ead95223f42568c2ed15a130466b38f5b1571359e72d8a4e9f3b35345818dbd1912345471b8cdf0b3e3e7468c8a2d1ace37e46d88d1d1b7222546de8cdf1912345471b8c111b7a167c6fc8db11ae634647568cc302f6242408581cf1c023b046748bff19e62dc46f88cc09acf337c6b3891b13e233aa6b3ca8d19be3e7468c8a2d1b7a322468a8e370b3e359c6de859f171e37e46d84b8f951a337c7ce8d19145a36f46448d151c6e3bcc5c78eac9acf36e46b38df91b61359e68c8cdf1b7a167c77982611ace098458a8bdb1d0a3be47484d679ba6359c6b98b711a3232cc59e8f9f1ea616ac6864d6799e63a7c6b38b509a3b098468e82611acd347668e8b509d832cfc76086e914422ffa581ca8d1b7a167c69a8db3160637ba6b3c3ef1acd30466088ea4971f35cc68c8cdf1b7a167c0bd810b039e374c7008b711eae37c47cf8cc195723a7c2d48cc116a13ab66de859f1d5a2cf43748b99171e359a756ccf31d3e2d441f78d669f3b2a346de8c891a2a38dc2cf8f9d1d5a22546dc8d791bf236c2756ca8d1b7a345471b859f1bf236c47798ead1f4a330c0bd810b1c023c5452c4f9d95222a346de8c890b3e3e745c68df91b623ab464c891b13e233aa7cecf9d123627c46754f9d9d562a346de8c891a2a38dc2cf8f9d151a36f46448d151c6e3ae47558b75193a2cfc6468ec1170a182c72b8ce119923f4470a8ab89d7336e475c8db9193a) (q (ReplayFast.packedGroup 6 0x2ec44868f5b1c223d2c6bb8b509eb72ae44088dd91d0534c65ed8c45157220446988dd91eb62d945af8bc29a7b2ffc0b1808115fd3eee6de859f1bf236c466b8c851f761ba436c8d3d190a335c7dd86e919b638445d28fa91b723e8c5814d3d9ea2309c7538d3d1f4636e456a8ab91d060e246bf4d3d951a36f42cf8df91b622c0c69e8dbd0b3e37e46d88cd7145a2c0c0128b41165a32146328a53004a2d045968c8518ca37745b68e290dd237945b98fc717f9294e7a88c271d4e294c4848b391c4a2f2c5a886e913323b4c5b98b7a9a7b2e546dc4fa3804a3e8a7ddcb4119b6390c7698bff1fa22a8c7dd4fa999b62aac0bd8aa31cc9335e66b8db91d7e3ea466b8db91d7e2a346de859f1bf236c46dc8b95160634f46798c39068a2ffa61cce11187234f45968c8518ca2a3467f8b0b15722cac76583f717b60d7c5ce8d991f7a399a7d4cdab17fe3ea45d84d2f990a321c4088007141e34bc67c8bf1175d2e565ca8fcd17b53afe708873f130a292266bcc8519ae3afc33e8bff0a8e112c7628de51a0e001c1738ecf0f56387275fccd716063afc5468dbd0b3e37e46d88b9119e62fb47c98c3717b53afe5ff8547165a31946eb8b0b1f523afc7a08e46986f30dc5e98e9699af36f42cf8df91b62335c6d58bb11e4a37940038ef099af00945a08c851c5e2cb46328b0b17da377433e8ec5194337940038b5317fa2dce5b98ca11b952fb60128b6d1bca001c7784bc39c8e2852622ce11130a36f42cf8c4507ee2f0c5f68cd718563664655835f1cc233ca79bcf371b9639345cb8d6d11863c0a52dcb0314b63aac55c8a611e6935a65d88daa9d0b3b545468dbd0b3e37e46d88eab1a2a38dc5968b4116ea3a1476a8dbd1a2a38dc6b48eab004a2dd45a08cdb0b3e37e46d88a5b165a32146328e111c762cfc5d84e3b9c5238ec5e589c30dd20dac6f28d071c863ebc79b8dcb198a386c40e8ea7150239346368e67173e2e8c5758d6d1a0627446278cf29d0b36e47428eab16ea336c5468dbd0b3e37e46d88b2d190a38444c28f6916062b946988ab9188a0fdc5f68c2b186236747aa8e111e9635dc5a84f5597b636641af8f5519e53a166138f511d4e3a146138f511d4e3aac5ba8e111b9a2d047558b2d190a36f42cf8f93157238946d98f731816399c62f8ca518ca2bb460a8d05068a29627b9cf7314462b7c56d8f8f1f3a29626e6cb0315ca34c455c8f4b1b9a2b02742cbdb1d0a2c0c5728a59068a3b4c7ce86650aea36dc7c74e8590522e6c7424d31990a31944088d311bb23d6a7b4cf691c2129865308bd316a13e4e7c98ded16a1309e59f8bb09ad33aac305802516ea2d0464284c115ca19f476286e91ad2309c7218faf198a2cdc3774ed59b7a345471b8ed51b7238846518bff1f522ec46d54fa9990a09b47d48ef715fa2c2a77bc90d1dd9328e6dc8e211b563aac5968c8518ca384466c8cd519463bdc3748de51a0e001c0b68b531d9e347c27c8b4917fa2ddc7198ae5148e2c0a77bce211b56328c7088985151a36f42cf8c851c5e36cc6fc8db11d562cb46328cd91dee38444c28e211b7a167c6428e2f1b6637e46d88eab165a319466c8d87130a0cd45244d879a6a2b9477886d91c0a361c6078f41121a2a245bb8e831bfe2a0455c8eb31e9636ec5a84c0f981e36f42cf8df91b62319470880070db2283c6c38e9b1e6e372c7398e8d121a13e46188e691d0633cc55c8c3918063d2c1fb8d9916a229e43098a8b1a7d3bde5ed8a471a6a2b9477886d906c238146c38ef71e8224345ae8b5b15122ddc7418dff15022ae475984e91b422b0c6dd8cf303fa2d445008dcf1dfa13345364ef79b7a167c6fc8db1165a32146328e110db20d846c38dcb121a31b47418ef7157230e450083f706be366460b8c011cba2d42523c985066a2922560cc031581328e6428e2f1d562cb46328a8d16162ec45a48b331f5237945fe800716ee3b3c6e584f9194638cc7338a4715ca2c0c60583351c822f6a710ce111b7a167c69e8cf31c4238446428b2d16f22d5c7784b79967e2ec44c28c391d562dd46428e2f165a319466c8b0b1b9633146188ca11cce2de423c84e916a629e4003836117da335c3b08de5165e373c7618ea7111a39ba710ce21068a2962710ceab16ea32147178b2d18ca33645858dcb198a32845bc8e2114b12c2e64286e90db22c2a69ecb2d190a306c5ab8d3c9dab36f468a8e37190a38bc2cf8df91b62296c7558ed51d5632140128b4d16823aac3748de51a0e3ebc0038b5315012d367628bcb0cfa3cd276acb9119e63b546d58dbd1a2a38dc6428e2f1d562cb46328e1117622d240c2890d1e4a3ea43748de51ad62ff440e800716ee3b3c79b8dcb169a343c63d8ca31c762bac6f38e671386369475989d11122313a76acbff16e23d5c2a382e71a8e3b52627cdcf1afa313a5c8cc1b04ca2e440034cf18c160094260867d19e12e96555873f130a2e927cec163010229c27b4c9851ed12b066228a3987ee28e2708cdbd0b3e38445608cdb1f3a30ec6fc8db114de29f46448d9b1db22d445228e389db338445608cdb1f3a30ec76c8fc51e7d38466448e10958335345468ac11cae3c1c6578d7315ca36f42cf8df91b623e746448d151c6e30ec53e8d9b1f2e334c73f865106222d1c5f98c8e9cff36e420b8f3f15462ecc71c8dd31486) (ReplayFast.packedGroup 6 0x3cec7a44edb97b63ba43a78fc91db636e46798a31156a2aec0a08c7f1aaa2fec566810b1c012e565468b031b7a167c79e8a911bf236c45ca8db91eda380402f8cb11da231fc6758ab515762fec60d8acd1c5e1b645a58a569e7b2a447088c43151a346479e8d3517b533ae3a9883919d538167028c1b1da134d66de859f1522384468c8df91b623aac6218cb1156a2aec6bb8bfb1e7634d47e78bb71da231f451d87491b1231fc6698d451aaa2c241948eac9ebb38445488f5d14b12a465488e111daa2eec5558d1d19ed2eee6de859f1bf22eea67bccf71ace36f42cf8df91b622d3c6df8c8b1571359e5558d6719ee34646de859f1bf236c47088c3f163629bc5a78b511572312c7418b2904ca15346794aab9ace33dc6b98e111556336c07d847d003e06046e98ead19ca2c1c59e8ec5195236e2555cd6719ee35cc68c8dbd0b3e37e46d88aab1ba635947568c290dd20dac6f28d6b173220740068b871f8638042aa8bf7191620445178add1bd635b46658d2914f60ab44cc8b509853359c68c8e111aca3ab467b8aab1ba630fc6de859f1bf236c459e8cf318522ae464588111b1a3bdc6774ca9951a36f42cf8df919e636c46548e11151a293c56083f717b60d7c5f24bf795722b545fb867d1b7130a65278c291ed535966b38d7319ee2aac6e98d651a0e0b9c7318d3b1a0e2c1c47c8a809acb34ec6b38cf71556374c6de859f1bf236c46b98d191c2230fc59e8cf31aca0d147b08ab9149e3e447338ebd17c2258447c8a709acb33ac486826d1d06359455c867d149e36e47718a3903c230047a34aab951a36f42cf8df91b6234645558b4f1572322c4088dd91b1e334c5518b129a3b007c0c08b2899ef359c6b98d191c2228b45818cf719b603ec23e801f030233945948dd31d5a2c1c59e8dbd0b3e37e46798db11d3e2d445778d1d1b2a36e473385471eae3af41508575118237547234ca99572322c6544ebd868a3af2654cca91022387c5af8cee9acf359c5ef8ca91c2231dc61f8a8d1bae2c6466d80fb08fa007c5948dd31d5a31946de859f1bf236c476b8a4d1d153b5e55c8a4f1dae3c3c65a8cf31902099459e86e906d635ac5cc8e1b1676382c7348c6d18d239346e58b1716de36126b3cbdf1c2231dc7558b1919b603ec23e801f165233946e98ead160e2cf46de859f1bf233cc6d88f0f15ca359c6088ab9142a2f346458ef71c8d2cf66408265167a3bb4677c34519d53b165b88ae518ca19f42a38f571d8a33bc1738c6f17dd2c666de859f163233cc6fc8c8104ca36c45be8d1315712f7e7088b03187e28f47908db0947b3ecc5a88aef147a2f7a583c7fd16e21ba468382e7160e369c70b8b5b1c8d33de7088dbd0b3e33dc6fc8db09dab2a4476a4b2997022ca276aced519be36f468a8e371ae634647678cdb1c5632146de859f1bf236c47598b3f1b5619f45d88d6b001a2d1a5d8cf25176138ae6dc8e2b16062bfc6428c65158a2a347658c4517b52b1655c8811158a376478b8bff1d6a2b945968b7516b22d5c6e58d7f142a27ac5d44bff96be2ec46d54ecf951a36f42cf8df91b62345471b8c851ae634647088cd91d9e36e45ff8d2f15ca2ae476583f715aa2f6c6e18b4505fe001c67c8d631e5638047c08cd3130a2a5452c4bff9a3235cc6de8d151c6e3b3c6dc8e1116062ffc68c8d731b7a345471b8ecf1b723bc468c8b0304c238444c28a489de33bc41a28a589de32c0c6dc8ef104c238445468d6317c2399c23c893b181629d45ed8a5911c23d147004ef1800e3bc25ffcdab17fe09844c28a4897ff2ffc5f3826d17612f9e5ff8b7117ce1ba468382e71ef229945b38e4697cf36ac5ff8c851dee2ec2562cc85158938ae66d8e111c562bfe5ff816301022bfa678ca591f47058c0408afe9c5726147154b3f8cfa13045728b3f004a182c7d18cf117ce0dac6b588351ca600347648eee9d672c0c7598b03168200947a88b0319b62aac0bd8aa31cc93d467a88c271d4e2f2c3748ed317fd3ace7598b0319b62aac0bd8aa31cc93ace7a88bff1d662dc42a3814102c62f2c6838d6b05ce36146124bcb921238445e58b6d00fe2c8c6684ecf990a319476784c10cfa32846d58f411e4a2ec2767cecf160636f42cf8df91b6232147088aab02f6377455c89c319423bc40038a0f1c0a37945f88ec51e4a38646698e791cce34cc6cf8ce49d9f2ffc7ab82e71c0a3bc27a0cae5165a1ba46f28d071ad63d04003800d1d9e2d4c6f18a8112222c12650cc851c5e2cb46328b41004a3b1465086e89dab36f468a8cdf1c6e3b5466b8fbb1b563ea475f8cdb190a3a1433e8b35176238040c28b5f07a222ac3748d0717c610f46f08d231bae052464a4e8597fe058c0408afe9d7f36e475f8bff02c6020457f4fa999ae2c0c7d48bff02c6020457f4ed59b7a345471b8ed51d0a34f476a8dbd1a2a38dc7b48e851b563aac6de8d151c6e321452d8ae50cfa2ec44868cc694b73a1476a8cdb151a36f42cf8df91b62345471b8b2d190a31947088cd91606296c6de859f1bf236c451d8d6916923c943748e431d661aa467d8b3916a1296e5ed8a5b1c4a270c6b48b491e4a1ba46f28d071c86207475986a91e6e2a245518e649ed32ffc0b1808115fd34f66dc8d3d1b56336c5468dbd0b3e37e46d88eab190a3da45818ae51a62336c7b48b03190a))) (q (ReplayFast.packedGroup 5 0x36f46268b5095af2bcc56b8cf50b3e2c345f54c47988e2a367088a8d1ae62b4c0038fa1190a32c460d8a591be63f5a658cc85196236f42cf8ed0951b2a347088fa11d463e8c5ed8dbd0b3e32147e48cf29f4738447d18ad31e5a31847334fa39c2236f42cf8d191f4232146588ea31da129667d18a589faf3f5c6a64df399b237ca642ccdf1f4238446428d530dd232446908ef71e4a2ccc6dc8b4519a6336c52c873f1546355a690caf315ea38446488d530dd22b4c0038e8d1a4235bc6338e11192232146a986e915a62a447c28ec31b72334c5a28cdb15c23e8c52c4c679ae6319c5b58e791d1232147c384111afd3a266dc8e891c22321456980071af627c453885b715613a266a68e8919e2336c39f89851546355a744cc85168b3844569800716893e867088e891f4132465798af5192238447558ae71a322b4c0038e8d1a4235bc6428b6518ce38c45a48b771c1229c2548cc85000e0e246bf4b659c223214569800709f235fa633ce1119222b9c6338e3116ca39e252fca5f1c212bce5798e10992332447084af595ea38467088a9118862cc45818a911eba311c7088c4314fa2a346de859f176a2f6c77482d719c634ec6fc8db118ee34646b98b1b19b611f412f8fd11c723dfc5228ab91e8e293c0d08be4963731dc68c8dbd0b3e38445488f5d188637e46d88c4714fa29bc5a88a451c712cc66dc874f1dd131de5488f5d151a2ed455b8bda976b2a447ae8c4714fa2ed45488f5d188e29f463b8a431c7131de7088f5d18ee2cc45818a911d562c6c66d847d003e33947568f7f15723efc7908db096372a447ae8e1116363f147e74bb59a32290c71c4f7f86223dfc5da800d179a1d4c7474b3195223d746718b3096072a447ae8c4714fa2a346de859f160637e471c8db1147e3a827aece111522310c66c8a8d1b7a3d7468a8e371efa2e547ac8bdb17ea2a347be8f5917b63e245b88d7297eb36e43a78bf5146e35cc6c1866519960fdc30e84791572370c6fd8e6696e32dc4572844b1f4633ac6388a949f132a447c48fa319d6357455c4f599c222a447ac8f7d089633546b98ae516e23e8c6758c7115293d667ac8db899ab3e8c6758d5d15222e546758fa319aa32c46de859f157239647688c7f18363ad400386d916963b7452b8f189abb112c6ae8c87164a2ef25caca911c222e546de859f1d562a4468c8cb11ee2334c7d18a951c0a0b9a5cacf591b713df67088a9118863ba4671ca911c22027c52c4f719d5634645488dbd0b3e3dc46718f7d15713d766de8f5d1a2a38dc5ca8d7316e22a345818f3d145a2a447088c431b7a167c76d8dbd0b3e37e46d88d7716a2) (q (ReplayFast.packedGroup 4 0x3ec5464ead9d5a07645464ead9d5a36e478e82ff15a612bc6c94d199486346452f8a23147e2a3461d8a769487290c5438beb156e2f6a521ca431b7a167c6fc8db114be287455c8c5d14ce2fac5378f991f662bd47798ae31c223aac5698eac948734645218c469d573aac5218cde94472b5c5114a1d975628745464a959aa62a52537ca8d187629ba55bcbab156e2a32623cc4714fa38e27d9cc3b1f662a327cccbab1f322a32708ce1115e63bea57ac6ed15193ba65d58c3b1dd12b8e5718e1095a71e6c7084d939b262b4c2c54c5d98ba38426a9cd530ae92bce5798af51d19288e57a8a229aa7354c7084ad395a6384266fca7d188e38e261dcbab18762a3253eca7d17572eac66f8af515e638445468ad31bd6354c50a8c8b1572297c61e8e5b1ae634642ba8dbd0b3e37e46d88ead15aa36e473d8b4e987b2a347088e5b1ae630f457182ff0f36318450f8eff1cce19f46068e770f5a36e252fca5f1899322e7088d530dd22b4c40e85d719163a0c40882651ae12eae66f8af514be2a346de859f1756288c5438ad71bf233b42d48db1187a2d4451e8d3914ee34644428d7297572bd45798a5f151a38446de859f191631746a986e91d1a288c5438df917d636c45d58b5115de3a7c67982651f0e36e469c826110523aac71a8eac989b) (ReplayFast.packedGroup 1 0x2ecc5218d191ae6297c5378cdb1dd2334c54a8dd31d5a2b3c5464ead9d5a105c5d54ead9d5a20c45464ead9d5a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x180010000004000000840000000040401000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x180010000004000000840000000040401000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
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
  exact peel_all [8,34,48,58,66,102,107,134,160,175,176] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b24,b29,b33,b51,b53,b67,b80,b87,b88]) rfl
