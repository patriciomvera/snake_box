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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 51272843340)) (leaf 85214231748619)) (.fork (.fork (leaf 112706183635021) (leaf 141304224686305)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 137997233135739)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 112707257344069) (leaf 85218258296859)) (leaf 18143888220177)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 226)) (leaf 141304358772929)) (.fork (.fork (leaf 469013799703) (leaf 4211031)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 42145980485) (leaf 85222151577731)) (leaf 4210999)) (.fork (leaf 18143888236565) (leaf 4276553))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4260121)) (leaf 132507057627309)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 1049843277800703140339202981928)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 43891023967)) (leaf 4407783)) (.fork (leaf 136904298930329) (leaf 4555265)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 96216999387271)) (leaf 29140078370853)) (.fork (.fork (leaf 136905641205941) (leaf 135805726941411)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 1084509830141125496230477217846)) (leaf 653)) (.fork (leaf 83022322917507) (leaf 134702322065461))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 950815326183454880137596502112)) (leaf 100615985488007)) (.fork (.fork (leaf 4587973) (leaf 4571575)) (leaf 56138415))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 673482904471784551806394269704)) (leaf 138001394393243)) (.fork (.fork (leaf 4235779) (leaf 112705378295877)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 112706183602245)) (leaf 141304358985975)) (.fork (.fork (leaf 444985893593) (leaf 99509896421429)) (leaf 141302345441489))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 57730333745221)) (leaf 114912858317001)) (.fork (leaf 85214097530891) (leaf 135804653068439))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 51132995575837)) (leaf 4309317)) (.fork (.fork (leaf 4292909) (leaf 1064700371882249584611597336622)) (leaf 4522465))) (.fork (.fork (.fork (leaf 56679153) (leaf 881482221023039860632889884708)) (leaf 120407194820635)) (.fork (leaf 52212482138) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 66524816023605)) (leaf 132505178546321)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1129071441495734758279226654792)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 58384741) (leaf 141303956299993)) (leaf 55056939)) (.fork (leaf 4473315) (leaf 64328208916533))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 84122371432583)) (leaf 101716973658265)) (.fork (.fork (leaf 136901614280873) (leaf 127005338443943)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 92919001391241)) (leaf 66526426865737)) (.fork (.fork (leaf 15940171481205268579) (leaf 473711993635)) (leaf 1208304440598833875863278518376)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 452637237995)) (leaf 141302345474257)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 66524279119897)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 57285435) (leaf 911196409186092210183895384112)) (leaf 4358529)) (.fork (leaf 62127843385361) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 440556167885)) (leaf 114912858284177)) (.fork (.fork (leaf 4489697) (leaf 134705544192197)) (leaf 16476099295160590435))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4473305)) (leaf 4342049)) (.fork (leaf 4358441) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 693292364427837482149534138376)) (leaf 52229017165851)) (.fork (.fork (leaf 4440475) (leaf 4489631)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 4538779) (leaf 119311307448473)) (leaf 4596271)) (.fork (leaf 4424105) (leaf 4424081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4456911)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 140202833862871) (leaf 4522395)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 48934106603545)) (leaf 58006419)) (.fork (.fork (leaf 641) (leaf 140204577906811)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 70926084087873)) (leaf 457066963705)) (.fork (.fork (leaf 132506789404841) (leaf 54843921)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 62127843434573)) (leaf 140204578889919)) (.fork (leaf 53959077) (leaf 35738221977645))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 47782756376)) (leaf 139103053652125)) (.fork (.fork (leaf 623) (leaf 106115557138605)) (leaf 4268551))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 26)) (leaf 141303956283625)) (.fork (leaf 1228113899115946189564484649072) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 102814740275227)) (leaf 4440531)) (.fork (.fork (leaf 50601672770) (leaf 54499815)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 625)) (leaf 1153833264669796396540917596242)) (.fork (leaf 1223161534459014884902752075886) (leaf 4456929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 24740957921293)) (leaf 48933703852101)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 461630923525)) (leaf 112707257376845))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 130307497500869)) (leaf 4522397)) (.fork (.fork (leaf 131403384741935) (leaf 871577492225609516479219892256)) (leaf 4456919)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 124808731320451)) (leaf 16516627844052246619)) (.fork (.fork (leaf 4227457) (leaf 118211393151111)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 139103322218709)) (leaf 122608365592731)) (.fork (leaf 53331750035473) (leaf 4227345))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 55810695)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 120407060602907) (leaf 68727732084829)) (leaf 4456945))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 57809787)) (leaf 35737953542169)) (.fork (leaf 464449839883) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 475188568873)) (leaf 57645927)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 437468783299)) (leaf 4522419))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 1138976170440675999679115264076)) (leaf 134705544077493)) (.fork (leaf 48856629288) (leaf 4456897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 114, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 56335047)) (leaf 123710025162959)) (.fork (.fork (leaf 118208171532423) (leaf 577)) (leaf 727958917284696619459446849542))) (.fork (.fork (.fork (leaf 460020114175) (leaf 53331750363153)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 127007083520135) (leaf 55531042086981)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 131404458745903)) (leaf 62129453998121)) (.fork (.fork (leaf 4334095) (leaf 464584073995)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 35738356146207)) (leaf 58383297)) (.fork (leaf 458543538941) (leaf 55990941))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 17044242358287)) (leaf 4522421)) (.fork (.fork (leaf 47834058006599) (leaf 86322064891931)) (leaf 58384669))) (.fork (.fork (.fork (leaf 4563499) (leaf 51133264076869)) (leaf 4260161)) (.fork (leaf 110511187435657) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 123709622395033)) (leaf 58384717)) (.fork (.fork (leaf 95115071037453) (leaf 56515293)) (leaf 4325717))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 114912724066501)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4276533) (leaf 139104127590573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 4334095)) (leaf 473846227747)) (.fork (.fork (leaf 141302345490653) (leaf 70927023808609)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 467537224469) (leaf 1025081454921766890906921844766)) (leaf 67627146567723)) (.fork (.fork (leaf 443643552467) (leaf 138003542139035)) (leaf 123709890961617)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 123709890863261)) (leaf 53331750395977)) (.fork (.fork (leaf 124802288099427) (leaf 138005287166179)) (leaf 4506089))) (.fork (.fork (.fork (leaf 4325659) (leaf 66526963769429)) (leaf 673482905652376172523805573128)) (.fork (leaf 96218744217647) (leaf 62128917192721))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 827006209981051255601953849358)) (leaf 4227373)) (.fork (.fork (leaf 136905775554777) (leaf 34638307581975)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 51132727140421)) (leaf 99509896388659)) (.fork (leaf 130303739076653) (leaf 141303956185305)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 1005271996146404661023355322390)) (leaf 464718308107)) (.fork (.fork (leaf 127008828317795) (leaf 99517815234611)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4538849)) (leaf 30238650343447)) (.fork (leaf 140204713140347) (leaf 4456873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 125906229502117)) (leaf 4243763)) (.fork (.fork (leaf 4424177) (leaf 990414902064898750246649167888)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 4424189) (leaf 891386950410734484999266664520)) (leaf 4587989)) (.fork (leaf 57613155) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 460154348287)) (leaf 645)) (.fork (.fork (leaf 647) (leaf 58384705)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4522453)) (leaf 136905372803301)) (.fork (leaf 861672762837928402911926845516) (leaf 4440565))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 137997233119339)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 53330676293661) (leaf 4260135)) (leaf 55433817))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 688339999733990172990103502854)) (leaf 51944013910)) (.fork (leaf 4227417) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 139105066770555) (leaf 127008962797667)) (leaf 98416693764227)) (.fork (.fork (leaf 139103322218653) (leaf 7129)) (leaf 5021748))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 130306155323469)) (leaf 452368769771)) (.fork (leaf 48934106505241) (leaf 138004481400955))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4440469)) (leaf 4358505)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 128107668906181)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 4555259)) (leaf 121509793849421)) (.fork (.fork (leaf 57105189) (leaf 458677773053)) (leaf 467805692693)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 140204578791547)) (leaf 950815326183454880137596502080)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 135804250415303)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 53332690001999)) (leaf 67627683438675)) (.fork (leaf 138004481728715) (leaf 4571545))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 54628696190)) (leaf 56531679)) (.fork (.fork (leaf 16480603444543774819) (leaf 72018481422339)) (leaf 4260129))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 441898509007)) (leaf 1084509830362490931464203714614)) (.fork (leaf 4456905) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 70926621139033)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 575) (leaf 633)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 66524279136309)) (leaf 111610833232003)) (.fork (leaf 56908557) (leaf 4587979))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(incC true 18 37 7 (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 16512123694669062235)) (leaf 635)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 30239724216359)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 1188499817268455151218130681952)) (leaf 87420906365063)) (.fork (.fork (leaf 135804653084887) (leaf 47832447000599)) (leaf 34637770711055)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 467671458581)) (leaf 4227353)) (.fork (.fork (leaf 100617059377319) (leaf 18144022454287)) (leaf 4506063))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 56154801)) (leaf 62128917192777)) (.fork (leaf 132506789388457) (leaf 57730333745223))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 99513654517813)) (leaf 55401045)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 141304358904033)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 129207850852451) (leaf 451026428647)) (leaf 4407743)) (.fork (leaf 95117218521101) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4555249)) (leaf 48934106603603)) (.fork (.fork (leaf 44) (leaf 132507057823917)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 4571561) (leaf 4358445)) (leaf 137996964552795)) (.fork (leaf 101716973494325) (leaf 1129071441200555326253214793800))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 53, 113, 117] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 53328528777233)) (leaf 35738356211759)) (.fork (.fork (leaf 44964896879) (leaf 140204578889967)) (leaf 1163737994057491022557568221270))) (.fork (.fork (.fork (leaf 4506095) (leaf 67627683438643)) (leaf 70926620958785)) (.fork (.fork (leaf 138001260109979) (leaf 4243805)) (leaf 138001260044443)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 69825498701903)) (leaf 54303183)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 53762445)) (leaf 4243739))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 57072417)) (leaf 4473241)) (.fork (leaf 100617059360903) (leaf 114912858316945))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4538829)) (leaf 72019286728707)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4440501)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 4506097) (leaf 708149458509379421723259224078)) (leaf 4530727)) (.fork (leaf 137997098901619) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 66527500738633)) (leaf 132507192058031)) (.fork (.fork (leaf 64328477483107) (leaf 4571567)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 48453926946) (leaf 87421577420827)) (leaf 4571547)) (.fork (leaf 130) (leaf 139105066262651))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 62127843418185)) (leaf 57449295)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1109271653573455062323789299776)) (leaf 139105067180253))) (.fork (.fork (.fork (leaf 475054334761) (leaf 70927023743041)) (leaf 846815667870933741150711365654)) (.fork (.fork (leaf 128106594902153) (leaf 4555257)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 62129722662957)) (leaf 4456887)) (.fork (.fork (leaf 457201197817) (leaf 137997098901595)) (leaf 4325657))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 57990033)) (leaf 70927023743073)) (.fork (leaf 473577759523) (leaf 442032743119))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018271867) (leaf 54893079)) (leaf 35736342732817)) (.fork (.fork (leaf 92918464454791) (leaf 46173003905)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 4489723) (leaf 139105067032699)) (leaf 4522491)) (.fork (leaf 57416523) (leaf 4260185)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 29139004497941)) (leaf 44535388905541)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 931005867666333557036501762104)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 4538769) (leaf 92919001325703)) (leaf 4555235)) (.fork (leaf 57039645) (leaf 58384657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(endC h 7 true (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 41743278143)) (leaf 101715094462601)) (.fork (.fork (leaf 70926889525313) (leaf 445120127705)) (leaf 467402990357))) (.fork (.fork (.fork (leaf 52828443) (leaf 42280214599)) (leaf 4309253)) (.fork (.fork (leaf 141304358969569) (leaf 33538661785629)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 128108474425541)) (leaf 139100905971885)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 119311441272983)) (leaf 57269049))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 52642485)) (leaf 4456879)) (.fork (leaf 1188499817268455153417153937504) (leaf 124802288148579))))) (.fork (.fork (.fork (.fork (.fork (leaf 970605443289509502063450554376) (leaf 43354087511)) (leaf 54532587)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 125908377215173)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 39058595863)) (leaf 114912455172233)) (.fork (leaf 4325697) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4465183)) (leaf 99509627953173)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4292941)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 112707257344075) (leaf 67626072694811)) (leaf 861672762837928402911926845468)) (.fork (leaf 55073325) (leaf 55530236715013))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 5014111)) (leaf 68727329169461)) (.fork (.fork (leaf 42682916941) (leaf 34636696870927)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 127004935774343)) (leaf 53331750412361)) (.fork (.fork (leaf 53823291506) (leaf 4456849)) (leaf 57731139051561)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 141304358969585)) (leaf 136905372803303)) (.fork (.fork (leaf 96214716899367) (leaf 47380054034)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 443375084243)) (leaf 105015105904687)) (.fork (leaf 655) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 4407707)) (leaf 615)) (.fork (.fork (leaf 453979579121) (leaf 812149115899509319876720754696)) (leaf 4309293))) (.fork (.fork (.fork (leaf 4260137) (leaf 1049828770395719859609753681960)) (leaf 4276521)) (.fork (leaf 121509793800269) (leaf 130305886822477)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4424137)) (leaf 140204578857083)) (.fork (.fork (leaf 70926889607261) (leaf 1105924)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 4391269) (leaf 454113813233)) (leaf 841863303177095435342177665044)) (.fork (leaf 91818818592899) (leaf 463107498759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 57252663)) (leaf 52883652708)) (.fork (.fork (leaf 96210421899303) (leaf 136904835915945)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 138004750229731)) (leaf 1208304440598833875861399470184)) (.fork (.fork (leaf 136905775308983) (leaf 4292895)) (leaf 4210983)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 53328528793617)) (leaf 99517413531813)) (.fork (.fork (leaf 70927023349823) (leaf 53332555702301)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 56367819) (leaf 70926621089889)) (leaf 1188499817268446144018875940960)) (.fork (leaf 140204578824383) (leaf 131403384971311))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 472235418401)) (leaf 4210967)) (.fork (.fork (leaf 130303739125805) (leaf 4505991)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 4292893) (leaf 47830836387863)) (leaf 4325661)) (.fork (leaf 1158785629363652716749034520660) (leaf 103915459813421)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 1084492905179650891422031331382)) (leaf 129208120270947)) (.fork (.fork (leaf 1148880900271092482364478193744) (leaf 89619258433539)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 4424185) (leaf 123709085556937)) (leaf 42336097181701)) (.fork (leaf 4555201) (leaf 70925010083873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112, 120, 72, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 141304358985967)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 67626206978075) (leaf 1148880900271092483464258256976)) (leaf 5218380))) (.fork (.fork (.fork (leaf 4538837) (leaf 55974555)) (leaf 127008023060679)) (.fork (leaf 4522497) (leaf 471966950177)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 679)) (leaf 4505993)) (.fork (.fork (leaf 4587981) (leaf 1158785629363652716749034913876)) (leaf 4555191))) (.fork (.fork (.fork (leaf 43756789853) (leaf 66528037642341)) (leaf 4210959)) (.fork (leaf 101716972740661) (leaf 134702322573365))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 1247918824308831417896466317432)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 140204310323383)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 4588005) (leaf 50064736314)) (leaf 87421443301511)) (.fork (leaf 123709622509721) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4309289)) (leaf 40669405231)) (.fork (.fork (leaf 53330676293663) (leaf 1262776220732490710621275799678)) (leaf 4473223))) (.fork (.fork (.fork (leaf 40132468775) (leaf 822053844696854088489839919116)) (leaf 4391261)) (.fork (leaf 1163737994057491022556762914902) (leaf 4260119))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(incC true 27 55 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4440549)) (leaf 4506055)) (.fork (.fork (leaf 4407791) (leaf 4292891)) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 452503003883) (leaf 141303956283609)) (leaf 35736342749201)) (.fork (.fork (leaf 4571549) (leaf 136904835899561)) (leaf 121510062301381)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4243797)) (leaf 4538839)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4555261)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 55237185)) (leaf 110512261111943)) (.fork (leaf 16516663028424859803) (leaf 138004481728683))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 66527500509225)) (leaf 86322065793051)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 58384737)) (leaf 53582199))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 95118293082253)) (leaf 43432789811215)) (.fork (leaf 4432411) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 1143923699357457876775989264462)) (leaf 4506061)) (.fork (.fork (leaf 4473267) (leaf 118207768879239)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 53926305) (leaf 5218508)) (leaf 4456927)) (.fork (leaf 59928820162629) (leaf 91818415939715))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 120406925860891)) (leaf 455456154355)) (.fork (.fork (leaf 53017886822) (leaf 649)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 140200686117023)) (leaf 45501833335)) (.fork (.fork (leaf 4489725) (leaf 86322065875085)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4538781)) (leaf 135804250415255)) (.fork (.fork (leaf 44535388905489) (leaf 4465183)) (leaf 54335955))) (.fork (.fork (.fork (leaf 4587983) (leaf 136904835670185)) (leaf 931005867666333555936184696888)) (.fork (leaf 70926621089897) (leaf 4407751))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 38521659407)) (leaf 4424165)) (.fork (.fork (leaf 4276503) (leaf 53332287234073)) (leaf 54680061))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 990405230067978467210733617168)) (leaf 45631544647683)) (.fork (leaf 128108608643271) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 1138976170883411369896697168012)) (leaf 137997233119347)) (.fork (.fork (leaf 58384725) (leaf 4309321)) (leaf 55024167))) (.fork (.fork (.fork (leaf 122) (leaf 4440571)) (leaf 1148876064014398190837610709072)) (.fork (leaf 4506001) (leaf 4276531))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 123, 75] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 53188935)) (leaf 665)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 58219437)) (leaf 4210991))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 121509793800333)) (leaf 4588031)) (.fork (.fork (leaf 56187573) (leaf 103916265447477)) (leaf 1010224360840251973481186525208)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 134702322327605)) (leaf 96217938911367)) (.fork (.fork (leaf 461496689413) (leaf 140202699514015)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 4407727) (leaf 4440477)) (leaf 138004616012003)) (.fork (leaf 4473335) (leaf 54483429))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 29140078338053)) (leaf 141303956300021)) (.fork (.fork (leaf 54663675) (leaf 117110136348821)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 4276597) (leaf 78624276406403)) (leaf 1138976170883411369896697167948)) (.fork (leaf 123709085556881) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 118210990497927)) (leaf 4587977)) (.fork (.fork (leaf 99515801968661) (leaf 57432909)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 4243741)) (leaf 131407143362735)) (.fork (leaf 58384761) (leaf 95110776053773))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 66528306077785)) (leaf 4538783)) (.fork (.fork (leaf 53565813) (leaf 56875785)) (leaf 4440493))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 140204578824415)) (leaf 4555181)) (.fork (.fork (leaf 31339638497305) (leaf 841863304062557166928214392852)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 119311039013063)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 4473239) (leaf 132506252353737)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 4374809) (leaf 140204444672215)) (leaf 96214716899343)) (.fork (leaf 4211023) (leaf 112711552966797))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 133606166782051)) (leaf 4571527)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 4366867)) (leaf 4325655))) (.fork (.fork (.fork (leaf 58384681) (leaf 841863304062557166928214507588)) (leaf 58384685)) (.fork (leaf 4407711) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 56695539)) (leaf 124808194449539)) (.fork (.fork (leaf 99516339658901) (leaf 732911281978543932467369508872)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 4506083) (leaf 1178586625400023222798062420060)) (leaf 4596271)) (.fork (leaf 121506572230797) (leaf 732911281978507899821858521096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4555189)) (leaf 136905372803273)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 673482905652448238364382052364)) (leaf 4424093))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 135805324288227)) (leaf 57088803)) (.fork (.fork (leaf 66526426865689) (leaf 657)) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 50467438656)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 4210971) (leaf 66528037642313)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 109411541508227)) (leaf 469282267927)) (.fork (leaf 105015642808479) (leaf 140200551833775))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 4473271)) (leaf 4424161)) (.fork (.fork (leaf 56548065) (leaf 48934106112023)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 42817151055) (leaf 99517816152117)) (leaf 140202833862815)) (.fork (leaf 29138736029701) (leaf 102814740209691)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4571565)) (leaf 4407731)) (.fork (.fork (leaf 4530727) (leaf 66528305913909)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 4440523) (leaf 4489713)) (leaf 473443525411)) (.fork (leaf 46734143692805) (leaf 4243813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16084282273381965851) (leaf 124801751228515)) (leaf 713101822022495500225963294736)) (.fork (.fork (leaf 55614063) (leaf 4563499)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 673) (leaf 4456951)) (leaf 70926621139049)) (.fork (.fork (leaf 66527500738601) (leaf 4407779)) (leaf 693292364427729395758477246472)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 48933972287513)) (leaf 54494462076)) (.fork (.fork (leaf 141304358985951) (leaf 29139004465157)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 476933612333) (leaf 123710025179345)) (leaf 4399639)) (.fork (leaf 136901614297269) (leaf 106115288703145))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 1134023806189564056888371396682)) (leaf 69825364418591)) (.fork (.fork (leaf 4473317) (leaf 128107668906183)) (leaf 4407803))) (.fork (.fork (.fork (leaf 54696447) (leaf 4473337)) (leaf 4588001)) (.fork (leaf 437334549187) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4342045)) (leaf 98)) (.fork (.fork (leaf 4522451) (leaf 4260113)) (leaf 140204578398331))) (.fork (.fork (.fork (leaf 4571585) (leaf 4555237)) (leaf 250)) (.fork (leaf 138003407855771) (leaf 102814874558491))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 822053845287203942044074016780)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 4424109) (leaf 4342041)) (leaf 67627280851043))) (.fork (.fork (.fork (leaf 4276485) (leaf 70926620958809)) (leaf 57730333810761)) (.fork (.fork (leaf 44535523123217) (leaf 109410601984131)) (leaf 96217938927759)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4407687)) (leaf 135805189939383)) (.fork (.fork (leaf 42686259806) (leaf 57629541)) (leaf 56351433))) (.fork (.fork (.fork (leaf 4456857) (leaf 1163730740281207899548793618518)) (leaf 140200686117039)) (.fork (leaf 53332287348809) (leaf 478410187567))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 139104933028021)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 58384665) (leaf 121510330736797)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 466060649233)) (leaf 136904298930377)) (.fork (leaf 4588027) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 43433863553039)) (leaf 46732801122309)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 119311441666201)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 450892194535) (leaf 4227369)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4587985) (leaf 58384765))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 476665144109)) (leaf 123709622493385)) (.fork (.fork (leaf 57465681) (leaf 55040553)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 132506789388489)) (leaf 693292364427837485998026178568)) (.fork (leaf 53332555767837) (leaf 138005152948451)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 138001528610971)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 55528894341157) (leaf 141304224768237)) (leaf 668530539777937239348428750854))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 127007486189767)) (leaf 55958169)) (.fork (leaf 583) (leaf 57826173))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4211027)) (leaf 468879565591)) (.fork (.fork (leaf 4358513) (leaf 53331750412305)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 51809779796) (leaf 124807791796355)) (leaf 131407277777123)) (.fork (leaf 141303956250817) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 54712833)) (leaf 55253571)) (.fork (.fork (leaf 4456839) (leaf 53332287348761)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 4342109) (leaf 67627817787491)) (leaf 103915996749877)) (.fork (leaf 4432411) (leaf 4243757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(incC true 25 50 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 55417431)) (leaf 16079778123998781467)) (.fork (.fork (leaf 57056031) (leaf 4424089)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 601) (leaf 1158785629216065251710269030484)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 4374789) (leaf 106115288703129)) (leaf 141304358969537)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 4473299)) (leaf 68726792233005)) (.fork (.fork (leaf 141304224751841) (leaf 693292363247137775041065943048)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 40266702889)) (leaf 822024830477183337389646970892)) (.fork (leaf 4538777) (leaf 56498907))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 132506789404873)) (leaf 4309265)) (.fork (.fork (leaf 130307497500845) (leaf 138005018534011)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 455724622579) (leaf 1238016210762704572061983604852)) (leaf 639)) (.fork (leaf 120406926319643) (leaf 18144022454295)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 136905775440055)) (leaf 138005018599603)) (.fork (.fork (leaf 99509896388629) (leaf 110512261243017)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 57793401) (leaf 438945358537)) (leaf 53942691)) (.fork (leaf 4424129) (leaf 466194883345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 28 7 (by decide)),(incC true 5 11 3 (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 1010224359954776731096469012504)) (leaf 35737953558581)) (.fork (.fork (leaf 135805190037703) (leaf 139104664461493)) (leaf 671))) (.fork (.fork (.fork (leaf 1208304440598833874761887842408) (leaf 123709085573325)) (leaf 443509318355)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 4489665)) (leaf 122610110881943)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4342021)) (leaf 127008023044231)) (.fork (.fork (leaf 58203051) (leaf 4506057)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 45099130993)) (leaf 4407799)) (.fork (leaf 119307280507029) (leaf 136904835899593))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 1168690358751333830316596068440)) (leaf 24740152582149)) (.fork (.fork (leaf 51407077454) (leaf 4473303)) (leaf 4301323))) (.fork (.fork (.fork (leaf 4227393) (leaf 1148880900271092483464258715728)) (leaf 46843117578)) (.fork (leaf 631) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 57596769)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 140204578660475) (leaf 87421711769627)) (leaf 172))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 4342039)) (leaf 4456953)) (.fork (leaf 4325725) (leaf 62129856700463))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 130306960662733)) (leaf 4555253)) (.fork (.fork (leaf 35738356211743) (leaf 96211495673871)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 4489629) (leaf 141303419314385)) (leaf 128106595147973)) (.fork (.fork (leaf 45636067449) (leaf 585)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4972590)) (leaf 4407759)) (.fork (.fork (leaf 106115691372719) (leaf 4440525)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 4243717)) (leaf 461765157637)) (.fork (leaf 58399683) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 66528440148023)) (leaf 138004481663099)) (.fork (.fork (leaf 123709085573265) (leaf 5021876)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4506059)) (leaf 53332555767885)) (.fork (leaf 136905641238745) (leaf 137997098901611)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 53689057392)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 48051224604) (leaf 141303419248833)) (leaf 56859399))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 14844950634499)) (leaf 56892171)) (.fork (leaf 4555177) (leaf 4522489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 1242968575345848894931856703606)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 64328745918563)) (leaf 4473301))) (.fork (.fork (.fork (leaf 4506029) (leaf 85214097530899)) (leaf 4440573)) (.fork (.fork (leaf 4588017) (leaf 4473257)) (leaf 140202699579551)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 1208304440340565946931072008296)) (leaf 70925010313305)) (.fork (.fork (leaf 4522423) (leaf 836910939368709853920291733522)) (leaf 44535120453701))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 1257824460501553204927940493436)) (leaf 85214231765019)) (.fork (leaf 99517816021045) (leaf 4260175))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 132506252353681)) (leaf 114912724033613)) (.fork (.fork (leaf 53205321) (leaf 141302345474265)) (leaf 4506085))) (.fork (.fork (.fork (leaf 4374829) (leaf 119311441764563)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4506031) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4292929)) (leaf 134705812644067)) (.fork (.fork (leaf 53332689936415) (leaf 127005338427527)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 55220799) (leaf 53328528744465)) (leaf 4571537)) (.fork (leaf 105015105871919) (leaf 95119232573485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 767577834835439091427274178582)) (leaf 458812007165)) (.fork (.fork (leaf 57729796874309) (leaf 53331750395921)) (leaf 4227333))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 4440541)) (leaf 105015105675311)) (.fork (.fork (leaf 4407767) (leaf 926053502972490749277473914966)) (leaf 15935667331822084195)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 116008879808643)) (leaf 5014110)) (.fork (.fork (leaf 4473321) (leaf 643)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 35736342749209)) (leaf 141304224555201)) (.fork (leaf 132505178595533) (leaf 133))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 1183547452611514839356069363806)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4243781)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 762606125262424593148619816980)) (leaf 439079592649)) (.fork (leaf 129207986053219) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 96210421899279)) (leaf 4497955)) (.fork (.fork (leaf 140203907735727) (leaf 1228113899115955198962762645616)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 1267728283084220674327277469824)) (leaf 99513654485013)) (.fork (leaf 4497955) (leaf 1193447346517305449837751713954))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 54319569)) (leaf 4342093)) (.fork (.fork (leaf 31339772813353) (leaf 4407755)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 478275953455)) (leaf 136905775440087)) (.fork (.fork (leaf 4473319) (leaf 4506065)) (leaf 4211015)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 136905775325399)) (leaf 4407703)) (.fork (.fork (leaf 4276505) (leaf 125909316690019)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 1143928535577249675704961974350)) (leaf 66526426882133)) (.fork (leaf 112711552868493) (leaf 44025258081))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 59930430972003)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 42334217707533) (leaf 1010224360840251973481320742936)) (leaf 119311307415701))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 58384753)) (leaf 114912724066449)) (.fork (leaf 68727597867061) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 16476112489837125755)) (leaf 95111849811981)) (.fork (.fork (leaf 117111747322053) (leaf 1188490447982663666200514658400)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 49796268086) (leaf 42334217674757)) (leaf 139105067163771)) (.fork (leaf 130305886871749) (leaf 4342033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(monoC true 9 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4587991)) (leaf 131407143526567)) (.fork (.fork (leaf 4440533) (leaf 457335431929)) (leaf 119309428007063))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4522393)) (leaf 56171187)) (.fork (.fork (leaf 58022805) (leaf 62129722695761)) (leaf 62128917192783)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 911196409186092210184164016176)) (leaf 58186665)) (.fork (.fork (leaf 113811198697607) (leaf 4588033)) (leaf 5218911))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 67627415068771)) (leaf 445254361817)) (.fork (leaf 70927023611969) (leaf 140204578693311))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4440499)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 35736342732825)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 1109252612881106658073752371264)) (leaf 16480616639220310139)) (.fork (leaf 70927023825015) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 42951385169)) (leaf 54876693)) (.fork (.fork (leaf 137997233119323) (leaf 51129505521691)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 70926084087889)) (leaf 990414901474535384244131266576)) (.fork (leaf 55530505150469) (leaf 1138976170883411369896294056012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 96210421866511)) (leaf 69826572574767)) (.fork (.fork (leaf 123709622493337) (leaf 1247920940039705221737177874552)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 101717107974297)) (leaf 62129454227497)) (.fork (leaf 99509359501333) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 34638307647519)) (leaf 53778831)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 4473285)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 4407775) (leaf 118209782145159)) (leaf 101717107974313)) (.fork (leaf 4522457) (leaf 39192829977))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 58384719)) (leaf 66526426767385)) (.fork (.fork (leaf 105014032031895) (leaf 4268551)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4588003)) (leaf 629)) (.fork (leaf 76425118900227) (leaf 16512158879041675419)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 132506252353741)) (leaf 139103322218701)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 70926889590881)) (leaf 53002939))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 469148033815)) (leaf 599)) (.fork (leaf 70926889525345) (leaf 1119166712108022117865006071876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33d42ac8cf69a7333d456c8cf69a6f33d415d82e49a6b33d442982e497072e0c67a4d3399ea0b4c67b4d3189b633d2697c0e519e934b65558cf49a570d2c67a4d2991ea33d2693c78f04113496547873301e1348e39885bb0c4220a414989a502f624f44e884b100fd34866738af9054e1e6c0d58bcb17a233b268fc00f1a3b0f3c2ca4cf9916233d45c88cf89837344468785c7128a2a5406686431592306a684c41d1a12088a68dc99513fe088a68cca951a2f190c5644d15913e235a5b0ca290d960b6a60ecd111a1e2d6c2e38a950c8625140668c1b159209dc0478c1d0ace2d5c60a82d6983b1ce42e38a950c8603344a28c1c96b7343c68889450b8e03345ad8b611a270b5c60886dc9a231ce4687c2331a1b342c6868b3b15d934365f18be50ace2ab437f836b1025342e59e8aec9a13162c4524d07849e222a682cc17183e33fa681c32d197e0d82680c9950d1a27fc4528cfa99ff1b745ab82d699fb064428587050b1633ee20e8c650445307636e8c1b183a2b242b38277011d33e613c806499ef295c6794cf58df233ce416848e9837306c5ab8b5f05ae304c5564c1b8dba304460d82d716b22ab2678ccaf196e33be2558bc710892f3e5e48bcf19db12ac656884499d733ac6578bcb095533ae5cf832c99d3284c673caf9072d33963c7865c99c71e7c2f54ce1873a17aa66fc9330bd533762d885ea99b706bc2f54cd9942a17aa66bc6b10bd5335615585ea99a720f42f54cd1894217aa667c6350bd5333602085ea99972aec2f54cc98ebe17aa663c25f0bd533162f587f903c5330e2f5845703c533062f5807503c532fe2f58a4703c532f62f586eb03c532ee2f582e703c532e62f5888503c532de2f584ed03c532d62f580f903c532ce2f5897503c532c62f585ef03c532be2f581e703c532b62f583d903c532ae2f584c7110132a62f580d11101329e2f58a99110132962f5873b1101328e32a86e69943091c3734c9f8fd21b9a64ec4410dcd326e02d86e699332b943734c9791021e0c2f54c9591020e142f54c93910224742f54c919102164c2f54c8f844e2202646c41f1101322e023888099132b044404c878eca2202642c3631101320e4858880990315ec4404c7f94a2220263ec6f3110131ee446888098f313dc4404c778f9e220263ac8810dbe13aa639c88105b213aa638c88110e613aa637c88109ba13aa636c88101d213aa635c881155e13aa634c8810ea613aa633c881069e13aa632c88111f213aa631c5eb03fe03da630c5eb07d603da62fc5eb002a03da62ec5eb163203da62dc88111120f5262cc88109e60f5262bc88101fa0f5262ac88112f60f52629ca710dcd314607b87150bd5313e07b83150bd5313607b88bb0bd5312e07b85210bd5312620d86e6988f1b9c01f82e4988b1b9c3ae82e498871b9c1ac82e498831b9c12e82e4987f1b9c3fb82e4987b1b9c03982e498770f5405988809873162407b4c37831e03da61ac68b01ed30ce13f80f698630fcc07b4c2f803603da616cb2301ed30ae26b80f6985303dc0708970984f03dc3a58970984b03dc1a38970984703dc4788970984303dc2b08970983f03dc0af8970983b03dc4ea8970983703dc32b8970983303dc1248970982f03dc3f58970982b03dc2218970982703dc02e8970982303dc5738970981f03dc44783d4981b03dc27c83d4981703dc08083d4981303dc4c083d4980f1ecc3734c05875e1b9a601c9430dcd30061ea85c501ed2ffe1ea81c101ed2ff61ea86c301ed2fee08583d497f3262c1ea4bf78c060f525fac3ed07a92fce00b83d497e32c6c1ea4bef8f860f525f6c3c107a92fae4a983d497d30f5402b800097cf0f5456e800097cb0f543bd800097c70f541bf800097c30d7c0f14bdf80f6078a5eeca4903c52f6e17681e297b3078c59885ea97af078c3ea85ea97ab078c2f285ea97a7078c16f85ea97a3078c43c85ea979f078c27185ea979b078c55a85ea9797078c3ab85ea9793078c1aa85ea978f078c48085ea978b078c48a84ea9787078c2c284ea9783078c0c584ea977f078c4fd84ea977b121c1724bbb813e0b925dcc70d05c92ede45a82e4976b13ac28c81e2976713ac09281e2976313ac4cf81e2975f13ac30d81e2975b074c2754bab946e13aa5d4c6db09d52e9e16a84ea974b21bc2754ba389d605944404ba189d6196c4404b9f89d61e344404b9d89d60a644404b9b89d620ac4404b9983c6055c4b84b9783c627344b84b9583c6192c4b84b9383c608f44b84b91961a0b925c7c2e500ee1b9a5c6c6ed05c92e2e17282e90dcd2e2617284ef0dcd2e1e17287d30dcd2e1617280ed0dcd2e0e26082e4970307244b84b7f945a25c25bec6d112e12dee434897096f313444b84b7781ba25c25bacaa512e12dce3a3897096e32b7c4b84b6f8efa25c25b6c38112e12dae4b8882301ed2da64b8809d01ed2d9e4b88a6901ed2d96385897096c725c430c80f696c325c420080f696bf25c401480f696bb25c458080f696b725c41d080f696b325c449b80f696af25c42db80f696ab25c42b1800096a725c44eb800096a30b941b286e6969f05fc1724b4d93de0b925a5c67b05c92d2613782e4968f20241724b4588ce0b925a1c0010dee25c25a0c01f00012cfe000863107a92cf6000845507a92cee000807107a92ce60008a4507a9) (ReplayFast.packedGroup 6 0x375c6d88bb1175e345469a8bb5175e2e445a58b8c9a2b0b5c6018e7d0db237f40ca8e5f1a2a235c1e48df3022209d41708de307ae393416d4e7d9a6a35446d18d9b079207bc51286649c7730145d88baf03ea28e44b18de30ade1d5413a8e3a9c7f36c465a8e3f0dba30ac5ab8e569cf734d46958d269cf32d3469a8681102201fc43885dd1a56349a73bcc0503ea28e44b18de306a615bc3aa82751022011403f88d7079221c453184a90bba29b273ac3d71c9a0762739c88b1ad23074086898d19ca34d42e38d0f1bfe2ae42b98db117962ed45d78b8d16962d3416b863d100230442388cf30dba225c4d48e730a6e1c8c5418aa3059628ac59687c9026e228c7164e73936e37f4224824f05fa35840228287017d39c655187c90db139be72289ca9cdb378c5a28d351b622f2c5da8baf07122e340228d49172213fc2c78d2705ae26dc6ec8b21180e2a0c3ef8a2b10a939ae06383fb07a139a61ee816913b1399e67988971b9213a43fa8bb3175e08b45078b4904fa2a7416b8c110dba052444e8a0a9ccb36a44b64e639cbe0f22730cd6905fa22c42244e5f97622ebc6fe81950d22345446b80bd017d38f66eb8e3c9cbb1aac4b64e2d9946171c6878dff12de36c416b8c11180e11c436e8e531af238b460e810d131a339469a8573176a2ebc6e48b451c3e2e32716c74f118238b451c8e411115396e3aa81d89cb334ac6018b4d1a6a383c39885bb0c420a4c41489a5127a12c47288e531afa05ec0058d269ca32d345d98baf118228e44b18de30a9a39443444e57980636c46bc8e53040a37b40458e2f02f539564e18cf29c6f163c0ca8045141e38da729cdb1180e11c41024e1f983a04344c68ce50b8e2a546868e1f10e139462ee807e9c9f32d44be8829134a24f40618c1b0a4e20bc578866301d628ec08188070c722fa41784e4d945607d2725cbb3175e206c27a827c9c932ed45d78b831719391e474807e9c8b0f3c59b4e43919a2a5a720cbb1175e378c1a98755008a235c45881109c7f222c6d28e3d8342257a71dc07f11ae0f2425485069c730bdc42c4e379b622f2c5d88baf11ae04446fe899d136e36ec05f4e35840a264c55187f10b3938ce28388d69c630fec24b4e2f97662ebc0058b4d103538b66eb82051b1e3654715c95f0b5a3122714c63d19e5389e51583dc9c4b2a5c711c8cd165938862e885f69c3f35045c48d2b04b61fd43a78605150e2dec4904e1d912e33ca70dc8cd043d386610f88cd0bcd385e3a48e15879e003a709c3e30aaa0022708cb37079e2c9a707ce0b08ca108c5f482f09a332d5c5ac86dd155a1ed468c4e0d952a190a705ce09092a1e4c1298ab10dc607dc51d80eb0cc62bc441785f912fa34446828dff0a4e2f9c0ea4d119a1e171c2938be703a9382670489ad03863442704cbe703a9340e6818e09110209142754e099c1217ac2af81e29c1313ac38781e29a07340c70484eb0622078a704c5eb11de078a681c8810ca213aa67eccfd1a0633ac264823b19fa381c7008e089a072e7c5ea8d029c1308ac061893d134a20a457488f314662e6c5e58bd506c232cc25586ad0a622c4454d84351a02175c3a684450d36147c3d48849028e0bc46358c73083a088c4ff81189c0f2f445ea884519760d82675c7bb0a622e7c5e88d21063e1064675832d0d5a32dc6844e0589560cb4673831f08313426700884499fb08ac061893d134a20a45748aa90bae2e6c67e83c509b2111434d851f0f5221240a382f118d631cc6844e038a621ab42554e0195f21e6a673cce7035533a667480b49bff25146884d0f819a343a686c9c71a1933ce14d8cf29bfb02ac53a4dfb8e2e0c5a6fcc8bd0a4537de09589a69beb189c10a4df3882600d26f8cb0b0f5d37be1d689409bdb17040de4deb94461afa6f4c2b91099379e25c80ca9bcb2a3c3994de38662237a6f0c5470295377e21280489bbb2b143b44ddb86ce24326ecc57f0301375e4f8867c9bab09c44064dd388da02226e8c107130d373e2ff81fc9b9b2c5c3df4dcb877625326e4ca290d95371e16288629b8b172467b4dc3838a33da6e0ca2719ed36fe3638cf69b7b0b0467b4dbb90b633da6dcc78f0ce936de3c782649b6b1e3c3ff4db38f1e117a6d8ccf7091a1b9a6d7ccf7014e1b9a629cc5319ed36b63118cf69b57084467b4da9882233da6d3c03119ed36965838cf69b471eac67b4da1875633da6cfc93f19ed36762df8cf69b3706ec67b4d9985ea33da6cbccf7112633d26caccf7020a33d26c9ccf70bf633d26c8ccf703f233d26c7ccf707ca33d26c6ccf7002233d26c5ccf7162633d26c4ccf70f7a33d26c3ccf7076e33d26c2ccf7129633d26c1ccf710721b9a6c0ccf7093a1b9a6bfc78f010535f65298cf69af71bd467b4d7985e633da6bbc78f009935d63f08cf49ae710b467a4d71959633d26b7c76f19e935b61b78cf49ad733d401b82e497232e4467a4d6999ea1ec41724d67952233d26b2c73519e9358e1998cf49ac3238467a4d5f8a9233d26aec14d19e9356e4e28cf49ab318fc67a4d57845e33d26aac42719e9354e67b87c119e9354667b83bd19e9353e4a78cf49a9b33d42e78cf69a9733d43668cf69a9333d41638cf69a8f33d44328cf69a8b33dc2668cf49a8733d406c8cf69a8333d45508cf69a7f33d43a18cf69a7b33d419f8cf69a77)) (q (ReplayFast.packedGroup 6 0x258a613c9830bc2137c0b580670d460c641d88a9510a2171c3da85271a0a308e417897d15e2040c3318a3b01d538ae6eb8c53165a0f8c55182cb0c6600247154e6d9676260c2f084df02d6019c35183191cda2cf459d83b1182e307c6118c27155a159c37f8e710d0539b64be8103147603ac3318af1105e149c60d86831c771bfc728cbe30acd39c65648d191cef190c42882d699cb171c6ff8d0f1a0930761508e73941a2bc429386630b8e37fc0758d0f14763414727c10312f939d646082750d5630146c183a50eaa39d40ef4e159c2a2cda716ce0f0e622ba441489a5075224f40618e0b173e340c1968d2117a22f2c6758a9b10ba2c442988721093e1ab42558cad196a21144be892f1c5a31cc63a82f103aa18e4727880704da040c51d80eb0cc62bc4417852716b62f8c2b386ff0d0639cc63a81d5196a25f441489a5127a030c63982f10c72201c0818a3b01d6198c578882f0a4e3074086898d19ca34d42e38d0f1bfe382415084950f26094c55881db12de15cc0b987f500de36c47078731075212c45da8baf1bae39dc7388829134a383c39883a91ca2375c6d88e0f0e6216ec31082931052269449e84b11c76328c69a8bb5175e37245a28b8d1a922e4469382d7079630440bd86dd1b8605240cf8e6d124138ee3a788c11c7628ac1ee8d149ca339444004e7180fe39c46e48b45171a39f45c88d13030e39ec16b8d791b9a1f245938aa3099e264c2ca8e530e26270c40088e91cce011273dc6d917622ebc6fe858f032a011446b8799022139c63a786811ce2230400482cb07c639ec5a889629cf72c9c00484cf05962cdc1f18e7b12c639246018b9105ad39c66eb8db11a2939de63a81d5196a25f441489a5127a030c63982f10c72201c0818a3b01d6198c578882f0a4e3074086898d19ca34d42e38a951a1a343c6ff8e090542382c136896f09d203d42b9866904b601bc70787310b76188414984b1176a2ebc44b8cf30c7a270c5a68e771ce2372463a81d5196a25f441489a5127a030c63982f10c72201c0818a3b01d6198c578882f0a4e3074086898d19ca2d3469a8573176a2ebc6e68d13171939c64388e711c7e2d3469a81871cbe370c0bd800b1a62349a72fcca3169a34d472f8a2b027a387c0bd800b1a62349a71fc07f0bba349c6a48b8c9cef2d3457b8dd717ca2f8c69a8b390e9e230473c8c051cee258c51587d1165a003c1eb83dd06862a8c267889b10da264c3a48e3f10e234ac72b807f065215bc2808dcb1cf6358c69388d11bb237ac1214e738ae63074086898d19ca222c731874f1ad234d42e38d0f12de36c45da8baf171a2d445a58b4d05ae200465184711c8239cc4608d97040a28e471189929cc735a469a8bb5175e2d145c64d159a2a39f46c08e630db139462ee8b4d1a6a2ed45d78b8d1a92349a738cded08e213fc16b8045172234b440a82409c3f379c17789d11af605e2689c5c71a1e37fc5c88e1f1a25397e6d88bcb07ae2a0c73d8e5f136d39ee1e48d811b4606e41704e579a562d3469a85dd1a4d38b64b784e901ea15cc0b9806f196a25f470787310b7618845748293105226941d4893d0962030c7058e0917ce07547278e2d18d60bc431c880704da040c51d80eb0cc62bc441782a10a4e171c5ad8c1d1bfe2a540868d0d131a33945f185670dfe1a0c72b8c1d021a26346728d350ae62ed45d78b451cf63074086898d19ca2d146e48d350b8e343c6ff8dc1193e15cc6d88bcb176a2ebc6eb8e71183a04344c68ce50b8e343c6ff8dc1193e15cc0378e511cda3074086898d19ca2d146e48d350b8e343c6ff85730fea01bc5da8baf171a24846a48b911a4e0b5c5908c110c7a1b746798149112d39465a28dc91a6a15cc3fa8bb5175e39445c6819f17222dd46894e51968a37243fa82949ce3270c4008e67008a163c5c68b9105ae304417c86dd136e387c29b8da51ce139ee4458d691719395e3a78e571cf6075465a897d127a030c63582f10c72201c0818a3b01d6198c578882f0a4e171c6878c1d021a26346728d351c120a8424a879304a62ac40ed8d831c1e1cc41d484b1176a2ebc68a800907ba0b2c51583e3118238ec4008e51169a300c16b8b91171939ee44b8e55180a375c5f28be31b82327c6c18bb1175e2e6c44b8cf3118218f45a68e7714560f744f58a831cf6370464f8d831b622f2c5d88baf1736378c23b87550d0e020446b89b71be637f417f4e7b94721f445968343154621b44c98e3f10e239ec6ec8b210bba020403f8df3127638ca72bcdc1193e39ca716c573196a25f441489a51c1e1cc41d4893d0186382c6818bb5175e2e8c7278be905e218e4403826d020628ec075866315e220bc2938c1d16b604344c68ce51a6a38b465a897d1052269449e80c317d20bc431c8807020628ec075866315e220bc2938c1d021a263467285c7152a34346878b5b1c1609b4274806f1c1e1cc42dd86210526340c5d18e57169e2e442b98bb5175e2bb469a8b8c9caf0b5c60a856717ce1bfc63b868316560d0c3e8860b078e04e472b85c71a1e0b5c6e48c1d021a26346728b4d1bfe304436e8d3512de15cc6d88bb5175e2e346b4888b1c3e369436c8ccb199a38da72bc74f1cae39644384e2d8c7a20045f18be719e6159c63b88970dfe2cac34183430fa2182c10d83c71c5a2e445a58b8c9a2b) (ReplayFast.packedGroup 6 0x15cc43f884517ce075463b8e85184e2bb459586dd1a1a39b41a187d1078e39c43a78e631c8e222a7bace0f0e6216ec31080a50f0e2f5467588a50bae0b5c74b836115520d24519895b023227fc21a8e2d0b5215cc5768b4b172234d47754e478e9e2d142b98e631a6a05cc6d78eeb1a823dca73ccd491dd539c66e488c11ece225c679863d138639e47384f679806372451c89631bc639e47b388009d7b37542cd878b111607bc6b485031d793d9e7b38795018a099a730cc031a6a36bc5b38d691bae39044d48f611cc23d944388045079235e444c8d5d1a0e2bcc6fe84a91c8e38d27b9cd351eaa368c6d383c9017e2bcc2cd80bd146a026446b4ee7973e340c1968bd5179633ac45285d711e62aa451983611c0e04646598e0113fe12ac3568ee69ee3343c2e3852717ce07527b7ce1512d93db64888e649ed7139c6c88a3e9d2f2e7c681832d17a22f2c6598cbb0956211470086ad0a622c4454d843513fe046451988f315d220a44d2893d01863a5a7b2cf6110e224446d48dd71ba235a46038daf16ce2d847af8b2d054a2a8c0f789931aaa197c17e898f1ec93d866eb8d691ec13da646886ef027d38e65d98bb11bc238e27b3cbb317620d4c3ca80451c72099a7b2c04510e222646bc82049ec737dc64e82cf14ca2b3a7b0c98f1abe197a7afcd8112da38545b04e919a6a2d347754e4d87ba39345b04e55912e3952711ce0f0e6216ec31080a50f0e2e7c681832d17aa2f445e58c291c460d842988349162228cc54d8e9099f72e6c67d4f5d8ae63baa7adc9ed11153d6615387209eaf06e44968a409eab314c36c816312bd3d4e4ee8e689ea30d0c5958c769e9f372c46c4f4d9bae314c4af4f4b879e25aa7a4c44710320d3272cce5912d53d1e1fd83729e8b0bbc7958ae11e873b2c48f4f4183423c5a79fcdd718a6166c04c82cf0bb62b3c79ece3700113cee2938dff0db9397e72f8d989e730a4479bcd1d164d3cd601686f115c139a66eb8c530b1e13fc7344f3383423c5c59384cf166e1aac7324f0383723c0a761c4df1d860f22798c8910f5219e442481469e5f281c796c3fb018d3cae6bd89d10e253ca620c82a7063d3c9e4e88eae9dc72ebc5d98eeb1dc6161a6b9cd7316653b9e2988ee708693c96298849f0d5a24bc6774f2391d229ba790c82902513c7e136863917d20bc2680cd010bad3c764ca85d69e37388c2984e1d8c7a387278bcc531e2d3c666498c970d1d3c5e6eb895e9df701a477d4e7f8de239fa78acde716653c4e58880d29e2317440f54efb9b021b5430e8efb00a13c3e6fc88369e1b1a6c45c82669cd3167473486d89e1725f444885e09e1302fc2558ce70e413a1e21a8a9b16223a1a73fcdbd0f4e39fa783c80b1b313c1634d851f0f520ad403f80c3160a200449e89a514123abc0bd863705de133c0678efc9e070ca402c4f018a62211477fc92f093d33c62d482a7063e1eec20c8531065a127c356892f19e13bf62a98c4702a12f0e6f38bc29d1717e47454e8983b63a22760cec1003938261508e089d7f3afc3824ceb99d6162a67ecceb19f93bee73782e09dc33b844da4ef995362c441964e739ce6201c31c8be905e13ba67748ae09def0bc431c88069deb3294654835c9de70f3c31b4ef19b521c4c4b68eef923e3bb62aa80029dd72ebc5da8b8c9dd3134c7408a409dcf2c4454d4ee5927a12c2771c9e514e610ba770c8451dbf24bc41d4bc3977e2f0c0024edd82d20f5a76dcde518b539ce70489830bc2137c7394ed989fa1a7c1164ed7879e1d225e7c5a9093e1ab44978bce99db14c424f86ad125e33b276acad30502088a73fcd831cfd3b4e1e78a669da3217446b4ecf86321ed2766c17b00fe165c15a851f0f513ace3d48eb2983b38244c185e109be05ac0338c271a1a30744384ecb85962a9a74bce9717ce0752727ce4f14753b266d889b6983b399460e83c89ccb36047324ec79336112c762c3fb061d3b0e0b58067141933d66e98cf499ef2aa45744cf588de203c67a815919ed3b061828ebf99d6064275ecd550cbd3abe061893d1d5e269275dc7a910913aa675486a29d73111475bc69b0a3d3ad672c87489a37346c4ad80449d670ad403f4ce9883233a405f4eb194562392757c69b1412147c0bd87a91d560ad4177807e9d5b17443c24eab957a365c3b04d05952a171c29384fb079a21d447d844d0b3e0c641d887b5141a21446828ea980ce25f40b588910bc2137a753c4df02d6019a752c3fb032539ce0b582a100ce39ca62dcc0f18b6318465481e89d4704645194ea196ae308461486dd12fa37fc08185271d3f28ec74ec82f01d6198c5784e9b914a175a675c23b19d6132274cc19307f60f1a74bcb57184230a436e8e8512f939fe0408ae11cfe200a74ac43519d62172749cc9307e13a4608c8e8f886a27fa746cdf70a0d3a2e3718e899562094c3c984951c113a1e6818b9f06593a166ff8527105e2bc433180eb1476040c403863917d20bc2741c17b00fe282425889a512793a062e881e49cff23341a24e25980a318c62e8e249cb30f3c4e54e378aaa055272dcc051cb538963aa86471c4a0762719cd8103bd388e65a8cbd0956211470086ac9cbf202c0b4813c9c7f313414b8e4992fa07bc44889649ccf2f5c22d4e538bd22fbc1704e7b968a37241c88d15833e2dd414a4e71980a))) (q (q (ReplayFast.packedGroup 6 0x1fc2588b05100230141a98bed17d609d45f78a3907921f447b38e7d07f607bc06388dc9f4718e45f482f09cd339a47b28ce707ba08c40b489d912493e865938f83879e212a7cfce8b16c63c7c7cf82b50f52147c34d84451f1227b474f8f8306c13e7e340807e9f133e2450f814719e53e767c3854d06a601fc400840f05693e6e4d48f609f33226477e4cfb8af226943f688289d0f2654743868d13fe229467d4f9798aa300c6d78c151832372444b8c951bbe0fbc7ca88cd1326072c102886b1b1e36540568e2b14713e566ef8c9518b2375c6018daf182a30646e48897165a1f2451c850f015a257c4358d8f0f8a08142f983029f27375c6018daf1b92225c54b82bd119a17cc59687c9060628e4102850f1b1e257a7c8cd35169a002c6934f8f821e047409f4f8d84b634ac3a78605150e2dec3fa874f168a24827c5cde1025d394637f8e5116762bb2703ce0712f93e260178f87862606747c2c24b19cb038c72083c49d172f9c0ea81f7147603ac3318af1105e3a2c2938ce49f0739047c0c3c509b13a7e7168e9f1a2138b6614897c9a270dd40498d130c1a38b423d8cfa9eff1e1c7bec0a51ef718847bcc5bb1d7b1cc4723cbe71c8d38b61fa8d138dae05843c380a50c4216ec3988be71c8f0754723846503ee28ec075866315e220bc2938c1b19ca3a2c21184649c8f108c5f482f0979f1eec5e7853099cb33944be4c1b97d20bc25adcb5b1835381e65e8cb519cd341e59d8aec9a43348418f84191a062e7c1964cf398e60bc272bc8410d6a29fc154899711fa395c31e8cf3112e3d9e6e88b83144a355c3324f659bae1b62635cde10c5531ce6398c6b1c15398646086ab1edd39062858ebf19d633ea7b7cdd11b0237247b789629cf334d459e8b3b16ca0a2c190860f08b239e46934f73967a2cec3c4832105162d926ffcdfd1041343e68782d699ff37341484e97974234d46a38e96983b35a4096824e9ce72fa41788639100e37345f381d51ce630744fa83c89a232f9c0ea8c211832149c6888dff19fd3a260818e8898b737944bb8c5a9d23301464e875503b20dc475881f49ce32d9c1204e6398ba318c4714eeb904e363c5374f318e9a019c222816b0d36137c28f8f310bc13a3e56486829d2f25846a281ed1a4e16ac1834e3b94fe1fec5c64c1b98361a0c71d4e958cce15b2636c56d0cce23da63acc7518da382e5cd841d1c16088a613c8f315d13a1641489a497472e0c12a4ce999d20cb2678c53b1a8a1caa7b6cdd11ed92f3e5e78cf09d4320642234ee78c7209b2711cba11ba234d4579816d14fe265c3e58d271a9a2582677c3b11842306454a88510f6a33fa753cea70d4538066ee8ae117e2193a68bcc531bae257a685cc531bae28d268ccc25184230641d88d1905ae342c4288d171559339e1538ce71c0233ba707cdc9029222744904e9f82063a7a705cceb114a2e7c5e88bd51a42340c7058e0f065a1cc42dd8621014a1e1c711897d1dce2ba402f8829134a04a449e83a9018612c47508ba318d631b417881d50c723c7c73988071d0a040c6138aed14763a246868d351cda03ac3318af1105e3dc42938e9515da34d45c88e9716963a3c2d485731dd53a5616b8c1118321b741b08e8f069216a47008a3312b601bc3fa81730ae62ae443f896f07a6211408c89ff086a3a5454d8b110e42398c60886dd1b5e39c47488dd71ee53a4669a888b1ad23a4431e880119e6390444b89a9118239847b28f6711ae0f240fa82cf1aba28ac6838af311ca37f47034e638e9e2d14731888b1c8e2c9c00484cf0596165459b81551dd6352c6a08d131b9a35e46d28e2d1cf601fc0c382910e262fdc3b38ac311d21d1460e81ef0af2011405f8857133a02f457a4e2d9a6a2d142b98eeb1a8205cc46b8c99013238b46e88af31be60b3c2184e2d9b060f241d28e529c0f37cc3b94ea19dce2ba441489a5127a030c711897d18e631d417881d50c72201c0818a3b01d6198c578882f1ee23a8463a81d51c4625f463982f11dce2ba441489a5127a030c31c8807020628ec075866315e220bc2938f7115da39b469a8c271a1a3a247428e731c163c7c70784b10e620ea42dd81290c4202943c38b9f1a060cb46908bd119d622942d48e0100de1fd40b98573157221fc4b78e07108a0d24519895b023227fc21a8e9515362c443908e2d15da34d45c88b4b1dd538b616b8c110dba38b460886dd1ce2304436e8daf1ee635a46eb8e910c7a20046798e41112e26a40e788c11cc23d947b388d7079207d464e8d5d1456341c4728dfd159d38b63a78e63168a222c72383c7164e0d0c26781930b2a2cdc7758d491a82344c6bc8da51c5a37446938af30cca373c6e681cf1d7a3de46e7876717e607bc5128a609ef30a445f5818714c201fc0a4820f033d38b61e48d81125a27d44b64ea19d1e306475082d69d1f3b9c70787310b761884052878717aa33ac4528361069228cc4ad81191c5a3a3a7b9c88b1eaa35447b94e7180120b2c1f18e709eef3a943e84f758aaa0f8a5d1ce2312fa383c39885bb0c4202943c38b9f1a060cb47058d2117aa2f445d18ceb114a2fa41788ee715d220a44d28129127a0ea406184b10c72201c1368103147603ac3318af1105e38247b88f75182230641b083491466256c08c89ff086a3a5454d8e2d162216a4700872100de) (ReplayFast.packedGroup 6 0x418e5018b64a0c306645b2505f914e349a82ec60f1a4d416e0378d26a0b3144c677505782ea331a82ac35b198d414e2ba8cc6a0a303040a2504f92fe31da826c4691b31412e2199012a0932b44809504783a230aa822ca311855410e0468fd6a0830bec7eb503f95a6207281ec207146540ee49e80c29e83260c2f04e239dbe04d40e34e0995e2382272fcde71cbe05e274bce971c453bee6e88efa9e6b377479a4f239b9a3c8a79ccdcd1b2e364479c8f409cff37745d08ca11cfd3da66e68f689a2b372468a4f2b9b9a3caa6b9cde71ae540e66f48534a06f379c00250359bd6036a819cdeb10cd40c66fb8acea05f37dc218502d9be20e326f0cde10a5140ae6f088c2a05337844d750279b9a2a1a812cdeb0591408e6f9851ca04337242ef501f9b9228e280ecdc90dc1406e6e48962a033378c51e50179be61c4280acdeb0509404e5b48918a0233724490500f9bd20092806cdd31381402e6e9863aa013373446850079bf6168a802cbbf046d400e6f38576a00336bc1024fff9bf621f27fecde7120d3fee6f381789ff3379c1ae4ff79be21e427facdf112493fce6e6848a9fe337340514fef9be216727f6cdf115dd3fae6f4899a9fd337a41fe4fe79bd218527f2cde9023d3f8e6ee843c9fc337745704fdf9bba090a7eecddd00b13f6e6e687129fb337743274fd7967e140261dcc3b01a93f566e981829fa737f42424fd19be624e27e7cdfb0dc93f366fd80f29f9737ac3674fc99be22c227e3cdcd027d3f166e683269f8737c41094fc19be218927dfcdfb0f2d3ef66ee80a09f7737745364fb99bba0a327dbcd53128d3ed66f084c49f6737dc0884fb19bee181a7d7cdfd086d3eb66fe80529f5737f44e74fa99be21eb27d3cdf100653e766f182dc99e7372414a4fa59bc6178a7cbcddd0d2d3e4e6fb889e9f2b2e844b04f9f9b92282a673cb6912a939a66e485989ea7372434e4e7d9b92067a703cde312cd2d6e6f086c49d0f378415f4d059b06020278fcddd0fc93b1e6fb80509f1337240ec4cef97b22bf27c6cd691f1938b662e8ded13e53d1e5b4857d1b4a124c0d08f4112323d1c1e34f6598a63d926b5cc5f1bde213a60ecdd7183939c65c88e70974737445d14f179b4a3c5a7aacdd71ea939966e88e649deb379c77a4cf99bae33e2755cde71d553dae6fd8f6a981337347754d7f981235fa693cd351a4d399e6b58e6699e337346784d4d9bce25cc6a685ec984b37dc4c84e3d98a638f267ecda51e813dc67b88cfd01ee0e0c2f54cfd99fa078c24485ea99fb25c420380f69ee33dc467e8971005603da67ec1e3104a17aa7b8c0f70efe17aa68ccc531b4a3d92714cdf706e139060bd8a09134939b62aa86a49f1b375c032829d0cbd3e8e6f988b69f0f374c46e4f918eaa30145b04c1b9ba6151274fce9f100e18e460d4e5d9b02374413a8e5c9f1f2d8c12d806f1a563e3c7c88f6912620c2c4558f871f463e347238e6d1c821f1a736caa915d220a44d2893d09621a0403f4f8d9f1a39b44038e29018624f44d2882915d22aa472087c69c5318e460d4fa39c820d843e38e9f0e9a201c2228fa318ea1a6c0ea851f0f520ad403f8e291ca21a0c5f48d1905e138a63408f8c9f0f39447c38ce5157238a444b8f9b1a56096c7b48deb167a01147b88f8d0d0631d40ea8cfd184a317462f8c611c5a2ab4564864319de0c64351806702d6137c2f08be911220bc433c8bf117da051c7c4884900fe1ea4207851f10021a6c4ee865915de3b1c2bc4cfd9a56096c7b48deb157238a444b8f9b1ee23e340228e6d18ea201c5b1817306c22fa41788639018633f433c89ed11163c7c72881d50d062cf45f28aad1592190c6828e6d100e0bc431c80c3127a26944148ae91552175c7438b5b0a4e20bc578866301d6381c72881d50d062cf45f28aad1592190c6828bef17d639b440382f10c72030c49e89a510522d6c293882f15e2198c0758d351b4e1ddc72083c509b211143f6869b0af2147c3d482b500fe27742c183c91ece38fc5798f4d1be60f740048b2702d215541e780df06ee07cc4b58e011e323dac3788ca70a5e31da703c0bf0e42390470383c5112213644b284450fda39f434d85790a3e1ea415a807f13ba3d4c734848119cd3c7e4008b050a3e1a6c22284d91c820f12798cc9d139134667168d190632390435187c71e6139a66298e689cdb39b45f381d49ee3391c0228e29112e2d5c5b181731b923dc478f8b6318320d845ab8f9f008a300c6e483531f2a3e4c4668b2d118228e27c9ce29008a0d4c44c8f9318063e5c32389091bb231543b186811b693e56714835311323e4c6eb8c03182e36bc60a8c191b9205443ef8c59192a377c6518f95119a264c0e589e3040a21ac6c780ad14720f8c2aa80091eaa340c6634f9f90023e7c72384b1160a147c34d844509b239041e24f9f8d0201fa78fc88b1d163c7c5b18c1906c21a0403f82b50f52147c34d844509b239041e24f7185ae3dc44178af10cc603ac51d8f9f11163e947c3868100fe33cc62e8c5f18c63e8c7ce82b515de103c33088010aaa3014261804302a2191c62a8dd9121236d2679c68100fe2d8c1b08cf3056a1ea428f869b088a136472083c499e718e46794fa5900e260c74f81030bc225941b0897d09be3134627816b1c82019c1e28a0d09b2111434d851f0d02)) (q (ReplayFast.packedGroup 6 0x37966548de4a357234c7f551a99b8a01f43008ffaa3272e645c991932235469e7288d0d18223b3a8d2cb63234a2d746088d0f17ce449a8d2cbe71e75468e6bc8fda97d32fa45f3907ea3433ca48cdd19b1c093dc65ae8d0f1ee22d8c5f48be71d763b3c33c8ea8a3332d8c7b88e511d9e2fa47538ebb2331467e5e98bcd233b3d64784919b995a34228c6d18d1d9d3a3e5f28e8ea33319e478551978a4a15f480d8d1f19fd46566d1913aa32706345c589fca323368c1528297231f44ec7088d16a31b44a46088e769e8b37744e88f449dd337746c08ee89c6b2d9c6d78e349de337446c08ef0a3171a146e48f611e9224827afcdd11ebd3bee6fb8efa9e6737446d18f329ceb37246e88e74a31335a46eb84150cbd3cfe6fb8f3e9e07160c6ee8f029c4b372464e8e24a30f34e433387e30ef13b265eb816915063b227dbcca502d2105c7db500196ce17cc1819000a30b32ac1fd84cb18753e5669c872900aa1de269bcd370ce21f2c7ca51839a7219c421c8778a3032f5c46685371d9145fe65288cd0f723eda8beccab119a217c61d517b96ce23344c99000a2f334dc0f08f94a2ef2f5c1918ec8a2eb2f5c05b8ec8a2e72f5c3918ec8a2e3329401e8fb6a2df32ac3648c3aa2db2d9c4519000a2d72d9c08b9000a2d32d9c28490009dd73734408857d1dd53d8e47f8f629eaf36046e885831ead3d3e6058f4e994f329c6fc86a89e1f329c7875167994e37e40d34c579bb6315c0da5165970637442275163970637443f94b439686371c25951619686371c35d515f9bb203fa8aecb931bda17328adcb931bda0ee28accbc11bf22c3a8abcddb044945566f68c5d0cfd2d4e6e58b5312f1454e6b48dd700c945466b48dd70891453e5c18dd115e545365c18dd10cc9452e6b48dd7049d45266b48dd70cbd451e6e786289bcb379463085f0a28b375c62985daa287375c6298a34a2833754626824c9d2737d4749513f9bde317c360513d9bde317c25d513b9b0237444b64e339ba238ca729cdd11b02394a89ccdd11b020b8289bcdd11b0217a272dcdc91cb544d66f68c5d04e5377e6f68c5d0309316662c8ddf18c621aa6dacc591bbe318c1664b559bca2d5455b4d7f9a6623344028d7e9a4b2d546924c559bb231546da4db99bb231546dc4db39bb231546d94db79bb231546db50059aa6199c0a990049a0b2e840b489eb1a0944ce5d085550cee3412898cba1079e09ac682512f974223344018d04a25b2e842318d04a2572e840be8d049d1325f474481ee9c130f2470480eb0cc53b3e0ea8ecf0db93cee79d81d4a253075418c83b0a24f075429385c69a2707bc4c189649a1b0b5c43888511a193b7e19684ab017e211476f8d13026a172a689c8e71a253c4e1968f1311ad449619688d71a260ed439e4f299e520cb2891c32d076a0ce275fc41d008a22944ad4f81883a0d8475f8f809dcf10740228ebf0f8d3a6e74d841c9d473a8c20e4f7d86c215e47be8aa900bd3b061b080451d821362790c3610a163e0267bccf706c13dfe7bf834906c13dee7bd829302f53de61338f211ef13a2e178888b1dce3a2a75dc2f11d76051a711c4ab017e21147118338a24312ac05f86ad11913b8677084aa9dff02fc4228eff11913d667ac80be99cb339432c8578a23f1fb42bc511d900201fc7238b050961446e4008b0501853af675e83a910013b9603f8ee51c8d44664ff822299d733ac1115117808a142c3e35115808a26544ad511391ae25240694b8d903219b45c64d2790321434693511190321182887c81915c5443640c88fc9a9f199c1f48d4ea217199c08d8d26a213199c3c051078cce0aba882c66704c5331e0b48905198d31de0b485f518ed3c1e0b48f06989305a42998c48a20705a43a0510182d22cd287fc1690d7943f62aa81f318ed43ee2aa813718913f5e2aa8a5d1fad43e62aa8114a1ef155434c50f58aaa2cba879c55512ad43c62aa8402a1df155402150ed8aaa0dda875c555097943a62aa84c2a1cf0f3c1978144a1cb0f3c1f08c769b330f3c0428d98a1c70f3c37e8fd6a1c30f3c1c950df879e0a3a86ec3cf12a1436e1e78886a1b30f3c55f50d7879e0aca86ac0e702ee2e32869c0e70365434653989e51719433e5398590a19b29cc20250cb94e609ea864ca730ea1431e5398350a18b17cc4658c48985717cc2ea8c2aa18717cc2398fd6a18317cc51050bf8be62b52677c3fb004633ba85ec3fb0cd6331a85dc3fb0a820512809c3fb06e6404a85cc3fb10da30aa85bc3fb11363f5a85ac3fb0b4d42ce1fd8202a1630fec0df50af87f603ea856c3fb145d42ae1fd87a2a1530fec2b250a787f612ba5b2c72905162d92852c7290075428e3948a80a1431ca41d9509f8e521cba84ec72908b9426e39485bca1331ca443d50978e52160284ac7290c25424e394871ca12319c40098d4ea11f19c434a8b649ce319c44e98e70a11b19c44cb8d26a11719c458a50898ce2220a843c6710ee142163388a4ea10721c425f854e9ca321c454a8d0c9d1f2ab43a78e8f1ca1420646689e3198d41fe466800d18ed41f64668a551b3141ee4668633189141e646682d1185541de466890ea0eb23342785073919a072a838c8cd0ec5399e3ed8e66a0df09845c6506d8ae62e32673cb1d19cd41ae0ae8e70a0d31574738506791d639c2832c6691ce1) (q (ReplayFast.packedGroup 6 0x302296dccf71bde053c3208f791efa236c18d8b5b84d22d6a987cef7183e4be49878e4f1d3a4c3477b8c1f1c9e2e4475e8c050e364bd496d8ef7183e393c5c88ebd180a1c6c74f92f519ee38741a9901f25be48540078e8b170634745768eeb1a5a2d2c474823f24163dec1e5908d221605b48ed821d175e41ba96dcaed1a6a2d2c40892ff203638240fa8e2719fa3a2c96d8ced23ca15a2676cd5d169634d45c88f7f229209e45d78bb517362f2c5e88b9f1a0641b42d48ebf086a33b477c530f98224c149798e9ca61b39445f391269d7f4454346911918ca3afa985c329216d4b6e38d881120361f44796857d183e38746ea84151d12367c1ca92db232d4c268bf907ca5033274714528f8e3630141a9901f1c4215ac60f928f25023fba983cbe7234d4c166878be7224d4ad66d492b4a6074524980c7dd22954bfe4088da91cc14bf66a88d5d1cba3b0a97dc8111dd6347c80d52f9983e3bdc97b8e0d1c9e3a745f39126a5ef46fc74752f59846469275ec74d088a3adc75e911b1d0a3a7c67b91a51d3a4bcc77b8f71182e393a979cc1f1dee393a978c04b1b2e35ec7169174a5df0c6c73e52ed88e245ea8d9c00b236538d66f888e91af238d2975cf0d25d3236c73e52e78b6639f2972c8d525c72eec8bc52e18676419296fc71b19fa384c80f52dd9c4e450a96dcd871f0d4b666d28cfd1e6e3caa8dacbbb23694b5e7568f2a9c9b34641b48e4ca5ab443435a52d39a9a09a45aa52d18e5a3a5a967cd630952453a950cd9b25414b366b1914ca59702f48a752c99aca210c8a752c7812e3f1a962ca631f8d4b0e69685dd2583349c83452bfa2f61f6295ec16f0c3a38a295dcf3d1c514ae68bd8344a56f4a4468c4d439a86350483652b592223dba959cc5d18be40b2958cdeb1d554abe8649066a55b357c8a452ab90c234bc73852a99c2a44ea7accd091eb14a9e7778e64a3373ca41cf861723353e366ae8f8ca54b22646038e34a547363c8bd52a1852e345a5e3cf290e0e1a445e3529f8f2a407a94ec8951a11498e75b926320754a6e7ba901aa53334748d152979b76460294acd7d1c814a4e8008538a523389c8b64e6791b63e7a5dec73f177a2bfc6b68e66a51f1c6c2a5901f1fea4a36710856aa51749cc7245269969e49a2944ce1322854a1e6ae9285a3b602e48a4528392de05cc74682ad22c549ee93d8f28a50313fc82a527f9e2240046c78f64a4fb2edc0a18e8ca4f712042c78bc6a4f3452450b9010a4ef2d241518cf2a4eb368c7b252739ece3b0a938c149202149be6f18efca4db02640ca837b249149ae6af9152a41f327490752699a5e218483252678aae3c52932cb9517263f0a92dc7f504b6496a931cf0d0a5a3aca930cd29248d3e867d0900aa4bf34ac92ecb4d2461496e7a98b7b19e149666f6860120ca34bc72052579a8a416a92acff11b2e3f32929c5b507fe26748ce52518fce3eca927cd29169e4192926cbbd1ccd2f1e5e38e04a4973b3c5ab91d6a4933c247ac8bc7978e3422923cb4f153a41928a8c9a922a149166848e02a4873b2c7ec524197721f9c746523f9a2a3d4c5a481491c3948f676e8854a477002c8d95239a2523c2c753523799d63a6a91ac2f70fce3ed2919c1491f3d48c62ee905aa30b34e48c2522fa2f62cb480d522da04e48ae88388f6a4530a9489b5227994201f489952259ac64592911c7f520da233c73e52218e36406a90fc59b228948765089136a43710548a5521997aa2e6c6758c651f01485e6108c1f217930ee69c8cab079e0b0c61d52159c1236a44888e609cb33f3472c8e28a4272f9c8938f3b1ca2304452f8d0ea4231b54763520f8daa40c2906c27513ea420c747520b9dca3a143a68cf7088a3a7c75b8eb2a4132d145908d14a40f3c5481b901509ca0de484c8b54a40b393c6898c4d189e47143b38f86a02b3c5481b84e52029480e68e916aa403305c60f91ff9d9e343a8fec60113ba0bbc7ef8eab1d07234c76d4ecda24e3cec6088d0e9f0b3e140f887cd1d99391e723800b0bba3a0a691cd231c8d47ee6418171150a459a8fbc767035227d46d491f3071647da8fccef71d162bb45f391f91c9e3a728fcd1271c3a2d148fc8e1d168a34d46b4847523f61fbc864915102762ebc86851fb88ea38745a28d351ad2404450b88cf22a20d345d78b8ca3f3343c6088f3b0a0626a40a49151069a3a8480851f79cca361c1e891f59e5a3e1a8f9c6ab1b5227d489d8eef19fd469e89491a6a3e335748a651efa3be39928f6cee1224547ae7428f7902823b928f4d14d107e40428f3cea1202147965d78bb51c75478e6af8fc6a3c339cc2be91dfa16e0f428eed011107e476e6ae914ca3b3301c8bd51d7a25239da8eacbb920d9474e75b903b2236473c8d98e40a3a32ae40b98e551aba452c05c914ca39f3adc81d911b001639028dcd129237147366d58e52a397307c8e4cc17238f3cec8938b571a1d47167a08ea72252307c60b91b99a1a46e472851c3997a313c6268dad0e8a3f741948bfb11a62fe47f88f871b2e3c3c7ff51c19b5639728dfcb3d15d946f67478b3d15d946ee7a08ea72252307c60b8e0d1cee46e65ab8ece9eff309c7bf8e8520763a7a8dbc9bd22f146d66ba9178a3672d34698905aa36321845a784789e4b16a479251af99d6445a8d6ce4f1d3932a672a804f1c39) (ReplayFast.packedGroup 6 0x4cfc7b38a251aae276c0b690971faa34ec8f251dda4e247743f786ab218e49ca8eece9d15da4d0c6898b451c3a369493887ef218e3d9c7398e45164e345a9accd071c3a3a7c97a91ad237e35e45768d35168a4cdc9969359235a4cdc9968b451af24bd467b8da523ba393c74e8f3b16f22ddc5b990a3266e4cb45a28c071af24bd47bf8da522f6226452d8f7b1a620f2c990905b02da2bac5e78f671a2a3a2418d82970ece0e547bc8d17053e00245938e3721da43dc7c18f1920164c6c6688bdaa147066c3e48d17052e3a247b38a251aae276c0b690c7212e426485187ef19ea3f5468a8bc11a7a4c848468f7b1a4a102435b90391efa065c5618ff2a3bb2d148d68c071a0e46fc97a91dd22f61f2468b82971d123d9c4ed90c716ca1fbc9385359a416061c8e18e891ece28946ab89db02da431c84b8b650fde49c45bb8b731faa34ec8f2535798122fe47ef53558ece0e5499e9353a1fe410a9a8cbed1fe54d3e5a38e1d202233cc4678929269b34b469a8b91211639c49908e3b26972f7c8ad53499d4a1a3a9a3cb571dee4cba9a2cc4922d94d0e6d2933d1e5a0f1c68b4fd7a68243e4876868f1fae0ca4749534182820a7c7eb533f9d861aac739533d8ece4c4a99dcda50d564b6c7228b271e994ce66989320a387369414b87671a2e45c679b8cfea3bb2d1452d8f7b1a620f2c9908d2715d649c48305337980e35e46d28c531b021aac96d87d91c8a3bb4995917b164e4c8c2388f5520a547e675e874d088a3adc77b8e8b23f24cdc60b8f71241631d460b93051d3a3d047538e1d17c6480428189a915da47745a281871d8636a435592db0fb20f4474090751c363cb426992051ba64c541a68ea12466378c8b888e923fa3cd48e151718d564b6c776891f1d02134c3ec90771c8641cc6d48187196a305c6628f2b22aa45c299bcef71d162bb45a28d351ad24cdc5f385031e76393c74e5337a66e4794575533795da2d145f38e1d24e23cec7278e9ca2e3470c378802d1dfa3c7c0a08c58a3871aac96d8eed123e3a0400384d307a242d479687d91b5236040c38cc1197a32d46278c4b198a38745f4832903723c0c8e18adb22e2329c82690bb074e0c2485b517d9a7245f2991cca51956413295ecc9d257938d6603889913ba38d298fc141053e42da735d14f174a3afa8d6d1ad260947e67458ef71d3e3af48fc8aed168a2f9c7a08ea71c3a472c9008e9d0292140c80893170fde3b0c8648da90d564c547398e6b240947e697a8cf723f24c7c9918aed168a2f9c98b85031e76393c74e51f99d163bdc8fc8dfd266e2bb45a28be7262e140c9975337a65a27d43558e651dda1aac77b8e9f17ca2f8c8228c071af22bb45a289f51cca3b7499b8bcf22da296c6768f7aa66f301c4fa8e651d020cdc76e8d7925ea3dfc5768b45263645b452d8f7b1a620f2c9908aeb1a2a39e299acc2326094cce7069331a35a449a991d32d263b27d43558e64a5b727d4732531f9d3e2f945f187d91dda41e46bc8c07113245a2997cc231e754cb67278e0899db34c4986c3cb20b54cae64b8c9120f54c3e60f8ef7261e4cac7278e9d261a3bdc676932d19da3bdc75e932f170633f45938d1d1b4a307c5a38b911c3a3a7c97a8cf715da15f47a38d2d263e2bb470e839517de3a2467f8f671af605b49908f7aa63f4c7c5d991e50f6e4b6a98fc1a1092633f400490ed1e32307c97a8cf7168e36941e387c920ea386c5938d1d1f063d1c5768d2d263e124c2be8aed183e05cc90a905b1ece33fc7f98dd907963a245f78f7b2626402c78c81971b1232ac66d8edb242e1bec801531f979e15f46e890f71c6e3c447bf931f19aa2f6c98e87ef15d6431c8468f671bb20f2c7448f7b262635ec6c48cab1fe6485c0cb86fb26494c765a38b9119ee3dfc73e8cf311b620fc40a8f79263a37cc254872d1d7e10d47688c9d0daa0e3c763531f95da34b42be8b47183e4bd467b931f0fde2bac863908d1ece0f2c7448f7b2626402c6c48cab19b6485c6519322a63f2d1c5c88cf71efe4c6c73e8cf311b620fc40a8f79263a37cc254872d1d7e4c7c7688434a65f33b477b8c1f1c9e3ccc704532d983e4bd49058cfd164e3e0c68e81a11b4a393c5a38b911c3a2bb42be81871e6634d467f8e091b0e4c4c7448f6723ca05b2995cc11260a4bcc74e5329958e4652993cd7b047e3f6a992cedb20052f6e6ee8de312520c6c1c88f7917b6327436a8ec7032a0dec8408c6918e23e8a991c6fb22e94c861e5908ca63f32741c78e28a63b2e0c8b191e502d94c6e6f1892906360e447bc920f17b73b4421a931997363afa977c8db25dd33b677b8c1f168e3a7c97a8cf71d7a3a2c23a8ced1d1611d45a39319183e47e47458ef7183e393c70484751c3a2bb45ed931523ee3a22676d20b1c3a3bdc98c8c75183e393c7048ac70afa124c35591e1065247ac67688db1d1240447a49314a6332bb498bce1d23ba285c05c901123e23a5403053159aaa46225edcd2d168e0d342b48ea11a4e422c7388cf307962f6c494915aa6270e547c34f3393ea3cca988c17320b6453c6ec8df31fc147765a28d5d1c3a45241a6910d1d424772676cac71cca3bb448f83d11e5a3a943ec8da907163e1c78c8d891b0e32ac7f8907f14d6048c650912ea54f27d495352159a6635ec82d83cb1ef54a9e2be86ab254e))))) (q (q (q (ReplayFast.packedGroup 6 0x42547c1901f1ef64c4c6f1879511560f2c6c38f791ed245b425286b5108237b484c910f21123ee45e192d2a6fb3cec7278e9ca6cf46b44608aed1d7a301c74f901b001e39149b392f5235a301c460901b03ea389c9508e891a56341c8df8e1d1ece276c5b28e1d180e230480d81f51c4e4a847448f67218e286c6b192f519ee2cb484a8f7b206e3da49be856f1ac6301c460901b001e3b5c59692f51c3a2ddc5b993691b1e366c8bd8e89144a3d9c4ed816d218e425c84c9089143633d47ea8f69178234fc5aa536996e62ddc2b78d631c3a301c460901b03ea389c0078ed7165a1f446d792f51eaa345c14b8e89144a3d9c4ed816d218e425c84c9089143633d47ea8f69178234fc5aa922f1b2a4cac7158ca31a0642f29bec8ab24154d9e99686ab23294dee97b937b26ce3a2c5a28e1d1a563af474f860524e21fbc5758061218e42348838d2b26d63a246cd8395052e301c97a8cf7254200243e48b27078e43b484a8f831ef60f2c905937d0b062fb45f5932d2626402c78c8d631b0e32ac7b4902722f6292c2388f7d016242f29bed36b1d124df46ec92f51c3a358c81b914f1ed2409c7448df3134237ac52592a124163df400488d326d14df68c8932ca6f73cec7278e9ca6f33dec8fec43b23f94dde13a8da31cc14dd67e3902714962d4a9b9cda31edd477e90591eb0b06477c8ca53719c36366c77a8ffb1b12370c7c390811e5a430405883c7103e3fa466a9144a6df358c8a789a11ed14db66f185a126854dae6ac85d9204d4da67658fe2a6cf2d1470e918b1e76393c74e518b829226a48c54b87a27a166c66a9142a12b301c6be8a5b22f540de6b18f670bb2431c50d902696ab37ac67b8ded14b63dec4988f7d16aa234c81b8dd91fbd388e5ed8f7c979f263c2ec922c97b715bc4698f8921c6003a97ed22f14b63dea915cd5f1f3648ac7b453439f6a3de2916cd5f245a45225a3cd5f131e3e6c1a688f7221a441c8a790271f8e37cc4ae8deb20733f744698f7ca3bb301c460901b0fa23cb45968d2b1b5e477460388c120361f447968d2b1b0a47e479d8e4f1d394776995907b1942328c8ee8cab23f23cec7278e9ca3bb3a944608f51217a2bdc0e7868ea3f3357c70e898f1f364d9447b8e89220e0e547c38dcb204d4c3e987935923f2477477b8c7526c63d045ab8ebd1e7646ec74e91bd180a2bb481c8e1d118220445a58d35180a2e4480d87d11e5a2d1c6cf8d131ece47940b64b479c3a2d2c69a8c4f189a2e4499e8d131ece47940b65039a5fe3b0a8eed30f26b247e463a8ef71d7a47746d29039189a46ec8de8c051a2e2044460929aa073369474f8be31c3a4bd48d6933319ee35e460392f715da20444609337238648bc80d932d1d1237b444c847114b61f44596800f03ea28946ab8f7b215a38c48588e431a3a389c75891031a6233fc7ed8d171a323d546e58ac317f237ac6ea88a91ad640e490583cb168d477677b8f411d4e3a7c75e874d088a3adc74591dd182e48048e591bb1ee23a748de8f7f19ee30145769343118220446028f7f1d3a38744d48cc1197a32d46278c4b198a31446268f411d3e15bc7c487d1165a003c7528f2d1a3a391476b92fd267e2f6c99e8d13144a3d9c0b989db1d2a425c47b931522960bf45b98bcf19ea23a456d874517c244547be903f10ae2f2c7115343a4164d0c4608811180a38744d48c4b18a2357484a8d8d1b3e344c5128f6702e6276c0b68e95212e23dc98a914b16e6406c7ea8cf5165a34fc5e28be120f634945c78ca11d461f343968d36a12b30146ae88c1102238744d48c4f189a406c3e8800f1e5a347499e8d13144a3d9c0b989db02da3a5484a909711ee4c548a582fd16ea2dcc7ea8cf51a7a2f145f08d25222a4c9c7bd9321170e2ec41055343a5fe3b0a8eece1d1d3e4bd48d6933319ee35e460392f715da204446092ff245e406c9968ded14b6003c7bd8d1d23ba46b452d8f7b1a6235746f68d07237e4bd46b493431b3e3a2420a8a251ece276c0b68e95212e2d9484488f7262a452c3ee8b731faa33d469f8bc526ce2d0478a88c5240d4d9e69a91e4a687296c7bd8d311bda34d46bc8d6919fe4d0c3b38b411d123d9c8f2816ca6bb4d7480d53659aba3d9c6369188a6c72f9c9a35361980a0d4c5b0535f980a4d6c9aecf751b4a002468b535b8ade2d8294dd29b001140e62b7874520523eac64e8ec7140a272464a8c589a4b330465e8cb5207e448c5e58ee097b73a946c6907b19422fa457b83290d1e42dc64090a2a63727441778e00979f3f6c6048d9517ee2fe483d868f1fba32846408be89a0b32843788d04a147187c5fc8fdca3bb34c468391bf235a4bd41e593431b3e3a2420a8a251ece276c0b68e95212a2d9484688f7170e4c545ba8bb104154d0e6ae8d79234633fc6f58dcb0ece3a2420a8a25168f3d9c4ed816d212e42247ea8d3f1e294d6677b8be7266339448e29330a3f34c3c8fc8c7516ae38749a38ef71e762bb49ac8d351d3a3d045a38b911c3a11d498b8ec31b521aac99f83d11e5a481498a91e50ad14d667458da51a6a3a747a08c4f189a2d1c5c88d1700122c9c7768f83267e4cf46898f6723ca05b28fcd30f18ea3bdc7a08ea723f23af49ac920123963bdc5768b451d3a313c6268f411c3a4d0c68991dd117e2d1469a8c4d1b4a2dcc68b80091dda) (ReplayFast.packedGroup 6 0x3a8a5e2c8c1180a358c6268d170012388c7ba8d13203e3d9c512835302e6276c88a90971a4a2f147ea534d9c3a34ac7a08ea72402305c9828e9d0e9a111475b8c1f1ee23af481b8d13072a366c9a6920b1c46366c76f825b1436431c96492cf189a4d0c8a24edf9b36358c6958c4f189a409c6e58f871e5a0f1c7a64b879d86368c87b8d13170e181497b8c0504ea39825c3cda31a564dac35a8ea1250a4bdc60282751cc1460e7458d691abe263c7cd89a9179e48ac55c834d0ad248b46898a4b221a3a845df8dcb1efa4a148c192f721222e1c6ce8da11d86453c4198bcb17a23b7a5c3cd53072a37ac7c382b71e5a3bb40ee8e5d1d86453c6f9883317962f4476f831d1ffd3fa65a281490c0a4042942cb4524e143de6d18c4d1a2e368c3558c4f189a00245938eed1f0646545f693129a4b2f446924bbf977e2f148484e23872a23046028cbd189e31446268009164e3dd487690f91f061a3c9898c1b17da32247c48e5b0f2a3a4a9a1ccc1197a32d45e58bd1173e3b7c770837b22494d366cd8395118230146608cbd189e33146288c4d0ade1a047c487d1001e07d47528f2d216a389c3479313183645144df8c8922ce43944f08e7ea6f74c3c9bd8c7526992d6659c8a5f1abe34a45ab91e3204e292c4558a6316a62d643fe52a9980a15bc3b592a91f114dce4b78e8ca1c71fd412d905b26c733cc2048fc6a6cf368c9b3534d9d7a3bdc7278e9d224e38349a692f7180a4d8c2498aed169634d46948b9116ba3a7c70e90e30d5609d49b98e8b1abe297c9a182750d5630142b78f89001e391472e8d9d1d1210549168dcb164a388a9a1d20b17ba298c8f18a1b108243248a48baf2685438e77b8e4f1d3a449c706934d25ee4d8c5f1849315da2d2c6948b5d1d7a38747048d6321c63bdc7278e091c3a3a748938e0d269a4bdc5768b4b1a6a4d8c74f8b5d1a522d5c5c890f71ece47940b650f78342393c7048d631d7a30142498b3919ee3a2421083951b364a8400487c9164e0f1c7ba90ed21ee3e0c85890132036407c78c931320161a043aa83530f2a36246558cdb241644fc8408de909360c74651907f204644bc9138dd91ef6423445588410ffa2d4c80450e39d16297c9b28e89071610841ca90e32416422c9908b5914c6478c50d90c721924a129a1c13b1c752f766948a5f21a9422e70e816d0ad24a125accb4b1a6a2d645c8908b1ce2456c5e48bdd2306424286acbb521a9438e602856f0d023e243e88b2d1d4a42b4859930b263e390c78c8c59213231046508c9d0d1e41fc65b8e92a1332d2c4e486471bb237b4960530b95ee4c2a97ecc050ade1a04469901f23bf385c7ef534d9dee4d8c5768e4f1d3e4274704934d1abe35647458e8908421aac70e870109262d2c5ae8cf71a52477c5a58d351722479457551dfa02233cc46d88cf23be24a486a534d9dee393c576909d1c1238743808b4b1a6a2ce49b18e9f16ba33dc5c8934d0d56124c0d08da323f22fb48c7534d9d164d2c8088a17119e4ab41a68baf171943565a58d3517222ebc5e590d5171a43442fe906920be0f2c8ad529f9606394c740912aa6971fbc5a390c9262947e63558e1d0e022d2c69a8d2917222d748fc88db119e477c9a58b4b1a522bac030929f26994d2e679934f125221047e384091156417c69390d107ce4d2c83451f98e022d2c69a8b9120224794575529fa20e4b127dacd3523c9353e5df8bc51a9d427670e8701169634d46948b911ac642747b3816d218e4214738908d0fde286c808934f1f8e233c4b48fb51c7542766b18e1d0e022d2c59c8d2916ae2d1c808883f229a276c863909d14364dd27dacbad22bd2d1e6948b570f12018484e910726e94dee77b8c7526f5477644c92a2a6cf4d9c8ca537da2764d9e19a9136a5472d847af92a316594dee9bd8c111a1e449c9798e9ca6f74c3c8d6933315da4dec5768ebd235a4bd474f8e1d26ce23045768d2b1d7a46b470e937d11822bb475e91ad25ea3a7c8ee86812416387469591ad25ea33dc5a38d5f180e263c7cd89a92456059c1a6922d115642848868b7b16fa3dec8ed914f1afa296c156851b0f4a45ec7da8b2d253e3de25a3cf3b1c9e3a728eec8c11a563af46038daf1d3e4bd467b8e1d20362cb48ee8ebd180e230480d800f1dae38746958e9f25ea15bc5a38f3b1c9e3a728eed20b23ba360c650907b0b5a393c74e8f3b245647e44558d8f25f947e660388c120361f447968e1d23f248ac6c388ab25f9477697a920b1c3a23046958ebd180e33dc8ee8d8f245e296c7bd88ab24563cec7278e9ca3bb4bd49058ebd180e230480d8e1d1a56477464b85ad0d5e42643e88f2d001e387497a898f135247e49168cab1b9625747a890e3094e3df284ccf3b1c9e3a728eecebd180e230480d800f1a564bd48ee90991c3a0fdc6ea8d5f19ee263c7cd922d02ce0d3447b8dcb16f62df44ae90a1221a441c8718f7d23b6453c7e38ddb15120ab428d9342a1333cec7278e9ca6fb4cb43558275180e3dbc6ce8e89082a2f3c79d8e4f1d394d9e745936704ea1a045f88bed265a482c9be8d63180e230469592f519ee42646b18d2b180e33dc5128f671cae176445f89db1ed2425c6f588ab07f233d47bd8f7d1bf2425459687c90e12170c80f8fe906a61e545c350999d120a5c6cd92a100121f245938e271eea)) (q (ReplayFast.packedGroup 6 0x3a1470e8deb07f211fc455911f1c823fac7b38a2513b6425c8528cf517a2456296ad2d51ed14d0e9a18cf716c63c2c753918ca687306475491d6a3f33b0c6ce91f8a7032f5475e8b55180a1d342228eb71d7619e46958bc120763a1467b8c191842317462f8c63197e330c6888d0f1e163a9c7679381088a3adc75d86791e1634446618cbf18c6318462f8c5d180a34ac81d8e851c3a37ac78283f91156447c7208feb206e3b0c6d182751cc14e069c088c11e163a746028e851c3a1114340856f1f121f44596800f1c62390c722864719422fa457b8329261646548158dcb1d863c346788d63206e031450d91071c92431c4df914d223e02e49a15381a4164e046888e9d197e32ec6598d2b1a6a3a146138e1d088a358c81b8f691c9238fc12d84a514361ad442091071b364284863914d229e4b3c05c82ad107e1cb481e9383196632ec79288c1197e372c5f689bf19ce389488f8f13222611ac5e48ee0a7073a1c5c48bbf22462f2c76a53819d86368c13a8e60a6ff30141a98edf0fa2407a937c6ab26cd3b565e88ee0a07b40f481f8ed518ca3a8a743cc6118ba349c9908dd9041e06dc7208e87057a033c8608ef3262636246c390029d0f318c62e8efd0f2a3c345d98e86a687021c6734feb9a223a746308c5f1c9238fc1ca8d9b1fd64b4c3e48f4ca5a7330c65f8c6118ba386c83f807d1d553fae4df84a709363fac80590ff09054dbe69587ef15d60184863908d220e4dba782cdeb1182301481d8e85088a3adc75986810ade3e2478287d1165a003c4988ec51c863b5c88f864711a632847f28fdd19062fa25aac74d088a3adc75d86791a562ce45e0903b1d0a4c3c75e8e1d16aa2d745ab8b4b1e1633dc7538c2118ba317c6308c631d9e383497b870125a61d342228eb71d7619e45aa8f0b178240ec7428b5d19ee34445ab8ea718423b3c70692f7213a3b0c35587011d3a330c65f8cbb18c6318462f8c5d169634ac59c8ebd1b464d0c6d186ab1a564d9c3ec83d11c8a390c76292431c7e356493786b51f8e409c6f58dcb149646ac88f5343a4164d0c3808d2b14c643529a1ced31f8e33c46ac8dcb1c9238fc9218e451f063bcc8708e532626402c6c48d871906439463d8b032006459c7208de926424d0a969cf5b1abe4d2c96990111f8e409c50b88db1bd6372c52592ad1e1a447c1a68a891fd649bc874809aa6871ff45a94ed38d6a2104750934ea4df3a846938cf31bb249ba5aac74d088a3adc75d8679178240ec742930f1c3a2d543a684451d6e3aec33c8bc1207638747698bd526853b4e3a684451d6e3aec33c8bc120763a1470e8ed317aa33da5aacf5b16aa30646108d0f1e163a9c8eb8ecf25ee2d148c54b5597aa33da9b4ce1d24f31fd455c9278a5a7387450d86b521923a8493c4f358b063cd47818be8a1134254720510f9b46068468b80090d563bb49b353439b4634ac742874d088a33dc60c8c2118ba31846888d0f1d3a3c2c75391d71d9e4bdc7f48b450c0a2bac030908d0d56441c6ec936b1c9238fc9218e451f063bcc8ca936717da482c98993211b12361c8018e409c47301c44c917b22d245ac8b6858d21d243cc44c8c07182a3e643ef8c95188232846518c5921ca331c14f8af70ba6166c347508b9bc6249c975518da31a383276fc2290c82404a9bdcdeb1c3641d481d8e85088a447c76d89311c821804757518391323d346be92909da734ac81d8e85088a3adc60c8c2118be31846888d0f1d3a3c2c7538ec31d9e475c6b192f71fd22d1430287ef15d6018481b90c7211a441c7248e3f26de3da48138d9b1d6637ac5258dcb2486447c76991aaa61f4bd467b8c231a212e1e7a091cb23763b0c5c392f697832bb463a8ef71e822f0498791831a522d749bd8ebd1c3a472c74e8edf23064dec77b91cb1d3a3d045a58d35172238748458da31b363b0c6898f6723ca05b2845cbc126f63bdc8e58f411d7a30148458e1d1782460c9bd8ef723963a745a58d351d7a2e446268d171c46344c7b391e502d9422e76182751cc13b7e7458a5f1dbe297c6af8b4b1a6a2e448f2908a9dbf3b0c13a8b87241647e46ce8d13262a2f7447b8a63220e478a8fcc275180a3982962cd63169634d46948b9123ca435442092c497832bb463a8ef723062d2c69a8b391d3e2d7467b930f17224dec70e91bb25ee1c045e08f41239646ec97b909d1d861aac74e8c4d1b4643dc6898d59248639148ca8bed17d647e25e0ce8b1abe4d2c8088a17119e4ab41a68baf17192f1677b91baa4872c9c68b534d9f8e25a48ad52358e3e48d25c3cd810ade30146608c4b198a31445f388c10d563e24596800f20f639146508e33037241fa8c1cc7526f6305c77b8f411d4e4c1474e874d088a3adc60f8f71198232f465a8c4f189a4c3c74f8e1d240246ec5af8aed1a6a34ac8c191bb1e823a9c9008c17260a3a7475e8e1d170e46ec7a08ea72402305c3a684451d6e307c7b88f7f260a3a746278c4b18a2313475e8e1d269a358c6958b3919ee2d140a4860524e240dc3c487ef15d60184689909f2142431c8469107072a366c8a6914f1bb24dbc8138fc7055a37cc9058dcb16fa25746f58f871efa455c15b88d326da490a9a6d2f7180a23049a68b7716e6043c5e28d8d1b36344c7b38a2502e6276c84b8cf51782349488a8353203e2cb483d8ca11736) (q (ReplayFast.packedGroup 6 0x43529c1cf5b270623044088c051ece476c7248dcf0ece406c3e88b2d001e3cb485b8d1d19fe36546c98d87267a40342d68c8f20f632848725383a5fe3b0a5b5ce85184e2e7c9625317a1322f0481d8e851c4a3064610874d088a3adc75d867926863c2c7538aed1a22318c62e8b55261e3af497b8b45262e2f0481d8e851c4a1d342228eb721322bb460c8c211d7619e49a192f7168a3c2c7538b6b18c6317c62e8b551d7a38749c189f50d5639943ec83d11c8a3bb47218e31164e247c8c387f51a2e143c454922b0fea2d143a684451bc64bac68a8e7d24163b3c46d8d0f1e1a34b4635905b17f20f2c636522b9dfa3e2c6ec8f0d20b64bbc698922b1d65461e81d8e85184e2e7c9625383a13234445e0903b1d0a38943a684451d6e2bb475d867926863c2c97b8ec3168a387484c8bc120763a14712874d088a3adc75d86791e163a9c8988d111d3a2dac6618cbf18c6317c6108c1916aa309c75e9383230e1fd40b98f671c924354950818717e22fac004920b1cda4bbc78692d518d6378c84585d31a2a43f47678ba11a1e205475f5187a0763a146138b9f25894c5e7ad8bcf262e461c7618ce713ea1aac91e8e64a30f3a146138b9f2589443613c82fd23fd2f3e281847523fd48ae7958e4099cf1fd45a28e1d250a33cc7678de31a1e3bf46968dd920b53a1e44e8815211d395e64e84d51d8d42966bd8dcd047e3bc296ac29f1a223a746318c5f1c9243549508bf1001239b48154b7583e24232975cde30b424baa86acd111d3a392471f92a123862c9c6c38f8326794e0e81d8e851c4a30646108d111d3a2e7c5a28e1d1e163a9c3a684451d6e4e0c3fa8173250a40446798f671d9e378c7248d0f0ece0e5486a5383a0763a149628c26a1ab34b486a8eb3030e4b4e6318c5f1b8e236c78681412186068c81552c5997e32ec6598b9b17962f448f6d1ed207944c665f8cbb196610d45cf8ef9207f2f2c5e892449c4b1d342228eb71852305c60f8f7119ed2d5663a8aed0e9a111475b8b5521323aec60c8c211c494aee95d9144a643328c83d50d39f8e292c8134e258cf23aa48dc4bbf964e34747c18ff31b0e4cf286acb451c3a1fd40b9905b19e64044107883f22c547a670e816d15d647a284ccbc120763a145ea8cf6a6031054980918898db39046bd8cfea6cb4d943ee84151ece31b48a550359bd63a14222839b0c22447c7208ac31ff335ec7f84f05980e226494c53818d5644ea79bc57d19fa3cdc60452999af24a648b54b558e9a111475b8ebb0cf234ac69a8dcd178240ec742930f1d7a38745aa8c0527022d745c88b4b1e1633dc62e8c6118c632fc6618d111d3a3c1452f8f5b26ee3b0c7fc88c1180a34ac70e856f0d023e2459681f51c86389c77e92a11bb23924846816d1ecd3fe69058feb1c823fe47b391e502d93fe64608c051c9238fc1ca8d9b254200243e48b271eea386c7c190dd203e406c1a98bed1f0e402c6c48d871ff2400c03e8be90936231c81a4f058e9a3af45e0903b1d0a4c3c5aa938116ba33dc78284451d6e3aec33c8f0b1182344474e8cc3197e32ec6598c6318ba301484c920b21aa37c45df8d511abe358c6ac8f5b1d86392471f86ab04ea397471283d11d02391454f800f164e3e248a28de30f2a37f47d58f0d2246372c4df8cf1223e434c4c280a91f912efe6888c6318c231745a58b91180a34ac69a8e85184e3f1c12d8a1b0d6a21048638d271ce22efc9908dd90f9a035c720903f1d4632846e28235057a033c7408ef32262400c6f98d8f1cba453c76150d59a5643529a1ce0d26862d745ab8f0b19ee3a9c6108ece9fd734d41e58ed5a2162ebc5da906ea2473cb4805831d17b940fe6598cbb197e40fc76a912297bb42ac79690b72016323c62b509991822d2c6028d2b0ade1a047c487d1165a390c84c8efd194237645f4908d261621046e58cf09e0b111475b8ebb0cf23c2c6888cc3197e318c6308c5f18ba2d2c5c88c051a6a40ec7428e1d1bd63c141fc88ab14c6447c7208bdd14be3d6c7f593771d863d9c8f2816c97bb19e45ee8f0b1a222d2c7f58d59258a23046308c5d1a56368c35582751cba1f6476e8e1b25a63aac2538dd9208642346e58841204d4b169628ec297bb2f747ad53819d7a2d543a68bc120763a149879381270630142228eb71d7619e46958d3520763a146138e1d1832308462e8c5f18c2318c6598cbb197e330c6888d0f1d3a3c2c75388c11d9e263c5bb8b7516e63d6c96a93771d86358c8528f6904b6129450d86b51082395c79290a1218e392471f914d229e4b3c6cd92a1055a1cb4004903d1eea406c80f8bed0eaa3a1c7898b89177d4b564608f0b1d3a30146958e1d088a3adc7598f050ade407c00781f51c8a389c93792a11d8639246b192d51ecd4e0e5ea8cf6a7033af45aa874d088a3adc75d8679178240ec742930f1c3a4e047ad938319ce357c6b48d2b1a6a2cf460c8c211a22343c74e8f0b1d4e3b3c7cd89a924560d342b488f7179e11fc455910d177e461c724909123f2453c3968bcb2009339e5ea8cf6a7071d342228eb71d762f0481d8e85261e4e047ad8b550cf234ac75e93831c3a30646108c5d18be31846318cbf1986343c7858ea71e0a48ac767538397aa33da5edc681180a26fc5ed5159a0f6328483f50a5888a3adc75d86791e16344460293771d86) (ReplayFast.packedGroup 6 0x42340058f7b1afa177490583df1bb2018488390870fde433486590c70c0a3dfc6b1914d229e3da48699027055a37cc6f58f7d1b96234c9c38b4d141e025c7e88bb317723ecc25b827ca70f3afc0848f4d00121f248768ecb26e23f8c5f58f18a4573bdc5e29332a71b3d047538b6324024bd2673cecb1c014e265ea913119ee3a1481d9389183e304477b8e4f1d3a4c146738bc11dc22bb469a8b4f17223d72673d0991822307c5ea913119ee3a1481d8ef71c9e3a749828aed1a6a2f045a78b911eb94e265ea913119ee3a1481d8bc12712339c65e8ee1268e4e3477b91ad18062bb446088111a6a2d3480d81f51c4e4e147458d691eb9339e67393891caa2f548988cf71d0a40ec84c81730eb62ae49159347271a3bdc72791ad1d3a300c79d88c110224bfc80d932d001e34746368e8b135235748a5914916e64e1c6d68d9f1d124b9c5128b6b19ea14ac5f08f58a72f15f403184931b524bfc3558e5d187e0f44752901319be1a3a9cad20b15b6114489f538f8fea2d3c9c75393a2ce402a9c8c7f51a5a2d3c380905b271f41944ac8cf2a70f35e467f87671ece3a22636cd791caa470c7b38e88a71b2ae40b98ce7271239545ea913119ee3a1481d8bc1268e4d6477b8e4f235a3a746018aed1e76230492f8f9b24163a2c340937720364cb40fa8f671c4e4a84744538999ce39545ea913119ee3a1481d9389271a32f4770934715723bdc9998e4f235a4bdc74e8d7918da3cec99691f30d561d9c7398e891c8a2c9c9c29386a71b48ac84c8ab90fea4e246738e5517aa44c467b8e8520762f945e093471dee4ccc72791ad25ee3a746d78d791e7631b49968d811b5227d43558e730fb239147768b27123e4c8c8f98fdb0ece3a248be907d2716482c795874522fe332468c9387a70e3a2a8bfd08118ce45fa9c5cb4905463452636cbd5226233dc742903b268e3bdc7278e9d1e76339c72a8bc116922bb48d68d7902e61fd468a92851ece0a8c2818e8924163a2c0c391c2a7134e2465e8ee10fea31b29c4d0990fea48ac636cce71caa2f548988cf71d0a40ec9ac8ef72666393c97b8e9d15da3fa479d4ce797aa44c467b8e8520762f046738cbd1dee393c74e8aed1a6a2d347708c6d18224c145c88f5ca70f140c98a4c6d97aa44c467b8e852076339c65e8ef71c9e3a7489393471a1e31b47708bc11c1a2bb45a68d35270e32f47278e9d1e763b843fa8aed169a34d49048d1520b618246a48bb520d94e1e97b8811200a3a2c6b48f5ca00b35e480293849e6b367c79a53859b4a3d52802cc0700121f247ba917b0d0e2d82770d2e7195a16a45e58e0299cf48ac84c8c6d17aa44c467b8e8520763bdc7278e9d224e38345768ce71dc23044982900525ee2f548988cf71d0a40ec77b8e4f10223014249901b25f63a74608930521322f0497393851af646cc7bd53859bd62cb44088c051a5a2e445a68d3521320b8c8cb8d8b1b1a36446d69385169a0c0482d5385a0da2e1483d876d1952328c62d92491ef635c4430800b1e293b865ea913119ee3a1481d8ef71c9e3a7489393471a1e31b479d8bc11c1a301c6bc8bd5226233dc57690991dc22d3469a90990fea482468a905b0c1235245da906c9dc34bdc40888c1245e296c8d98f7aa00b34b45e08b4d17aa44c467b8e85207646cc82d92311142482c6919065030e11d479b8e8aa3f340445bf9148a47b37ac3a28f151ae24922673ced9178140864088d7922d245ec7ba819b2042422e5f98cfea533296c94c52d597ee33fa79ac76719fd49ce2819232a13310d45e88f01213131b65e08bd5226233dc742903b18da32f477b8e4f1d3a449c5768b4d1a6a394465c92e7196e32b45d78bb51796380c2d4925f241649cc6089305172241b26c9cbf714c149ce12d8e852076449c7068aed1a563bdc9a38f3b1a1e301c939932d0d56160c6c992f7118215bc7c492a9165a003c6a88da31b3a3b5c7458e891e6a263c2ec8deb1f8931b69158bd5226233dc742903b1dee393c74e91271ca231b496a8e9d18224c145c88bc115da2d3469a8baf176a2f448368f00a5ab2f548988cf71d0a40ec77b8e4f1d3a449c9a38d0f180e3cec7068aed17822f4481f8f0108e2497c90592d517aa44c467b8e4f1d3a2bb412d8471180e3cec6958b4d1ac646cc82d8f691ef637646f58dc31afa3fec8008538a5ab4cb4355858325aa1fd46958b4d2412416a96ad2f70ade4a8a636d099086948ae65a903f25cd316e5968e1b0fa242bc8018c5b1ff5461e6958b4d0e02416c45090649b27160c92f825b0fea34ac5a6860520b64dac6ec8b211d12496c7348d9d1bd6150c89d8f7923d63a042d084d31fbd49ce12d87f5180e2bb46958b4d1ac6416c7b48deb24124bdc46086810ade3e240078ed726214b9e84c84349d7b368c7294b559a561fd45a48b54a1332e7c6818ef896ab416c7f48b211e7633cc608870126092f0663a8bc120763a147128b551c3a1d342228eb72132344474e8ebb0cf23c2c75e8da91b3e3b0c72492e702e63d9a973d03b1d0a309c5cf92c4984b3ec46128b8b25cd4e0e9c1903096d7355c5b552a59af24a929c1cf3d22892dae5128ba2a62f2fe47f14ebda1322f0481d8e851c4a1d342228eb71d7619e47858d111d3a330c65f8b55261e3af470e9317180a2dac0b9938310223c2c6888e6124e6)))) (q (q (ReplayFast.packedGroup 6 0x2d0c84d905ca6eb4c549ba53319ece4dd2793d03b1c823adc7938eb2a7332f049cc8aed26624bdc77b8f41271a3a9c7bf8b7f196a330490093b515da3bdc7a08ea724022f045a68d35276e2bb477b8f411d4e48049c68bc1169a34d48f38da515da472c74e8ef71e82313c6268e9f271a33dc5e081871a2e00245938eed1a3a3e0c99f8f2b267a3dec9d68d12a3cf482c2ee938b15d642346a491e4a76f3a2c6b493a123ca2baa9dad3b505464eda9dace9f19ee3dfc5e0938924162bb477b8f412396331465a8e9d1982305c6288c4d1d4e37345a693b515da32d466093b71b4a061c6288c4d141e04c498c8f7911d23d3414f8009164e43b468e828317ee30229dace8b179e4ed47618da90d564ebc96d82b707a248147528d55042e0a0c8a48dc723ce0d325bfd39915da4bdc9988b7f17ca4e6457693311dee3a7c97b938917824ee476c8bc0a7734c8c745938d19ee3a1c9968da913ea1aac89d8eed123e4ce490593b90bba2d343f78aeb219242346a28f611ee54ee69d08f3b1c9e3a725bfcaed1dee4e345e0929924162dfc2ee8b4d1a6a2bac8468d4923c92dfe9c58f3b1c9e3a729dacd69169a34d46ae93b520222dfc8a491e50ad14ede5a68d15276b2d3469a8aeb276a0f7c8f653b5a11a35248f24f0389a63f7478193b3805a413a9d8ca0f1f3d4ebe7768f571ca600b487e53ad995605b47b35109a67a344a80acd1721cb00245938eed1eae394c01690e4a74f35ec17790fea3db2f2c5e88b9f23d943fe0c38dcd1ece344c3b38ff1123e0e1c76590ff240a373c5fd91631be63f8a949cd6923ca2baa968c5dd169a2eec9685003969a34c47f5529995da3bdc8d68e55180e35e474f938d19ee2f045a69389030e4a646c88d511b5236949968e8b1c3e3dec0058d31195641740b6914f1be6400c44c89dd11d245ac68e8ed72525400e9c68b3d1676400c2818b64a533061c5768ef71caa46b474f938917824e8c94c8e8b274e400a949d0a31811387e6038d7914b64a4c70f5003a71a3dfc5a690031ad22d3469a91e515d5400e6798a0f26314cbe5bf932ea53346b472a8187274637749c68cf7273e4a645a68d311a4e1ba4655877515d605b482e91ad030e377472a8d79271a3dfc6e68b3d16764cdc8e1932d1d12355c8a790030402283c75f8d7506564052801cd1516c94a666039298a6734ce49d08f3b1c9e3a7299ccaeb19563cac7bd4cab969a002c698908c9d0f3d2479d8e4f1d3943860c3931f140e33fa974c13125d14c8e8d68da51af236bc9c68cf71efe2d3499191ad1af24e3467b8b4d21c24eac90585dd1d0e4e2c79d8e4f1d3943868d68da51af24e3467b8b4d27523a243b3839523860a5c950818717d600243e48b271e22482c87690ef20ea386c68e8f8321c20a8c78c8ff3267a402c6798d8919562bac82a93391ef6056c0cb808b22ce3b6c6329002a6474cb46c089f50d5647cc8c8913b15862fcc5fc87d907a239147768f7d22fa38c48588b27123e4c8c8268d191a2e468c4818cc9115237ac829917f192a31bc6f390a51a36348c6b58a0f0bba31ac7bc92ef04d201848848fb89d0f36947bf8b3d16761fbc57590c7267242347b38f7b1a8a3a248a7876725421cb45938d1d1fe63a1c11f8ebea75746b46d28d79271a2d3459e8b3b1bba061c8e18e891aae28947b389db218e425c5b287ef117e2dcc68a8fd51bc604c469e91eb20be37640058f7b1a463cac7a1cf431fbd400e6db9002a7532cf459d8f6713b6431c5b287ef25094e9e2818f3b1c9e3a729d2cf571a354c863ec93211eb14e8e4748f04a743140c9424f61935243de28191489e9335744d4850322923d2494252999ef6348c94c539f9b4a301c2ee800b24163dec691818725314e665e28ef726654cc65e08b4d1dee3d049988ea71a564e3491592f727323bdc998922b25ee4e346958f411d4e2f045a6939f1db22f029cfd39f1d3a43dc77b933124564bdc6958f411d4e2f045a68d63219646b46268c4f24023fa4302918b00c240dc74591071a26409c6cd8dcb24863e0c98950f79d8643dc62692011fd2462c5758e8b211a368c2ee92432416391493750f79dee393a9cfce9f1dee4e346958bc1169a4e248e58f3b260a3fa4302918b15d60184745908d220e17749b5920b1d12421c996858323214e6697393991d3a3b0c9cf92010c0a43dc7458d69273a417c88590c900c23d845bf9010a73f3bdc9cc8e4f1d394e7672a8b4d1a6a48248f28aeaa1ef31343558d2b17822d346d190f72486344c722936b26fa1ad4905939b8bba349a9cccbc11dee4b9c72a938d1d3e472c79d9305265a18143558be11b02301c6d78cf71a562d345758061211a441c6ec85dd00164dac9058f7b1d12160c52d8d7d1b3a44ec3ec8eed20ea386c99593232102370c67a4f598fb23914776932b2646415a5f0c6ab0c0a39546958ef717822d3469a938b247e4044904920b0c12371c5bf8b7b20be349c91686b51d164dac813926f1d1235041e8829721a23a945c2828299eb3fec80186931db54b9e7a08ea71fa248049974fd19ac639546958b4d0c0a3f443028d631a562ce43c487ef00c2424c8639107270e45327e8d01124122dec69386b5204d4e1e9b59146a1973bdc60b8e4ea19b33cc80883c3107e41bc74a914ca10f366c14b839519ee2d346958fe915d6) (ReplayFast.packedGroup 6 0x31b49054f579eae03bc722800f24594ef65dc86a71f6531b677b91ad1d3e4e3467b8f7f27122f049dd8e8b18062044460901b25fe3bd499653bb8bba35e44088b4d1b4a4eec2ee8d79180620445a688c126ba406c9178dd5001e1a1c68e8c6d26ee4cb29ddd22d001e07d468e8e451c4e33fc68b8bf71baa3db476c932d18db36946bc8cff1b963cd47448c6d13b605b484b908d144a355c69e8fd4a043300c4088da5204236946bc8c03102215bc07788c1203648bc596800f03ea41dc68e8e271e5634646668ddea04339349169021199a2cb400790771a3a468c79588e91db2377a7b9cc0325fd40f66bc8c0310223dfc77b8e9f207a37746d28c031022230494d901b1d12003c7b38d1d02da468c6558d22a07b3a2c77a8811207a48b2901cd7926aa22649014ef59aba35e43e88b2d001e45ec68e8f351d123d9c9b2816d19563dec084808b25623c4c85e503d9aba20447bf80ef1182406c0078d1d1e6a3a249b29318a02b368c80a4e838e4e3d3a7abce531eae00b470551ed998232d45cd91ec979323047c44f1398e2346a958cc6f1a35444e6019376a2434d6474f8ef7271a33dc7bf8f411d4e4e649c48bc12242444c62692012396263c0878e9d1d164c649588f7f196a33046268d2b1ac63c4c7b48deb1d062f22958cec31b46345c0048eed1cb9444e9ac91211d3e3bdc5e093992712444c8d68c03256246b46018d2b271a33dc7bf8b4d167a2cec6b191bd24161774968908d221605b44208f67259e4b247448d9b20c640f42d4810f1ed23afc6f588ab1de94ac69bb932ca2273a2c4c792131c9e3a72741cb4d0d0203bc91687d1165a003c0fa90af1c363b5c7138f4d1b1e36446cd8d131ece05b4655908d1ef637647fe8e831fbd48b6460901ca67706a46ce937ca37b46f43408d6318062d3469a8b7716e64a6c7448f67144a276c0b690971faa34ec8f250398d02358c6018d2b19ee15bc9ad8b2d001e425476b8f7b195605b4420914f1ed237cc6f589312071448677b8f411d4e4e3474f8bc1169a4e6489092012676472c74e8c4d1a563d045e08b4d245a3dfc65a8cc1189e313469590371a263c4c8898bc8a45b3b0c13a8da3245a368c6628cc1189a4ebc0048f4ca45b482c2ee908d10824dac68981a9232a39145938f4ca6773a2c6b48d251f3544866958e9f1dee4e3467b8f7f17822d349cc9389235a300c781920b0bba42342b4934b1d1644846958b4d0bba4234420816d0b52358c96892c91ece4b3c7e38e89207a37ac53188ab1b363bd475f5121a6ee4cb25e4d20b25a247b2889cd9b1ac634ac34088c1072a4d4a789ccb5198234ac5a686b51a4e0f7c8f65353a04e434c6e58f7d1f0e234c9a94ef59ef604246be916b22da3bcc7138ef51eca163c56b87771e4a3c4c8898bc922413c0e77b91ad17822d3469a8f0318064ddc969932c9e073a2c6b4934b23ca15a29a5cf9b18463cea692cd3523ca15a2969d1bd0d02300c695903725363a228decf3b1c9e3a7294dc8c125364a829cccaed273246f481d8e8516ba33dc7bf8b9f258946f69cc9347178a46f49699399268e2f148de8d2d1a6a2f045a78b911a4a0a8c2ee908d15d633cc5b88ee29a4b3bdc7a0939916ae3cec9a38bc5237a34947618cc1198a31345ae8e9f19ee3a747bf8bc1169e4e249058583269637346d48f03268e3bdc7a08ea7198233146268b67179e3a2c8728f4c9e071aac73993af1d020adc9028f030fde432498a933b1d153c0e9748cf323d6378c5078f0311d24c629a5cd2d16722d3c9ac87010d563a8c7458d5f269633cc8088a17255a0d342b48d2712b239c2969cef71e822d5c72a8ea71d9e4d1c6288c4d1a6a2d747bf8bc1169e2d9c5c8938925821c045e7881516e2394474593191b4a345c0048b2721da347487f935524160a8c2ee8ee2a5af4b5c29c502b828240aa949cd35169e4a4a9dcce851c4a1d342228eb71d7619e49a192f71e163a9c6968bc1169e2d9c5ae91b90e024ee45e08b571d0a38943a684451d6e3aec33c934325ee3c2c7538b6723721c045ae8cf71e764eb476186ab198632fc6318c6118be31749878e9d1a5a2ce45a7858325a61aac3a684451d6e3aec33c8e851c4a3c2c75391b91782368c751926f275e38fc28788a907a226e46ac8e31245a2bac0308cab211a441c7208dd925623f1a916d2e9168e3c32969cf5b1abe4d2c67990111bc6285c9698dcb24594ee690592778bba49dc866d10b00c12d1e0a08c6aa6ab061c4748c08a1ff2fdc5f982829d47368c9b38e4524854b066968b4f258233cc575908d114239c2692cb5d1efe4d1c65a8b9f19822f0469292d123d934965ab8ef71e823a9c7678bc1275a39449a38d25189e31345ae8e9f19ee3cec74e8d2d169e482c0c38ea31a5a2d3c3f78aeb218e32ac8468f671ef6348c6ec8d131af6367c87f4ea3a5d23de48f5829f1d4642340b68f671a26367c9aa4ea39a6a2d747bf8b4f1722002c1ef8f7b1d46360c6e28b471d1611d46ae9011119e43325a3cd7b189e312c6268da51b322c9c7a653ad9a5a34d45a78b910e02358c9d68d6316721fbc5a390c71ecd4eb6808883f119e45348f3d0cd276f42340b652c19a5a2d3c1008b2125814e665ea939920763a146138cf7173e4b129dacd9f0ece43825bfcf5b0d0a2d0e72a8b4d1672404467981311642)) (q (ReplayFast.packedGroup 6 0x42424c8e6aa0833a7c3a684451d6e3dc467b8d111d3a4cbc75d932317823b64408930f1dee4a1c9cc52e79aba26a48a452878cf22ae40b991d31ece35ec72491c3250e3d6a9c9c8110cf205cc60c8c031af233dc80d91a5001e3c2c74e8d1d1d863cd47b38e48a773343c7548ecea5af377481d8e4125ae3c9a8ffd285258247fa9c6cab902e61fd48f88d5d20221c948a4532f8e9a111475b8ebb0cf23a7c9a192f7261e3bdc5e08b4d273213a43fa8ed9265e2f0476c874d088a3adc75d86791d3e4d0c97b9323261e3bdc9cc8187271a36a43558e651dda247c79591d2a71b3b6481d8b4d02e61fd43a684451d6e4e345a681730fea1d342228c191af233dc8d28f0b1d3a3b0c7b392e91c924ee4786538d9ee233dc6888e9d1e163b0c7b392e923a639247868d7b27714cbe75982a30bba4e2c8c9905b19ee34b460c8d0f1e163a9c76753b99b3e1d9c1ca90e0a6473a7c991874d088a3adc74f930f1dee2f049cc8c191d7619e47858ea72372497c7598d111d3a330c65f8cb318c231749dc8b4d15723b649978ec3271a4e4c973538d8e9a111475b8ebb27322f045a68e9f261e34d49c68e9f0e9a111475b8ebb0cf23c2c688939917822d349878ef72772306462e8c611d3a3a9c8dc925f1d663b649978ec30d562304340926f1b461f641e88e1b20814e367ad8d691eb94c8e5ea8cf6a72736043408be518a649bc6d191910fb20f447408e451dda45f470d90a709a6001c54f800f164e48b47b280ef09c23eac4d1939320e235fc82689031b7a36cc7a883291fc54e4e9c9864d1b7e3d3c7558fff149a14bc7a85251977249429c9ce1b0d56230434090b7261641fc6e2802d149a44bc7558c4711663e22820d0b51e5a34ac12d844520b6474c6ec8eab208237ac349864d1ab233c47248e3f1b964c2c9c9532f91821a0469586791e163a9c55c817304b611146b18f67259a416c8e98e491b9e376482092e711821a0471f92a1253600243e48c3f1eea386c9168eab09c237ac7eb8dcb20114b9e7ad8a5f1f3647fa820d0271f8e434c6e58deb223e3aac4698e1b20814ee69878ef720761d342228eb71d7619e49a187f525ee4ee49738c1917aa33da973cd0f1e163a9c8dc8fe91d9d3a7e742903b268e3bdc8d68e9f17822d3469a939925ce4d646bc932f180620449918e8520762f0477b9347271a46b49739359265e4eec745881118063dfc74f938911824bfc80d8ef526594c8e72a88c1203648bc3e8800f08e234749918d79278d4c8e7458d691eb9423e8478644a0430f7c75f53bba7764084905532f9d0a40ec9a38ef7235a4b9c9ac8d791b5e48ac74f939917824bdc9978e8520764d1c91592f71dee46b49739359271a2f049cc87f527124c8c7458f0324164e2c79d8e4f1d394cbe72a8c07265e39548d6938d169a34d49cf905b1a923d72997ce8b265e4cb46c08da90d564b6c7acc7d925da3d62997cb4d15721fd499785031e76393c74e4f03957205cc3fa8d791e062d348ed8f6725d2373c74493b51ef13c0e99691f30ece3a2498a850318463cea889c2a319e54d2e0c3931f07a24b6a733c1311ccd4cbe6ae9011265e4522991ce8520763a7c5f28ed926454b9e742903b268e3bdc9c6922b235a2f049cc925f24164b9c97b8c030d024d2c72a856f11823e24596909523663dea9a5ce8520764d1c9158ef7271a2f049cc925f24164b9c97b8ab926964d1c77b938d17824e6492f920b235a444c99691bd1e054d2e9a58e8aa5cf34ac742903b268e3bdc8d68b4d0fea48ec7bd905b25ce3a1481d8ef70fea3fa479d8e4f1d394b9e72a92e71642425499687d924de3a2c3428cf2a7332bb45cf9398a3db2d342ee93b6a7334e645ae8f7f23da4b1467b51eda7322d747bf8e85207647b49a353319d2a441c8828b391ac64cc2731ce131a2d463e13a86ab1b46463a9cccbd5273240ec7428b9f184e4b1467b53cd91823014408901b03ea440c758800f1dae34745968e431c42330c65f8cb30ade4f347d58cc3197e327473186f1209e13544238ec6a79b1d1473f8c09209e2fe435c8fdca51b2044474928c991b41c46618cbf1966318c62f8e071f5631ac5fc80bb23e630245f48d971af61d649e5cdb9225d4ede9db8f66a51b03bc7f6928d24594f0e7779034a2433e249d9c00f1c42391471981b927654e6e6958b4d27354e669cc91211caa30149e18811279631346288c4b19194f2e9cc91212786204472a8c051dee3a7c8d68d79118248bc80d84710fa2003c75290a91a3a3cd49e391412792340c85e4c8d9182406c3e88b2d1d4a02541418c8d1c164f066c193c0a793325c6498094a78f3a946d28cff17ee4f1468190bca78b325c649847ca7873bdc9c693c323da3dfa9e1d35927323bdc89088c1235a36bc72a8c051d3e2f0481c932d04ea31b4730901b1b1e1f4491784711a0642f29e0cca120f54efe4608e55180a360413a86ab05061634752907b0fa227e47c4503d9abe45328aecd9722f540e66b191ad1a564e345a68e4f1d3a3cec81c920b0bba349c846910b0d6a0f9c0b68acd1ed2453c531851b11562ebc5e58bb322ba161a636cc93192e3604355932b0b1a11f29c3cd6923ca29e40b68841270e476a890cef7271a3dfc8f6939922423bdc9c68c6d22423bdc8d693991d3e4e3467b938917823dcc81e932c98db) (q (ReplayFast.packedGroup 6 0x40ec77b874d088a3adc60b8f7118a231345e08b4d273205cc9ac8d2b24be482c9a18e8520763bdc7a08ea7178a472c74e8ab916c64bdc60286810ade2e1c5e28ef71e823a9c5b192f70ade1a0460291cb1d3a313455c81731ece493c6898e631fc12e1e761937716c23a2c0078f9b1c8a480499d8a5f262a344a9a1d3431b923014340856f11822e1c7c487d1001e416c7528ed71bb20a0c6e78bfb218248929a1ce251d0a40ec77b8f4126b234ac7538bc517822d343fa92f7230e416c9049200a18337cc78f4fe19d163e6c52f92009cc7366c7318b60a49f2f1477b8f411d4e2d8c97b856f0d0234ac8e58e9d189e31345a68ab902e6096c6b18f67259a416c8a790271f8e344c6e78dd9114237cc6e58deb249e3f8490084d31f3643047458d9b1f0d2d8e3fa91871a9b3fa49004e9f8e9a111475b8bc127323a7c9878ef71a9a2d8c74f874d088a3adc75d86792686318c97b881126462f049cc930f1dee2e5c4608e55180a406c0fa8e2718be31745a68d35251a4f3468c8f5b1ad23d726a6ceb3169a48c46a48d351eb92e5e72a8c05102240ec5a682e30e9a111475b8cf7172e2e4c7b88d791182406c917800f0d0e0db452d8d1d1dae39040058d311a9a48c46f593571d65318e5b193231d3e4c3c77b874d088a3adc75d867917822d349cc87f518c63d6460c93b917824e643a684451d6e3aec33c8e9f261e3bdc9918b6318c63d644fa8c6118ba36a472a91b325ad4ee675992311a5a4e2c9dc4f599b5227d46c08e550e9a111475b8cf71ee236bc6bc8c070d563d647324c639caa2d340b987f50e9a111475b8bd519ee306462e8c611a223c2c76191b318c640ec7208ddd030e0bbc4e88f2725ae26e429c8d511d963ab48a78c091be64c5a631ceb324624e2c69693b89c3f42540cd81871c3e36447954b63a646395474f874d088a3adc75d8679261e3bdc9cc938917822d8c6028c6304ea309c60c8cbf19863c2c75391b911821aac92f901b27663aca613cc6304ea3954602903b184e0b8c3a684451d6e33dc5cb8b931ee246646d7925f1d662304355856f26b631b495187d11132296c23890bd1c823c4c005811d1a99318e72a8c05169a096c3a684451d6e318c72a8c0520763adc7b8919924be3acc340935b236642245964c6399ee306462e8c6118c632fc6618d111e163a9c76191b91182358c695925f2366416c7598dd90d0215bc9ad87d1165a390c70d88e31d5e32846f58be92012372c98551218ade44825b1ce550cf24d0c9878c27169a1fd43a6844525ee2d8c67b8c191e163a9c8dc8d2b230e416c90493b896c7395481d86790fea3adc5b191a51ee246647858d2b24be48ec7598e41212a1f641a28b431d86160c355919516fd2d0e6958b4d20b60f7c72a82ef02e61fd46b18b43229e27dc6f98ebf13ba10ec70053238e9a111475b8ebb0cf23a7c5f2930f1dee40ec9cc80f515724c8c9978811173236046d4904118ba317c6598cbf1986344474e928711821aac72e92ff0fb20f447408e451dda3b7461f8c47188a41c47528f2d215242cc85a856b001e247c9168c8d264e03bc12b88771c82473c6dc8eb31e1a4034724917d1fee20446d488c10d5639743ec8edd25fe311c1e88f2d216a3bb448f900d1c8a003c9168de3164e37348c78d1911521a843bb8ef11812365c5618bf9223e329c0d682691f2e37cc89790d49fef3d6c8a084151aaa1a3c8a58e931bfa31946458ff7216e0d049844c8d97821d342228eb71d3e4c3c9cc9323265e2e6475d9041250e32347ad8d35169a35a47ae5309874e4c22806c7671e6a30248218d971b0e40348fd8c8f225e41fa646c8111b523974722800f245a3bb448f8b271d022a7c1ed83d1216a38c497f8c45188e1f6435588c1198632fc6598d8117ca4c3c77b903b0e9a111475b8bc1271246448c78d1922fa22a46468da91cba39145938d1910224644007922d1dda247c7408a9f000e134c1e890b50fb241c479584e11f56268c3a28c091fb62b0c5fc8d971fc63ffc6d98c651e1d32367598c8d122e0dec69d92b3169a13a42ab8e4aa56739046bd8cff20fa2b0c5fc8dc5194e435269dd319184d435685d8f50a50f3b645e053a5980a4d6c70a93a4a08336a4408874d088a3adc67b8f71180639829c9cb03143a41fa5ccd3231d3e1d342228eb71d7619e49978811261e3bdc81d8c2717822d349cc80f5157205cc9c48b9926463a7c3a684451d6e3aec33c932f273223049c98f7119ee34447858ec320823a7c3a684451d6e3dc49978ebb0cf24c8c5e0939927124a1c67b8d111d3a317462f928d10224c3c613867916e62ddc86a8b4d1a6a1d6c6ab8a251faa34ec7ae50d59c92435417e9318a1ab367c86a8f5aa50f4ee45c88bc11a6a2d347ae4b999d6617745cc8f7119ee317462f8d111d3a3c2c76192311a6635146968d311ece453496893b91c8239246e787671e6a247c0cd8387140e3ab47ba8e1b1c4e440c2b592871966318462e92b310223e4468c922d26c23eac23b815b1d554ace7ad92e713520bf48a58ebf1bfa0d4c959528791824a1c8e1922d216e3d6c6f18ddb23a20bf47dc8dfd1d7e37ac7fb4b998bba204481d8c270cf22d3427481730e9a111475b8c19180635e467b8b93173246947858e9d1d8648c46a28d311ece39047248f35033642548bd91931036) (ReplayFast.packedGroup 6 0x311c6cb8d7b1d121f641e88e811c8a355420a90ab001e43249168edf1e26095c350871906fa45d462b8c6f18e2485a789d0771e264ac47169057230237f48a591e50ad14dd69cd86730d6a0d349ba518f8342463a810cd5d1a5a2e445a68d350bba4234885816d229a08745d7906e9dbf03bc98c50c99a5a2e445a68d3504f22a7483390c9229204ec5d790d0a26b35746968b91169a34d452f8d252662452409d8baf20dd2e360d08ed91a5a2e442928c1f261e3a1497a8b4d18222e3489a8c1f1d0a2e4469681a1171a149497a8f7f169a2da476f8d2d169a03bc8108c4d26313b7e77285dd25a247b48858e89189a10841ca8d9b25420f1c75f82571dbe2f7289ad22d0fa22cb40fa90af1c3641dc71392a11a2e342c7448d8f1b2247b49db920b1bb2002c7bd8c5b199a44d421d8edf1db63ff2626c091153a41aa810cd2d169a4cc4885809120412e365a68d350d023b942ee908d221605b4966821d175e41ba97cd399183e3bdc60893051c9e3a729bcc5dd00164de490551e7a732479c97c9389171a3b8c9cc8c1f1dee2e347278e9d25f2479c72a8bc118223a7c9604ee3983e3bdc5c88e55261e3a145e08b4d1a6a4b0440a847516e23a2c7718cfd164e34741e3857d0926307c97a8f7f030e4d54985911922293b8e77282a30bba3b8a5c6d399183e3bdc60893051c9e3a72956cc23224d443e695905aa3cf4e6460f92f91dee4c3c97a8bc1169a4e248f38b911a5a393c9d6857d1fc23a2c23a929325d2444c7bc920b23e24d2c70451e7a732307c77b8c11260a393c74e534b8d564d2a8f8cb4d2022233c41f8d351aba479c8f84fe18afa307c7278d2d261e3a145e08b4d1b4a3ccc67e81a11e8e38245938d1d1f0649dc0b68aeb1ece4ba47448f79267a053c6c391c31fc2205460f92f526323dfa93bcb4d195642347bd85dd1af6348c7f953ad983e3bdc7278e9d224e34b45c892f517822d3469a8c111d3e39449d68e0924ee482c8878e8b2526404450b88cf255a0d342b48b8d1a4e044c7385277969a49da74fd127260a1c04728539995da4e6455c938917821d342228eb71d3e313460b8e2523963dc47428e9d1efe40ec77b8f411d4e4d0c72a8c29178a20449028e85207639544088ef71e823a9c8e58e9d1982313c60b8cc518a2313455c8fd71a264cfc8e58e9d1d0a40ec77b8c4d18a2313c72a8fd71a2605cc7b3533f9d864cfc80a8e451d16003c98a922d221a306a902cee5240a3b0c99f8f2f231e3bb4745891f1ad2105498a8d55221a36a45a68d350eb646cc91892151ef634f48f993271b964d4c7ea4bc59caa3894742903b1dee3d047538bc5182e472c6608c4f198a31345e08b4d0fea4bdc5b18e8520763bdc7a08ea71d3a2d3455c81730fea2f3c7a08e9d1b4a405468b8ec3164e3d9c7c19108979f3a2c5e7938d262a399c7618d1321f23de2614d3431caa3a7c7128e8520763bdc7a08ea7178a1d342228eb7182e3dc47bf91cb1d3a33046628c4d27322ae49c48bc126b234ac92f920b18523b0c2c18d4d25ee40547458d5f1f36480452f92472312344c98c8d9d1ead306e07793189faf23044088d9f0ece0e5499e82b71eea3f5c270922ca1f31aac3b3934aa2272d348894fe1830e33cc1518ee4a6a7087475f8bbb20d930a65e0925f241634ac7128e8520763bdc7a08ea7178a472c74e8c4f18a231346148ab902e6358c7b392cd1a26373c05c8d4d25ee1a0446093531fc223043408d9b1a2e00245938f7521da43e47c1922d0d1e306c270845119123a4a9a9cab904b645249a98d9b1d1535363fa93911a994d0e74f8e251d0a40ec5e2874d088a3adc60b8f711982312c6628c51189a4e649c48bc1268647fc9e08e9f1c4a3a1481d8ef71e82472c5e0938927321d342228eb7182e3dc49a191ff1d4e31446268b4d0fea3e7c7128e8520763bdc7a08ea70e9a111475b8c171ee231446268bc123d646cc5e78f7b1d1635ec6d28d1700122c9c8768d1d21fe33fc5f78beb05053e7e7618da90d5639cc1e88e451d4a2c9c1418d171b8e0a7c7458f79179e04c47cf53c1a5ee204460288c120361f445968ea505062bdc9e0907ea3d738946288c4d17822d340b987f5236633cc8088f7b1bc60a8c0988b211b8e482c69191eb20b6061c1778fdf1a8a134c8a690bf1b9e0a0a8ffce8520763bdc7a08f7f23963a746608c4b198a31446268ab923fe204460291591efe47fc6028e85207620446e68ef71e82472c74e8cc1198a313455c856f26be3a2c9d38e85207631348ff8ef723963a740b98f451b3e3d9c6894f459d0a40ec408935f1d1635742b78f44a74f3b0c6d493af123e0adc9d38d5526024e947af8bf726a9456677292051d8636046d48f2f22b236a44088d1726ba00245fa8f6ca2b33a2c6aa930122b20d4c98c51599ebe2d84496915916593cbe6d48dcd1a264e9c0d482b71edb3bb47b652059022373477b91cb1d3a2d340b992311a6635147b3914d1a26373c6cf8f351e5e48129d3cd13035248127a2cdcd02e646cc8a78f7b1be63d128ffce8520763bdc7a08ea7178a2d343fa92f716c63a1481d8bc525ee3bdc7a08ea723963a746608c17198a31343fa91ff1bba05cc7b391b31a263dec6918d9f274d47fe76191ff1dee3d047538bcf202a3a2a5b1cee50bba4e2c82d8d2d24014d0e74f8e251d0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ddc7458f9b18463cea73cd399197a3a1481d8aed24562f8497b90c1118239549a38ef7235a300c5e093891cf23a547429399197a40ec576922b17c24bdc8608e551cf24d1c77b91ad17822d346928d2b180646f494d8ee523da3a22692ce8b1ad234947cd8f3b1c9e3a7274ad3591af24b4c80d800f03ea34747138f35270a3a247458d57235a4bd47bf8f6702da3a5465588f71ef604248014e79a0764e6465e8aed1dee4bd45e08b4d167a2cec9a388110d022fbc5f693591dca34ac9cd8d630bba47b482e86b5069a3a243c58e79197602c47be83f91ed22d9273ccfa11d163e6c73c4fa1a542366c7d05003a6024c62865cd1d1e694b4e6018811245d43065769399197a3a1481d93471dee46b49158be125ee300c65b8cb927122f048609399197a3a1481d8aed24562f8497b8ef725a623049a391ad18062f048658ee520062f045768e85273232f481d922b17c24bdc77b9347197640e2801d359102235e4802922f1d16296c6b490031ef5430699690c11d0a300c81d8ef7118209d435591211dca4ddc74592f51efe34ac9cd86b51cc2406c6c78b2d22f6425444c8f7b115643948f150c1a5fe4d62872c18926314dde6019376a1974e6465e8e8520762bb49158be125ee3bdc4609347235a300c65b8cb917821a042b78f89165a003c0fa8e211a3a3b5c8659399197a3a1481d8aed24562f8497b8ef7268e46b45e08b4d1a6a2cfc6958d6321ca1a044608c030ade3e240fa8e27001e3b5c3e88ea5165a166c7aa90952286363c7bd8cd322f632ac530836d02da373c5fd90c122c943967458e4f1d3a3cec4c79386a1974d646bc900522f6387c745836d1ef63574655816d229e37cc78f8bf9065233fc8278d911a094b4e76c8bc0a37b46f49694be1a7322f047428be11dca40ec65e8aed1dee432c2ee8b4d1a6a2bac8468d4923c9432e9c58f3b1c9e3a725f0ce8520764e6465e8aed1dee32dc65c8bc117c239548659359030e43945769399197a3a1481d93471dee46b45f090cb26b235e40c38e5525ea2f047438e8b2756470c9d48e88a1cb4cb46d490e5275e3a2c48f9338a1974e6465e8ef721964cb4843939915da39545e08b4d196e32e48c58e8b0b364052843cf3b1c9e3a72865caed1a5639549cc8cbd268e3bdc8d692f517822d3465d938921963a7479d8605231640dc74590871d112f86742903b273232f49a38bc117c24d6476c9298a1cb36a465b8cb921ca4e125f0ce8520764e6465e8ef717c2393c74e4be19e762bb46958e8520764e6465e8ef725ea2f045a68ed91fa24cb45f086ab0c0a32f42cd926f1b4630841e88e451b8e2fcc14f8f2d164e3de48a28cd10262402c7348e8900c2441c9b54be19d1635a49ce90cd17c13086355859b24de368c1e88e451d4a2c9c5308cd322894e669cc8aeca5f3365c67f4f43830e2d343fa91b325d24bac7208f0d13a20bbc79581411e854e669cc92f920763a146108bd519ed3c5e0d08f171b4a45c29b2cd631a562ce40c4936521a6409c8a48b5301723b7c4f34ed59b8244ba987c8ff1c514cc69988060989b307c727918f1c120684602852525ea3dfc6108d63189a4c641a9937f203e3df40fa83f91c4e40249508b251d114be69cc8c1f1dee4be46968b91261e3a145e08b4d1a6a3b548f39399183e3bdc95a8e55180a4be47278e9d224e149497a930f17824e24340856f1f12003c7228ebf0a4a307c3408e55180a15bc7c481f51c4e003c76b8b2d1c361f448578d2d25ea3dfc9878bc1169a30840d0929b19fa38f47448e511aa24bf498c937923fa4dfc6938f7b1efa1ad449893949d7f3a2c75f85250d023954602856f1f1207d4758800f1dae34745968e1b0fa242c46ee8d2d17223dfc5a68d3516d23574849857d25f6348c56d935526161d144308d1b04f2491c95592af20d615a46ea8d4f22a63e3467c90131bfa1454681913f1dfe483c8925093a15e34b47bf8b4d1ca2484c882931926f247f48858f7b10c241aa75fce090d5638cc0dc802d1c153b5677285dd1da94b4672a8c051a5a2e442928f7f169a4b449618ebf21264bec11f8feaa12735745a685dd1a5a442c47b8b691ca2484c8498dd52291424e5a685dd1a5a417c8638d270d6a4174849910b25a239542928f7f167230846b18c4d259a3afc8a3937f1efa0fe49ca51059aba34b45a68b39153a31349579105220e3a5481390d3207a29645a95395964a402297ecd2d169a3134048910722163f1c8698dd91bd64bf47be5375967239449098d5f26e94abe95791489fd73fac7bd52c3969a09e454e92c29dbf431c81e4d1f81de4d5468f922ca56b479c5e08ed92732307c77b92f91c9e3a748938b910a4a4c3c97a8f7f169a34d46088c2127124ad42928c1f1dee4bd47bf8b6917823b7c6968c1f25ea06845c68e510afa20446d28cfd1e8e3cdc0048b27078e3dd468e8f83216248b467f89ab1b0e4cf474491ed27293b7e7458d5d226a39442be8811219240849058edf245a1f44007930b1a3a4d5488c9114a56b38243558275231e3a2c95a8d2d1d0a2d3459c8b691abe297c86491e104ea1aac2928c1f25ea3dfc76f922d0fa2003c7108e450ad63974719933b1b1e36440dc8e891a3646242b492ab1ce23dec6f68c5b0876145c7f68c35216d47869ba8ee4a56b39442be92b523e647dc95391e11ce6) (ReplayFast.packedGroup 6 0x38749d68d2b168a47a479d92cd229e3a7441f90611cfa418c727910b1dee083c7594d3d9c3a4eb457690611fd12dd644c8e1d275a3c7488c8d0118e22dd43e492a11c92289469e8c191bb207c494a8e229a7b355c7ea8d3d20bd2dd6603909522f639046998b749d4338740a48aed168a4044830c7f521322e6c68050859c9e3aec7ad509195da4eb4848817321324212848ceb71d7619e47068d631c3a3d9c8a7914d1b9e3e546f993ad1706358c6958b9d1d6e3aec33c8b571ed23c2c71f8e491bd63a9c95091d700121f2476590951c8204748488bed1dc142165cd8d009dc32fe45c4cfe313d23f72848d2a1164e3e0c60387c91b363e1c6c3917b11324cc27cacecf1e163a9a9b8cd9b18de126c9b884b520152e7659e825b094a1ad442090991a022e745d38ba91f2a349c5c49090a1333b8484c533197364bd28d5caed1a0e4bdc84e8bc11d6e4dbc6888e9d237e40ec70e93ad1d7619e48f491ab25ee42746b18e1d1ece453c8a68dcf107e4cc46f98d2b168a377470e8fe90c0a39245758061254242148469107001237645d48fc71d96457c6f5811d25ea27747005331a66227dc6f98d2b168a341c8df8e1d1e1638fc724906116ca3a9c6cd92a11d42349c2528ecf00122c9c71392eb1bb22ea46878ecb1f064bd460388991c0245b46f58d872012372c7c351ab9eb6393a7eac8bf1fa947a64ed90c70fde3fa45b253319a562d149989010a13b42745764d119ac6377470e93ad1a22449c79d8e0d16ae4bdc9828605182a304c6038aed168a4a1469591e90fde0184842908d218e441c6ec914f204e3f1c8698df31752372c6f5915f1bce047497a89dd1c020d1447690731c8641d47628de51132277477e87df192a328462c8f81223e10a48d54bc1a75a3bdc7458bc11bba358c70e939726663cec97b8aed168a4a1469591e90fde018481b9085211a431c8838e891bb2453c7e392a11be62ea46f5800922be3b2c08e8e0113ba4bd29b7ce1d1d0a40ec9ac8ef726de3a1481d8ef71d162f046ee8d631c3a4ccc79d92f70c0a05245768b39168a4a1469591e90f121fbc0309037211a427c85090c7220e3a246ec914f229a3da481390d3254237cc1568deb16fa455c004936d19cd4dbe772936f272e393c74e536fa6de393c74e536fa6663cec97b8aed168a4dbc9425397a6663cec30292f6967f08ac33c8f0a9783393c74e52f59dce445c5f0cc6519d52d3e5a78d2d24613dde7bb868ea0bb41b410e8ba2a53b18b45218dfd253a49b2996cf770505481e6028353203d39666df8e58a53b2ef47e4929d1c05477660191dca437355490d4bc39786481a8fcce9d26094eb663a93aca4af23a46e68ac71de14e3e5a68d2d08ea4e3a9cecab90fea35a45a6939d24ae140c8fc538fa71e416a67bce990d1d4ca66d29329158e3bb448f8f2a997737147fd5399996e32e41678ec71276211c83f53019aaa4c029d6d3ad273232ec5ea8cf6a7874f0c96d53ad95da4e6465e8e85207648ac77b93ad265a4bdc72a8c0520ba3a2c6b48be100c6124c97a8bc1169a34d45b48b3f19764e5c9cc8cbd1d0a40ec9158ef7275a2cec99692f71caa301482e8e8b17c2018c24992f51efe2f0459e8b69196e32e465d93891a56357c8908d5f1a56373472a8c0509264bd45a68b691822393c74e9127260a484c968910524161a042b78f890fa22cb400790af1c363b5c98c937926fe42347be884121a54c6698c8f7ea24339e413a86ab22423b949cd86b520c2297c96190d31efa4dfc98c5397a55a15f4408939725f6406c73c87d11d4a404c6f787371526337c7be8f79012a29845c28dcf23b6276c0b6909b214232ac71d91611a4618240e68b5aa65b3a1481d905d1d162f849d68e5517823044996930525e63a7282ed399197a3a1481d922b1dee4eb45f084931caa4bd45e08b4d167a2cec5b4938920ba4e6465e8e8520763bdc9d68be117824e246268ee31caa1c049604ee39dc64ab2626ce8520762f84608930525e63a7282ed2f7180a364c80d88110d024ab47728d2b0bba4e6c885905d0d6a31345b24d9380c6124c3e881f51d4a389c6858cd519a6364c80953ad9d0a40ec9cc8cbd24562f849d692f71dee4bd45e0938921824a4c742903b197a20442be8ef7124636949c28b271a3a3e0c67f918f1a66361c73c9277267a05b47b38e88a5273a2c9cb8e79252640846ae88110afa3dfc8648d1f263140868108ee4a1833a1481d9399197a48ac5f093ad25ee149477b92f51efe2f045b48c11196e32e49c492ad1a5643047458d5f1c9e3a74893930526ea482c34091351cf2432435593b31fc14a4e6088c2326093f8698c8b8d81de4072860d399197a3a1481d922b275a4bdc77b8bc117c24e248608b8d1fc1430681d8c11260a4bcc74e4fe1a31e39e29d6ce8520764e6465e8ef725ea2f045a68be1275a15f47f08e8b1ad2430469684752526399c8f891131ef239e49a5920aa1833a1481d8be118224c149798e9c9fc32f84742903b275a3bdc9c48fe121814eb6742903b17c230449d6930525e63a72996c475258139e67278e08a183304498292f31d394ab69568e5097c33a1481d9399197a3bdc9158be125ee430473c932d1caa2bb49cc8cbd1dee4d1c8d693771d1635a45e08b4d1a6a3dcc9ac8e9523ca15a2692cc0325fd3a5677b9347235a)) (q (ReplayFast.packedGroup 6 0x3be677c8d00a4632d349184bd79aba453a5e3cd011df249b47688bc719d14b2e6b292ca996b32d45eb8f0b197a492265acf09196a3c2a898cc73226146d659491b4a6d32d143fa910f1abe33cc590936896a71bc489752279b8a489a94fcdab1b7a4a7a9a7cb45072233ca987cc9d261d4b1e6b389f7258d441e14b9144a2f335bc19583df22f12ea65d483df175a2d02769c8c70d723daa846cd2b20b52d0670e8d3502e6453c8b18d471a8208748bc8b4120d94f2e83893caa4531a044608fdd1c2e3e22933cd310016499a921d25f1d65499e6b8899924cd39fe3408e7e9b331acc21f8f929877407c5f58b60a00314fc8a7510b8f9a05cc396914f1a8e35148bc8b8b20b5418e408901c983345141fb91369d5716e46d68fcca23306249354f1d84ea1aac7195131a2624eb478e911922624eb43468c6517363a6a8dbcbb71ade46da928c9b124a13b6e6d387771ec93bce64d9030a1b7436c7798edb1d55374e70690851d3a449a747d2191e4133de6d18cf7228946fe79d91271c1a46fc8c78e8e96bf2d5c5af9127260a38349bb8e8ea523445c6388ceaa35b4d1c77b91ac9a0310d468051bf967a2bb278dd36317962f4478d5363973e340c6808ef9086934065cd8c731a024eb29acccdb1ad54446576911126b23f5475b8f3b1d3a421475b92f726c63cec68391bf2522374c5b38c07182630646298eb71d7619e474e8b451a5638748318e4f1e16442c77b8ec320763acc6c08da3079639046be8a5b212a40048b591690f9230ec68b8f551eca36642d68ca5199243ec6489054a523341c8df8f3b1d3a2d9c6038eb71d7619e45a28d2b20c6393c724910b1dee40ec75983cb1c8235f452d9290a6c74d8c75b8ebb0cf23cec74e8b451a564eb478e8e4f1e16392471f8ef71d4e3b0c6cd82a5248640ec7598ecf1c8a3e0c86d8ef31a1e46549148bed1f0e402c6c48d87190642343808ed3168a2ce478e8dd90f9a0f2c7209107269e33cc3fe8929081233c45a9911925ea37a484c92592649423682d909922314d8e6ac8ebb0cf23cec74e8b451a5634d470e8e4f1e163bdc7538eb31d9e343c5c887011da63f1c53188ab26c6423482f8d2715d60f9c834901122b6233c5ef90d0a6c735643808ed317222d149b18fb515d5441e3fa90991a014d8e5a28d2b26c54a4694892a0a2232bb49ac92f71faa3adc70e93ad1a562d147f487f515d64264846911125ee34ac3028e1d1fd201848838b4515d6423475b87f521322d5c9d68d291a564dac846868d1d6e4eb460c8f21182a4c8469a8d4123c94c8699082970d5630646ec8d2b275a3c748138f6921a6372c6f58ea31dca3a1488f8d0103e2446472084a71afa296c9b853219d123bdc75987cd1a013056695908d1d6e4eb473c8ef71d661f346804d29a35a3bdc75987cd1a0144467458eb30f9a3402751d3ad0f9a34029accaed26b23f5475b8f3b1d3a421475b8ebb0cf23cec97b8b451a564eb47518eb71d7619e479d91111ba634a481d8c071a0e2d9c60a8c1918a62d1469591bf1c3a418c5b28f0b22161e247618dd925d636046d186ab0b0649bc3ec83d11d0239148398e432656429c71884d3164e345c7aa85ad0a1e22a49908c2f1dfa31640a0931f20523a0c7ef4d299d3a3bdc72751119e763adc75d86791d3a3c2c7248ec30b064642751cea31ab244449a387011e1640ec7618d291b4638742698ed71d024dba694cd290e022e446ac8b451a5634d46ee8e1d20de1fd412d9065202233cc7e380c9119e25a48368bdf175a457a837c701172235645a28d2b1a6a387478e909920de2e4469a91e515d541be975901111b6233c7868d011bb22eb488c906f037226ec8838fd91bd63f1a694d08d1a4e2bac420906919e63f1c0648701169634d46948b91175e2ed45e591e521a221040fd9067269a417a888cebb0cf2343c7678f0b1d4d457e8ad915f22220f9a9b7d24307ee4d9a751cf3b1d3a3c2c7518ec2a6b32bb497b93ad1c3a3fa43fa909917363402751ce491c7e0a947514fd59d6e3f5475b93591d6e4dbc5e0903b1a223a748d5909121094d66728935920763aec95686791eb648e484192f71f2a39448938e9d1d6e3aec33c8e1d275a2d5c7508d0d15da2dcc44e8b45213a05cc4ed816d218e426484b87ef0d1a4bac5ba9116a13b38747b38e3f1c924a841ca80090f924254720909d1a6243cc87690e9168a38743fa905b25d637640f88c07182a4bd444c8f990fbe325462c8c4119420a7c3478e9b0ba633aa84ed099173634027eacfd51d6e427470693b715da383475b93ad2456449c75d903b1d663a7433c9239173a3e529dbd0851d3a449a7eace5126b23acc75d92ad0cf23d6c91c908325ee3f5472891271d3a3adc75d8679207638749d68b571a1a2bb45a293b702e6276c0b690c72132425c3f7868d250a3454707911716e6378c5ba53b7968a40ec70e8f671c924edc95087c9212a46a29dbd099173634027eacecf1e163a9a8d4cced1c812e766958d631c3a2d5c73b8c07173a05cc4ed816d218e426484b8a1b0d1a3da46f588ab14c6390488b8d7d14b645ac8bd8ef30f9246a49508e9b1c921cb43e685d9144a3f549db8d3f171634da5cecc071a56358c70e8b83229e3d9c5ce872d1c7e39247b48d9b1156298c720918325e9427668392f7237e427469e8aed1ac6) (ReplayFast.packedGroup 6 0x3cec44e87f51c1e4e7470e8a0f1ea62e0495b8aed1c3a46cc72a84451486328c2388bc120b637648988e47114237f46e18d7d1f863b246f58e64a56f2dec72a8c07088a3adc75d9127182e290c95b8d11180e2bb48d28f21088a3adc75d8be7224e305c6f5891b1df234ac81a4ef99d6e2bb482d925d1bb20f7c7238eb31d363a2c77b8c691942371473c8ef91ff6368c94f853924923c4490f4d11a262443c81a52b79caa301c75b8ebb17ce449c60b825b19e2394495b8f5b1cf21aac96d917b0fb14d367458ef7266e39e2699cd331afa391c82d50359ca24adc9e1ce8b1eb640ec7598e790d5636a44fa93c29ccb04f47fd4bc188e2301c2228eb717ce2bb48938c171a6634ac7288bc108e2111475b86ab1b5227d499b8e651d161f64776903b1d66247c72090351b864d347e44bc19c1242146d2917b03361f249a88f651bd637f47e4534d9bfa447a90ecc891f9d4a2603e92889c23368c90f8e11243945ce4c48db8a2df370c64d816f0df645bc71b9172a4530ca49144f4d9b8a3d3400487c91dda386c7fd8c7b1ca548be3408d7d118248ba5bccfa916f23f02833c2f922e5457e55985831cde38a2837ca4d22654dbe40888c11806406a741cda7243d4a9647f92a49dfb0e947144c2f8562135481753719b46326c1d28e531dda3a040048337228a22a481753ad9af246b2948d29127594ece63993b2a22331cc88851ad98e646b297ad2f527594cc699893ac9ba731cc6e9508598e642127eacc731fa94e4e6399392a45731cc915501598e640529d7cc73275d4d1e6399346a5e731cc9794ee79dce4eb288bd11727593aee6398ebaa09f31cc8274f5198e63d4283fcc7320fd43f663990fc98ef31cc63b4e9b9d364eb277bcc731ded3a2e6398e8aa23f328c8c04e858342450a772cf4713563cda751ce4f1d3a3b32869c8c122363acc3408e90a3cb35f4084922ea643303483e4c1584ea4772782c55b030e36b478252d39c1a4bdc4608e0d1ca24b4c97b52bf9af24afc96d51ef93ea47ba8cbcd9f232d47d660292fe9c2b09d41588e5b1c2a3c72903cc05092638741a992070fa22cb40fa8e61215a38c47218d8b1392312462c85ad0f3a053c8098bf92051365e526912e9dab328c3788ed499df05bc64e82cf1d8d416682c8f6b19de3f3c2a58d971b7e33fc8124d2990ee48b28cbc395071615f46028811232e488297dcc0525f53c067808d28a32f465c3e88d8723e934a66ae914ea6ab15f49aa4b53994236f45a94f3d859e487c79e902e9f6b43cc87482350fbe1b4c62c4e5782de395a944cca11b8a44aa61cc2fd22a12f5e7808bd6986f2bb472a8e1d0fea48248874ff58afa3c5a605c8cf175e41b2923cd2d04f2491a5f0cbd517c146865cf8bd117964682868cf5d21314b7672a8e1d224e3b347068e51230e4bda8b6cc0711324b748b64e4d91d20da40778e4d1a3243445fe87c9164e41e468e8c0b181143468688ff5186e30e4944901ca1a319847ba917e96c3300c17c8fef0cc23dd45b04ef9973e3be2999cc73210945fe340922ca35f46bc9d6524ba5ee2f9c9254fdf82823f7a754cea924953c1e3e281a3180237829b9cbb126e64262792cf2526c536c66c18c6918ce1f440fa90bd1b62370478351319caa38744508b211f4d4d466bc935123453c060b990989fb3420c97b50db9dae436c29e8fd8a1332e7c5cd8bcb17a23c0484c4db5a6c632c465c8f249e0332b46578f011df139be7378e329d1f3a3c8becbcd17a649126f2c4d515ee439a69cc32b1aca453a5e4c681179145be64d81951c512e4e8398e4318b2238a67ac9b905d633d25cacb9517263f0290ccb9b243134be4308d2f1e2948669d68c6524323a6a638cc6f18e213548408c9b032a40ba7c7cf671c91438e5a290e2a32f20448cb4fa1852e3e8268fc8111a3d4a966f892a49bcf37346f38f8e9cc309d47304e919b9237dc748520f871e483a972cd6f03ae4b92627cc4f1a7245ba8c2cc4f2309303e6078c731bc930366068c4f22f9300664a8c011b69316664a8c0118b1448e6d091229dd3374477453bfa77e3872851c40d21454bc66bc92f0a45f300c91751dd86a64772755cdbd1d5539fe2b78e7ea73b4e7470e52d39af24b4a901cc0724053296652913122fd4cf66cf933ca5f7149497d5337982e44c499b535b980a4d6a91ac0c52469496e302925aa38b12a48a753698d0a4da2970cd2f25c13f467e88e1ca5d32d249744e679692399a956d1c52559443e5a2910ea37746ec99951c797ce471a81fd03f26c53e0640a9064a497492c70651d99af211c48ec4be19e422f847c05237a75a319c6379236a39348647905099a75a16a484c8e030d1a3be46348e9a9e833d047618be7239239e25efcbdf260a3c2c7614bdf96ae3c2c7618f3aa2b7111472053ad98e64eb2834cb271e963f3260ecd6103623072693cfcb181141664d9873720b1417e93f9174a443301491052598342301438d935ca64b35848a54de9834a3ec2940c16f250145e65dd91789d1f44c47474cbda2623a3a680d1311d1d4a3e898928ea43344c490c4ec1a2622f547604f81a2623e02768ced11a0130ae8988c2aa08b44c482250b9a26242e2663d131198d414e8989052a0af44c482b5055a262415285ed131217942068989080a08f44c48235079a26241e2790d1311e41))) (q (q (ReplayFast.packedGroup 6 0x2f9c74e8e4f1dee446c60987d92642354c6889236982732e46588e8f088a3adc6d1937d1d6636d49729236a68b324464b8d7d1b5e301c52d9344a0cf419c6818c750d562bb459e8da318222d9c6098c171b023a947a88d0315da368c6088c171b5e36043ec8eed0012487c84790811e4a4cac6038c2d1caa4a84853932113ea36fc5f38e9d1c9e3bdc74291d2a14f340c74083db1dda002448f87d920e239148588ec5215e429c6fd86ab1b46304460b8daf1b023b6c7b28d171eaa4a84348926d20ae30346338c93192a31bc9958c07185a395483e850f1b7e15c42298903181e36cc7ed8fe31f3a406489e8fe51d8a42ac5fc8fe718ad3f967f28f4f216d3d4698e9195239a4df45f59099160628747a88c97192232c465c8f19278a0a5c5f391851d3a393c77b903b1d1e111475b8ebb1d6619e491c8e3f1e163a9c6f38daf2656301c61691d31b7e4c826f3c7c91bce36bc6df8d7d209a43bc87d8c07186236dc7b287591cbd379e720930d25ee48348c68d591bcd419e1e891cd160628747054e859d1e1112847ceed00121a447b2521f8e0e487a80cd0b11c623c1c7c58a891ad53f8e1ed84d31dd23f8c0a090189f8b359c04b810f1f8944e66c591389f8334ac087936aa6cf3bb49b34fd397221fd480888cf175e41b295ccc750c0a1c04766530d9a622d14986523fa47e4bda901c187180e35e49d1920311324ae485152659b4a4992867c3951f4149968d18c090afa471a5aecda51ec937a65dc8de8984b25bc3fa8391184932168e38d79190945ae603916aa0b3050478bc6d51e0d2e5660f8c112516327e63a8d3521321fd4982912717222d2c70692f71d3e41b44679010995f31d46488caf193e43f259dcebb0cf24a2a775d0991486124c67e80091eea3d1c5938d1d1dd6418c4d58de31bd637245768b3d167637bc5b48dcd1bae3b045ca8cfd164e347477592190e8a3d1c24980091eea418c4d58ec11022496484c8a432036311c6f18deb0afa3c5c6e48f4b21ba43d478883c716d236946e68dd71bfa4bc482c8b5d179a2f4c932917d08562a4c2a88e07219e37dc7e950599bfa0684790849320b12e567e48b951f82423c215505999d63a3c0e7862f190e41627e0cfc916e23f02697d03b1d6e39048e7911b1ae234ba634cbe517c631a40048ea11d0a36448228ced20a6327c83353af98ea368c9d78ea180123d927caccb1197242466848e02a6e72ebc9b94c4b97ca2f8c6258daf208946ae1cc86af216d40d61b6911e9df311e4329881a9a230f7c9714bc79d7619e265bccad196e3812920d09912de49029b1cd691eb949169229362a2fb45f49b14e8f9d1e4d8a5cfcb9f178d32d665a9362a53b4d8c04c8195253948f691e9362a3372e7c8cd5249a4924d8a929d25326c549ee5cf927aa4db49b49b14e05973e3812784cf0926c5380e70193629e532e7c794519da33a4d8a674cb9f19d1467e8cf9362a2b735e483e526181224982926c6912289441e6cd91069adb35b49264ec9980e41ea90cd363233e48646758f2097cf42643fa8aed17ce449c79d8e0d1d9239429adc68126b52f0e7608bc322b53d7e2b78f5ea5234a448d78c6f21014e1e7608cfa967334ac69a8b392262263c70e8b4d270d46fe0c38f3496bf2d7c8df4eef94b645a25b9cb7316f6404289dceef22752dde98e8d251dda4d328a9cb7722a539966d6815b1f992dde5bb914a9d933fa497b4fc3839e414270cc471223d3fee7e68e191ff548fe5a2889d24e248fc5078e1c97831bec88f53b19af220447ed4c858ece47ca643cc87190a42da5a4cb49113a4ec29e1c62f061a3daa5dfc767052e2efc950508b902235e46018f6500122c9c7ba8d1d2116406a898d09915723e6a7b1cca10fa22cb40fa8eb11ec642f45008dc0a14b42640b9914ca5173a7484c81731e164a2a7a6d09902e635948a64bfd97064c145c8909916963d72922c099032a49126dccd2b01ae02445a590649b4336840998fce9d573aac3a2815b1b712ffe5ff8bfd20f533b62cd9142a69b2f8c5f29044a30335f46bd8d0c9b83370427f9180a2e7327c1109175225613fc8b94b6b9e1642640b98e9d1d862dac7245315a1322ae498a513b97ca2f8c8d18c09260a15f45fb8ec320f21f6489d50f79aaa085c87b52bf980e226495f52b797ce2bb48938c111e7646945a28c170fea3c8422292b7222e4d347f493a11a2a39446768e8b1dee3bc473c534da56e445c8d28f21088a3adc5f38c1115da3cec8938b45182e096c3fa8e1d1caa4e748d98d3311324d347288d2b221e181492f936b07be391c5908f531d663a6c92d8b7b1d163bdc6f590271cf23a246a882971e9933b66bc8eb715da2d1475982a3223633b49a64ef19b4a35e46098c171b5e360435589f525b6470c77890a50fb20f4477691850682002483e8f65270a33246524ef19b9a3bc29a6c899180e3adc75d8c1722f6066c9a6903b1c8208fc9a88da91b4a3d6c73c534d982e4d3295bd1a51e4211145f38aed224e304479d8b45182e1fd47078e1d1caa4e748d98d33256e296c7238e41221e40ec9a68e50a56f2f9c6088aed1e7622743fa8b451c1e38745078f5317023954603939d234a3c848938c1714864adc6fe91311f92443c6f58e51278636948bd819b26a14f0e2228eb71d764f0a95bcaed168a46947908be71822) (ReplayFast.packedGroup 6 0x45ec40b84710e0642048998a7d209d364e6168ef721a24ddc73c922b25423d9c74452dfa5be30b460288c126ee39e480f81f51c4e4a847b38e88a5bf46b48c7901f1cf207d47b38e2725423a22709d2a11ece3a22915cc752132434457688c11dee34d470e8e55169a48ac60881a11e82384c96f8de31b2631d484c81a11c3a2d3472a81f51c4e33f48a192ad211a0c049668de69b2748844088bef255a423445083011b2642645a6908d07be4b3459f91911c9e49848fc4d939a1600248768283170a41b296fcc752132340c0d08c111caa301470e8b4d1182407c96f87d103ea364c9568ea51c4e42349e4914307be42f48c89261266948ae84c8c7521a22bb470e8b4d1dee46b491592ad211a0f7c91b909918ea30b47928aed1dee43448d693771cf248ac9568d2b1ac64d1c7278e9d1d9a3da46f58e1d1caa2d348468b2106020f7c6028bd520a63dd46888c3b06a61a1c3aa8b8f24fe14e40038e471bce4b2c8a78c171be64bd46758f6b1f82231c7444e47a1320f7c6ec8b4d1e423a6c2228e471a6632ea829d0991e4a340c70e8b4d211a0f7c00492a11d123f0482f919120a6120497a4e139a06395460288c10eaa384c72a87551b1a362c2928c05183e407c3e88b2d03ea364c9958e27034242f40ca91429c27407c7098e3c971f379c966d0191bfa2ec47d94b3f9a0642646fe8ed1173e35b470251918b1e4bd282fcd03001239547b28ced1b22417c829522ba00a393c74e50d1a1a23bdc91591911cf148ae63a908f185a42646818aed24564bdc59f8b45259a33cc8088de3107e233c8a68f4d22c6476c6a18df31d162e3c58f8b9f1ab60cdc7148de6a32331d484790991e362bb491592f7167e2d1469a92cd263a3bb4004919118ea2cfc78d8ef7259a4eb474493151d163ccc77891aca32346445c893471a5a3d4c6058cfd2022416c7738e8b142e233c6ec8c9f20da2e3c94f519198ea423c78d8aed24564bdc59f8b451dee393c74e92711d993a8e63a89a91d45327e85391491ac2305a9d6cc751e364b3498e8eed123e27d48fb93ad1e692cfe63a8d031e3648ac77b8b3f259a434464f8e8b18a636948c88c75185a423c84c913d259a3c6c576922b1dee4bdc8688c9f1d1636945a28d351ece393c7448e9d052e0e543b38bbf25423e846f580090f922c9c6fc90ed1f06347499e8d87237e3cd45f58f1916f634e45d78bb517962f448268f5d17c24bd46a18ecd260a352c6a48445068208fc8a78d1520b63adc8ce8e47041e44747df8dfd22d9464673c8d81263a1aac4fa8f330fb20f447768e811c8a46449a391ad20e638c48588009067a0f6c19b8c0d22764cdc6bc8ef120ce4e1468b8f6520fa30048f988a90a1e33245468bf920ae3eac6528d6b192236d4763932918d63e9269ccc752132340c6168e37168a2e845d48d3921fa416c53e8c83118e35146388ce920023b425bdd08f18ea383c40a8ecc993f31d497b84750a063b347278e9ca1a331d478d8aed24563bdc7278e9d18ea4bdc5a28d351b6e3b345c890d09ea7423c84c8b451a6a2e44696905b20222eb4467906ca59b3c6c63a908f1e4a4264576922b259a3bdc97b8e79255a46ec6958e4f1d3a4ae47a98c7521322bb477b8e4f1d3a30445b492dd175e327a7a9cf3b235a2f9c70e8e55273a2c847458f5320ce2dec8138d67182d2dce84c8b451a6a3f4a966cc2d1e4a423c63a909924563bdc97b92ad168a358c69592cd1c9e3a7495c902720222dcc41f92dc9817423c84c8b4b1a6a2e447c088151c3a302c8084c1797962f448ce4d719fc635cc78a8d7123393e5e74285dd1f2d44ee4fa8da922764e02963cf251a564b1a7c0d099168a2a746968f80a00b31d46818e551c3a20448028da5211637248938d791b9a305c9b788c125a61f440078f75199a3a9468e905319fe2fdc9e24db7a11e426470e8b4d1a6a395497b920920b635247ae4c31a11e069468a522fa1322bb470e800b24be40ec75b8e41245e3aca777cc071afa3bba917cc752132449c7068e551d9a4c1452d922f186e4bda921d0992486446a764cc9d1d9143be5a79098a2e731f463f8c7b252e45cc03c9024996f32dc684504da13234d45c88b4b1eb9379e68191a11da149366818009243e068492690529e832e4499a4ea998ea3aa273cce79183e3d027f3cdbb1f9d46ee63a909923764ab488792f69fcb301446083531f1144f61e99098a03325bc84c4f9d948642627f1c2e3213149b643f90989db713a484c4e8581ea4262853cab9213130b60b990989e4b096c84c508f8fea42627a8d37720cd34462b790069827073c57b8a60a4bb31d48938e0d18764bda6adcf111a31401e6028bc8a68b124c0d08a60a2bb11c46038f6520be45743e4505f9946301c238905e9d1f369c3488f649b6b31d46f986ab15da2cf46d18c1116ce305c6d78d81192e32446588cb91b6a3a3c3fa84451d6e3aec33c92391e163a9c9a280091dda43ec98e919526fa301c72a8be71d3a393c77b8eb32236497c8d3938b24194d165768cb919623a3c2228eb71b6a0f4c83392491afa1aac6d18c171b5e36049a289f5263a4cdc7b287d91dda4a849948dfd2642247c6a991a31bd6401c6a28d5b1d123bdc759925d22354d165768cb919623a3c2228eb71b6a419c9248d7d0d56368c6088c171b5e360495093451caa)) (q (ReplayFast.packedGroup 6 0x340c5f4504f9a0631d4827507f9a0631d483f50fd9a0631d487e4c779a0631d463b50479e36411a786cf0d2075415e7598d90a1573c6c83c4ecf98ea3b3a893cc75224d44a663a9128974f31d48eb51a798ea469a724cf1b1c913ca66818f289ed33c947b451b19db646c2836d06d213133a66818ce8a39f473c6c851d39b22474c84c4e0fa11e383a68ad08f1a2938e69368e38974730b45d14d739fc635ca8b2cc2d22c9458e6169162a023423c80852ff985a453a804cf252011452e853914aa293429c8a451ad9db609f2742cedb10353c567f18f149f933e747e44cf19e4a33c27e3cf251f8d3ef67428fbc9f773a147dd4e2f9db638ba7d9d0191f653ec680c8fb09f533e747d44fa79f3a3e9a679d08f19e530ce76d84789f2740647c94e8da0323a3273ed08f1cf9392e76d8e4a9cf7423c73d5119a14e466c88c52ad97362f828d0cd0323423b42981d09916d22bb40c3905b1a5634b4983522b98ea340c6488c9920fd410e2be89f52085326e6818c911936485a70ac8c11c292ede84c8bb70a7e2d025d5cd471a962eaa77bc7a716a53a2e7ad8e78a71f4e3c84c50d198ea340c35c87a718ed2d268478b48a07740ec6c8519b9a06466c4588ed0a77f32747148d5b066d36466c890a718ea340c9df8dd521a23a2c78d8ef7245623041fb914922964c0c6fe92ad1cf209d46198c751e363bdc9568e79277e43441c58d9d235a300c7304c339d1230cc60192fe986746b45b4806318664bfc6238c05174e0f447768e811c8a42ac85b891f001e407482b82751182003c80e8b6924264a9c8f992f925e21c648bb5213a426393c74e5057a0ae31bc8d780ef04ae2d4462b837d254d2e9e98e92131c9e3a72956d0a718ea4efc6ea90d11d163c6c77b922b22924ab46168f66a55b3a241c591ad21964ab489892131c9e3a729dfd0d11d163c6c77b922b277e30fc5d38c2325fe39e451290a4a5ff31d498a92ff255a44c49098e4f1d39308e7458aed213238745a68d351ad23d728ead0991ad247525d3cba71b2342645768e1d169a3a2c69a8d691eb94cb66ce8e5ca45735549158e88a77f434478d8ef711824efc99691171b22308c745905d16a241748688f1b1dee23049df932d222e36446118d1f0afa2ddc7518e789a3f36448688ef720ba230468f914d263a47bc1e88c8b269145367518e789a3f4efc996911721a23c6c68f8d911dee4174460914d1cf24c745bb92a723de0f441be8ea52156404c62b80390d1d2d4663a9315255a44c49098e4f1d39308e72a8353184545366168a25229936466168ef71b9e1aac8a68e78a5f3364497c4c239b9239541418c051d4a1f44611925ca65b4cb457b8ceaa65b4264745905d21a22bb477b932d1bce4efc4608d351ad22e6c7ae92f519d62d4443b84d51eee30ea996d0a7213234d46b4932d2436083449a8121233a3a8c73c8dab1cc22d447ae532da13234d470e8b4d26c53a8e6168f66a0bb42645768d351d162e9c70e8b4d26c52e9e8538c751d163c6c77b8e8921a2393c74e8ba7209a2bb25d3cecd260a3e6c95690cb90224dbc6bc90cb001d2eae84c8c2d17562e9c82e53bfa14e3c6c5768ef71d1643449df93011d1248ac981904d1d454efe63a8ef71d16434472a93bf1abe357495691f51cf14efe84c90d11d163c6c5768e1d248e3bdc9df8daf260a393c74e53bfa13231d470e924711824c0c7278e9d1d9a4c149df8217255a3a249b78395265948ae63a8d5f1aba4ab473c91f716ed4c0e8539302a77f429c7cd93bf167239e2745cf1b18ea30b48688aed1dee3a2c9158e1320c630448c78e7917fa393c74e5063a35a300c9bb8e7920c630b463a8d0326ee39e46018c53118220443408bef17da3d9c9568e891ac6366c14b92a11f42453c00487c9164e0f1c7888df31eea38dc8768f8318763c647c387551b0a36246c3917b25be413c64c93cb21f6022c3ce90bd013240ba831d29b1ece3a22709ce8b18ea2bb47098ef716d2393c74e904d1d994d76408935ca5bf29f46384e13985a31d46818e1325be48ac62990d111823bdc8d68c0326ee39e483180090f922c9c1e38f111eea43b48798e6d21ea3e0c9b7901b18024ab42a68bef17da2fc46b18f67229e3a246f98d9b052e402c7c38f191b0a36246c3917b1b26336c53e8cd918d641fc3478e07188204249e54d9398ea340c8798c01216243d473690bd199e0be404590fb1c0e4f2c3ce8c6b209e126c6b55063985a4ddc73c92a11ece3a22709cc2d18ea48ac8688aed11823bdc70991ad18064ddc80f8e7903ea389c9508f671d11384e84c8c2d18ea340c460918f034239e470980090f922c9c7ba90ed1f06418c61d922d255a30fc6238b5117de2fb46b18f670d1e423478c914f1d1237646f98d9b20163e1c6448d89226641fa709cc2d1c254b7e63a8c2d245643444608ef7180a4b7c6168c751a064344602922b15da230477b8d93185a463c73c8e13185a340c84c8c75231e39e40d08b690f2a0d4c46080090f922c9c1e38f7521da3e0c858922110222fbc5f68f67255a3c648098e891ac6366c8058f87229e336c6c48df3227e42f424d8caf20fe44bc7278dd91d3a42345a58ecc9b2746b49bb8e791b2600243e48b271e223dd48768f8326de406c9568bef17da358c7b3914f1d1237cc6cd829720163e1c78c8d891b0e) (q (ReplayFast.packedGroup 6 0xdb46f58d1d18122fe48ef4c73a38e395470f856f1c3a20446018dc91b9a36bc5f2912711824dbc96990cb0fa22cb40fa8f751bda11c4654836d230a3a948548eb1200e484c6398f6715da38745a68d35234a360c83d8b851bce2ee465e906d088a352c6a4936322ed3d9e83f8af706524c2c0e791df08fa1d1430f8c3d1f6e456a9b1c00b1e293f467e891271ca23cec704908522622bb470e8d35169a4d8a803ccb922824f227e8d1c71d763f446018aed224e39446958f3b1ac63da459c8f5b200e3d9c7448fad1be63a2c5768d63214a373c6958f691bd620fc70b88c11bba37ac8d2856f1a222f6c9148b2d001e33ac76b8f211c024dec1778e409c2f446c5a6908d07be2f842228e171bc611440778f0d1c724bd270bc68115da2f2470b93109d17300c57690572486442c4558a6317c24bd422283531d1645da7d6d1311eb63eb473c500795da387492f90570d0239542b78aed1c3a2d346f58d631a56401c0078ed726213a2e61d8f751ddd3f468938e511e76383457692f717ce3f449ce8e8a9f5b358c5a851df8d0215bc8ef8d109f5f3ebc6568fac9e1f35946b08e8a98e33a0419b8c709f9f24ac2f38fcd1f9e22bc7875383852e1b549c14e5da7263af28c7cbe517c6368c8c793771cba3b74823517d8e0e1a448be537195da39ec8778ecc9d6b34ac625cd6708fe3da292ed1271c1a4bdc602925ca2b72f945f190ab1896456a911cb451a6a06945dc9222a25746946804eab800e08846de85b919323aac8954cf3968a27dc6794e8f9eaa3a3c85e52118282484475a8f1e9b2f37146cb52e387be4b8a817c3a519323af43ec8eed1d023a7c0048337228a40bc670937124253a7e0ca8099242548ce44e9232a0f32d9c5ab8eb715da421474e8f3b20f23a7c5b9507989262bb42c18da9263a15f41e88eed18162ffc48f8f23235d2eb65768b45172234d480888cf20da2eb45f053cb9c3a34d484284751fa539b697b913123193d066b48f5b1e363d025ffc583261545ce9a290449caf211c72b5137856244da86bcb9b17c149ae8949083226249ac52f918ca1e349b497b50eb865635945a852df9e364b7a82fcf1b20bd3a2678d8e88a2773c6c89d5243a486364263fc5831dda247c6d491a298fb3c6c6818c7d18fe31ec6c18c6718ca314c6d38f6500121f2459383c71c4e3c4477690eb21e2435c86e8f4b13b23af47e78fcd115e45cc6818da718f631fc7b28b271e963f347e788af18a631f45f283c72162360c3e48bff001239b46338c650682056c9e590791a06360c6338d7923b24c840999080a0f341e42498f4719b644fc8408d5b252e40d45f887030032244c70e8de10f3a41ea6adcdad1eca06847fa8d5b164e361c0358f83267a3c3c0038fcea2e745cc8408da119b64c8433793cb1afe40946088899180e3d3c816907b06a6249c23b8d7718ae46ac70e524d9e364932754cf1b1d513f167928fc49f833c947e04fd39fa6426287bd0a721ed423e9869098a47f423c91f5019a03237a2616cc2d25953096612909896773c6c59d4d2f9b2242646bd8aed234a0b8c69791c9088931a678d8c68a75f340c9d74ef99db63be25bccf9d16f140ee81d8fe3178536e66dc9098a6c74d8c84c5153a14e454a939d08f24e54c9685393249c8340ec720811d12624e1a720ce41088a339457d8ec09ec7340c78d8f62a5233c6c948534d9e364d328a7cc2d229d35b66b69098a4c3498484c4b6b9e362daa5a8cc2d229d4a2e78d928a9b3340646cc4b779e362dda6d8cf1b1b6131c678d8c7097bf3c6c63a8bde9c9b3c6c726521ba14e486a96ed09918ea4b727c7cc2d1e363e3a67dccfb20753b3663a8ecc983b429c60e53339e364cca61cd0a71871491e9239098986f30dc84c50d3a1a63642846d08d2131499e7f19266a217442c84c52e3a5c642628bcd179213146d68da9098a5cb4b9484c51b7a36e42629ded01927794e6661692ca969f2d3c84c53b39a0631d49d94b5f98ea2d7a888cf1b18ea44425d4cba921312e7e6818b9e98e731d46399398a4733c6c63a9238a38b30b48e2534fa11e4d3a842cf1b21094da69b49098a73b4e7484c53939a0631d49c95251a032494291ecfe324794c0685393009ebb3d7484c52e1a5c2426281ecc2d20794b2661692c896b33c945ac4e9f98ea3a7a80acd0318ea40529bdd37b1b2148c691890989ec3429c7b053a1a11e4e827f4d08f1fd14e2e847938aa5df423c97752e9a11e4ba2975d03b211e4baa8dccc7523712d5663a8b55213149b68879098a30f461c84c5391a72242627a1d03b1e8642628c6cc7523194a1684792849ccf423c73350e3a1c64262973d0a725cd49e693c90989ecf30b47b3528f9a064a3a988d31121314dae792936aa59f30b49674d439a86426292fd25f213148268479208a4f7340c93d5235a4da48d293ed01924f94a0e9419098a447488c84c5271a11e49c28a8d0a722a148ce8479232977b2ef484c5269a4d2426290bcd03242d498e9318d90a4b7496c84c526ba14e49aa8edcc2d23b538166818e049c9f30b47b3505ba0b642628d9d1b32131419683290989f0b3e146c851779c8240ea88dd11b1b214bc678d8f0a98573c6c61550459e36411285ccf1b21713cee63a8f3a998f340c78d8cc6a0ab3c6c6819054a17b340c78d90bca427340c78d908097d3) (ReplayFast.packedGroup 6 0x23046a9905714c63f046788e891b964cb41e88e45216e003c6ed8e5b1f12435c6f38795088a48d47864c4f9ad23d729b1caed224e383460893051f02498497b91f51ca14aa63558c052552362c6a9c2750d5636dc68852719c3a2bb45a29270990b471c6bc8da9180e36bc79d8b571ba236045768c851c3e44ec8bd932122ee37ac6f68d531a624d8a733cb9b25e949f676084451bc61e543aa8f0d1bce1f9c93e92f49b6f3604596932b276535d687791b320ae27448bb5185a24e39448c291311e753c5678a8d7525e93d0e353925317723ec28c2caed18224134982502b829e40aa7e8cfd115da304482693049fa33aec33c91271c1a3cec8e38fd11af2461497b8f4315da449c706918525ee2d148e38fd11af23cec75d8db71c3a399c6278fd1238e39e44ee92029cf33f440c38db71c3a449c706918525ee2bb45a291c71e763aec33c90d7088a39e47ad85031ec243dc7a49273135245446a88f0f1c12327c6fe8c731c921d1448f83870ece0e549a091011e1a3b4c53d91ae9cf338746038aed224e383497b8b451af239e47278d1525d63a246cf8767072a387c8df90e122ee247c7868d3121d243cc057905b18b2379c6ec8f309ccf415c84793a11c1e3d6c73c8e4f22163a2497a8be11b3e22648b584451a3a45dc11f93509e87395488d938b20ae435c2228f43030e39545768b450a0643dc7a492731cce38246f181a51e1a39246f3829f02821b543b3839521863c1a7a1cf5b1cf2393c9748e891e1a367c3b3839521c136de8938e0d230a4bdc5768fd11e763aec9c590571b6e3d0c79d91271c1a461497b8db702922d247e88aed2716415c0c39209189e2d146e691c71d7646947b092731a8e35446a28f0f1bc608049d18c732076247c765931a9e873d6c73c8e4f1d12367c7a190d7088936de8938e0d230a2bb46db8f3a989f449c706918525ee3cec6278e1d1a8246146f98ebb2196449c70691851fa2471c79d8aed0d723c1491f91aea197432c60b4d41a716415a865cf0f15da449c70692f7168a34d48658d691eb9313e6f98aed224e38348c292f7168a3cec75d8d35189e35047ae4c73a38e3f440c391a30e8a305a86ec7670e8a3fc2627d1271c1a4bdc7b090cb9eb64bfc73c5185a38e3f446bc8dcd1b5e2f948938dc9180620448c288c126de4b4c86587d1165a003c0fa8f751bda313c75290a9215a38c48388e431a3a437486f8eb118e63f448e3936f001e3d2c68e8b2d20ee1f448548ea517ca3dd48658c4f1b9a372489392d3118246144088d791b5e3b647178dad19fe4ec45fb815b0682377c6588cad1b7633348a08db120fa2fa461e868f19024872717cc17230a471c7e88811118237346e4912725a63b647179007225611145768b4d26de003c76b8ded1c4246b49728bbb07be415c77c84e120b23c328d6caed169a37b497a926722ee2ebc5d98e4b235a3a1482b8de30c5a37644e88fdf1e1931ce88d84711132296c6398d7325aa42f497c9023217a2f646398e31215a3a94460881115da15bc86b844522ee34c46048bf917ee2b0c67d8fb717f2360c3788c7923be187c9904fb79f6e35c4721861f140a41f461e8c430d1e272467191aa9ae3477c6ec8d710b5e305a811d023193a1d548188cd518aa272462c902915122fe469352f99b9a471c6e4912725a611c49b787d11b5e35e460188111182432c5968ea52152003c68e92d5217a35cc0fa8c7314b64be48e3936f0fa237346e4912725a611c452d8ded15da42f45ec90d7088a45dc1e58d311ae2144460b52f9a0ae15bc97c8ed717f22fdc8518f1f0de23edc5f4932121ce30f466e868ea5f34c2c97c8d0520fd315663d8c54a35740a462c4c09a616302483f8a6b2356340a96accb9265645046c692d51e3135ce8e38daf18064dbc3e88b2d03ea37346e4912725a611c46398a5b1132003c68e90a91d4a37b471090cb118220446bc8dad19fe4ec45fc8bf71bd61d1482b8d73187a325c99083571b7a09648288be89ae7471c6d78aed0d1e450466e8cb91a062fa48738df3095a435c2229177079634c46b98f151c0a35d476892f50b4a4dca639cc930f3a42f40e7907f1a07360c6508c48a00f3b646e68dc9224e4b4c8d28109200e34042225007a3a62bb2717cde715da2d346f68bb921ae11145cd8bb31c5e46b48bb86a723ca4bd2920c9b1248249441d18c16a047408c6328df3024d461672a8fd1238e20446e48d791b9a2f9489388c126de4b4c86587d1165a003c7ba8e2108e2461475290a91a3a401c9098d0318e636b467f8bf917ee43fc61e915b06ae36f412c8fc320fd43fe5fb90ff19c211f2639cfd118e6230472a91c71b9a372489392d31132296c6548e1d0d0e4dbc3e88ea51d8a003c86e81f51d6242bc6078b2d08e2432c85490072426340c5c282cf206222b466b8cd119aa3f2c5308a8d17f6403a5c2cd1d20ae20446018d791b5e3f2c6f38a8d19fe36346a8907b170a3d9a681cfd1238e4dbc5968e551b9a372489392d308e2432c3e88ea5118242a4803921303ea3ac40078d1d1c623874343836d1952141463990571022300c6bc8daf18123f6c5fc8bf71b1a354483d8b851ece379c1678a612062378478d8d0319ae42046518ccd17253d9e5768b4d1a6a47548e290851c1131ce72a8e1d238e20446e48dcd224e4dbc9698c73001e))))) (q (q (q (ReplayFast.packedGroup 6 0x45a46c78d951afa3d947aa932b22ee37f49098e8f1996163c7158e1d0016333c0878557023a3ea292ecdc924b93ea63538fa8999f305c8db92f4a4a349447864c4983ea389c7ba8b2d18063f44629905f9eca450c676905f1b1a16b49098ccf1891335e5cd92f4a5a7389c17c8cc7090233b2934c8c11fa2372468084451bee449c6e68da5102249a45b38c11200a422c6bc8c0326de4b4c7668dfd26ba1f44596800f03ea37b46668cd7115238c48588d1d2206484c9328cff192a31bc6f58a7717f22b0c8d78fab1ad62de47ed8c6b24c549a64088d01088a3adc7e88aed238e4c1492c8cfd1fea446c0048d7b17723dd48bb91cf16e249a2680d1a51a0133ce3cc8cf2a76746946804b71a45a378c5768b4d1866354c5b88c0326094e466f18ded0d0e30ca63fcaed1a5622ac1e58f6920b62d2c766525d86a649727e8d1a51fa23adc6808444a3eb2bb46958fc71ed202447664d539182406a733cd2d20b545ae44c916a9767378c2b784e11766379a7edcd791b5a1d147ed4fd1a24e38347e88e671aa6395488d91f520ae160c63f8e5127224bdc46093b3245a406c0778c03222e49849824cf59b8a293467a53b38b061aac576800f276639146338cb119723c748e08e9b1be649246b7cd6f25c531fe72a91271c1a31fc88b8f8125ee34945ab9304a3eb37448938e0d15da497c72891f5256e349497b51f595da43bc9824d539fa246947338f21088a2bb48938d53222e47d47288d2b1fba449c7e88e671aa647d47288e0d255241e497b8b6718223b345f38c369fbb415c5318fdd04ea36e46028aed14c634ac5b38ecd1ed235447304db9a60a2d2c0488db920b641949708fc71bb21f346f691771aa2359c74d8dc52702328473a87d91dda4a7c19e8faf223e3c228fad117234a3c842228dd1224e383475d867925e22bb48fa92f718164c1495b905715da449c70691f525ee302c98e87d91d9a2da45a28e0f190a387295bcddd256e42626a9cfd10d5646947338f21088a449c7068aed1aa6415c60a91c7264e2bb47e886ab1aa6415c60a93051a5a2d2c8e38e671b02497c82d8dd90f9a3f749038ca11d354c9e72891f50afa4bdc8f9908f1af645da60acaed224e304495f8e5124be387460a8be69aa73f4435591271c1a4aa497b8d5316ce304495f8ecd17ce30dc7284d539fa2449c8e390791ca223a49535079a38e2da498291271c1a3f4495492f7234a399c790844515da37349b4907925b9399e7e891271cce354c9938d531cce3f446c08aed1a5640246e68d531fa2449c7068aed230a3f442c18e671aa627745768d2b1b9a3aec8938e0d169a2d547e885831cce354c4ee8dc924ba3d7c4968cea9ebf30147af8d8b1b6d2d5697b8b5526d24ae493692dd1eb637645908c3124b64dac6f38deb1d121aac30e8d9d1dd1461670e92a9230a2f9c97b8c11257249b49828bad088a41e2804d05724be1aac7ee8275180a3f9446091dd1cc21f44596800f03ea471c9828d8b1aa236ac7228b4b2656305c78e905b08fe376480492071b9632846438c76a64f39446d489f5264e23a49d192a7238d4c9e57691271c1a47d497b8b4513ea36a482b908f0d564c7495f8eed260a247c696932720b645dc7c28be108893f76576925f1c3a34d48938e0d25ee2d147f492b91fa63b32954c8c12551354e7338fd1224e383457686ab1aa63f44355911b1caa399c8938e0d1bc63f746f18fd10d56446c7338aed224e09d4460922d0fa2003c75290a9215a38c47228c0125b63c749968e5124864ecc86b861d19723c642228de7228226c48158f0c9fbb4bdc15181a520ae379c2c1861d1c663bb4740891f09a64e4472888e91b523f745fc8f229aa7354c97b8275189e449c7068d5325ee230413a86ab22362bb498e8b7718fe391476e92a72086415c0078deb0682376c6948f97182e2a2c6f34c4f9ca2490c077922d276631bc6754d53a236395457691272722394463f905721de4e2c7664c7fa63a3bb448f89f51b5223a463f857d1e4531fe98e8c7f238d4e465768fe927223b32733cfd1224e38347338d531caa446c6278f8125ee2d5c6a991271c1a399c72a911b1f024bdc4608fd1189e160c35593051b5e300c6db901a96af23042c186ab224e2d5c9308f3b1ca215f4953931d23de3914459800f24592ece5dc8bb31db61a227c0caed169a3e045079362989f2bb488d8b4d1caa449c7069057248612647288c4f15da2d346929305153a392a627d2f718164d8e9198ecc9aa7399c7e88aed224e354c9b191c7189e349446092a91ca2497c82b4c4f9fa21aac9b18f3b15da2d3475d8d35224e383497b8a0f189e3d6c8dd93631e7622748e38aed1b5227d46bc931d1dda3a0448f84d3227637f49a78337193a30bc675534f9bce4d3c92990570e8a268c7708ff0a2774d8c5078f3b113a2d5c6e88ebb0cf24bc45a48b811f9237ac89d51bb9ca246ec92f92c724b6376482b8c17186237ac2c18dab1346379c0b78ee89aa7399c7e891271c1a2bb46a98c11260a49c48fa8c0b25ed49c6608930509263f448938e0d15da394493892a918164bda938cc11260a02445768d2d224e383482b8a6318163f1c97b8d51180a39826a9cfd10d5638747338ebb15da449c79d91c71b5e301c6a98f3b224e38345bb92f7113a49c26a9ce51230a2f9c0878f5b04ea) (ReplayFast.packedGroup 6 0x48b4772936f1876378c8e393051fea38f479b8d7b1e2237ac8d88d2f17762e7c60b8eab1dcd3b967338fd1211a2044916936f1aa6471c6028ee522363b0475c4fe9a11a20447e88da51fd23d948458009238e3dd4772922c9ccf399c86b84449ccf449c70692f71cce471c7e8908d1b4a49a475b93a31d6e449c70692f71cce3cec9a88fd1211a36946ba92d9070e36447138fe91ec94b6696c8fd1211a061c5768da51e56474a9a8d38b20ad4e8e88d93a31cce471c75b911b1c3a3f4479d8aed168a42346d2908f25de45dc68a8f0d212a378c14f819b0f9220c42e19351270a345c0cb823f235e35ac45480bb20514e8e82b81871c3e4e8c8bb8de7193a05bc79f8ff31bda11c49488aed1a6242340c38fd10336499491e81f125e93fce7e8908d1b4a49a40c393a31bce301c6bc917b0c92395c8d74d759fa242340c392d91b4a2bb40cd8f2b23a54b6684691271c1a4bdc73391c715da387c8d991769b233f449348de7211a36941c38e271eca364474f4e6795da2d147e8908d1b4a49a4608857d260a399c96c8e1d1caa43bc8d983df21ae111475b8d7522ee415c6bd81871fe6247c0cd8ecb20ea386c8fe8ee71bce24ec91352d9a5b242347e88f4715da2d1460893051cce435c97787cd088a3c340a792f4a5b34b648468fd119fa2c9c68e800915da2d1460893051cce37642be9269211e07c49aa8aed168a30449828e6703e22f829aac4451d6e415c0c393551e723b9c6f38c99127644ca96cd2d921ae111296cd08d1fa23adc8bb9057030e4b62846caed1a6a449c7068e51211a471c9828b6916964b748938e5124d23f44576922f173e379c60b8da71eca00247ba8c3b1a523f4484692691bce48bc5cf8c171b4e3d940048f7518764c148938e51234a498488d8eb723921112694cd290d02490c75b92ad08894b7697b92dd25723f4a917d08d238e449c728926915da379c91791271ca2359c04b91f4a45f34a4340922f1876490c75b93b3088930ee6028755187548be7e881f5221e389c0d08d0a9a5342348e38fd1224e394469481f51c4e443c0d08d0a9a531494576922d1cb634a42708ec11d72490a887cb2d1fa22b5c74f8d9198de46ba7f4d26924f63f42846d1271ca2383484691271ca22bb45b38ecd1fd2364484c8aed1c3a443c1ef8b67245e2f84222508da5ee423491192691fa2379c04c8195207d488e5768b671d9a488c75a8d8f1b1a138482b8eb721ae11126c6cc031fa2314c61d8b2d03ea389c7588f65228636349958ced11523bcc9094d8fa4d2379a846d08d21ae1112846caed1c3a497c5a68e55224e383497b8eb720ae4d6c596909522ee002c846527b95ae49ec768522398063f449348b9f244649a47e88b9f18062bb46c68d8f1b4e486467484451da23adc5f38c031fa2314c596932b189245ea5f3cc3b09c21d5492152239eca00247ba8de718762bb4270875524863adc86b8444a4d3449c7068aed24d24bdc9118b6718223b345f38c7f1a02111475b8aed224e383493492f724462d9c7668e7b20ae061c7e88da526e231fc68084451d6e2bb48938e0d24d24bdc9118b671d9a39ec82b81871fa237f468c8b271a3a49944748b9b25e94dc65d78b9b17624bd47d993a3034a446a5f3ce5117ce49b470e92091ca931fe9118b671d9a449c706926925ee2bb45a287991a29488e9828b91224e383493492f71a02111475b8aed24464c148938e0d24d24bdc68084451d6e2bb463f9371230e415c6258e5098ff4c148e38aed224e383493492f7168a34042228eb71fa2387463f8e1d15da4c148938e0d24d24bdc95c8b7298ff39447a38c0b1cce312c82b92ef0f9a3c340a792f4a4473954911911a9897471c7e88cfd164e34741e391271c1a49a497b8aed260a302c2be8493030e4d549858ceb222d382677391b7182d49a65769269209a4c128d8ceb7223645dc8e791b09b2b163c2409212a4d32bb489392691ca234ac4608fd11b922d7c68084451d6e3aec33c8b671d9a36543408bef17da415c92192cf1c12312c63f8d591c9238fc7d092a11d323c627d0cfd1088a3adc75d86791ab239247d08d51180645747e88d511ab2392471f92a11f421f245938cd11f06484c9898ccd1b0e45ea8aecf6522ba1f249098133182d31fe576925f1c3a2d9c7668c031a5631fc7b4917714c63bbc7ba925d24fa407a6cacb671d9a300c89392691ca23f44680844518a62bb46a987d1165a07d47ba8e271b2a300c6a981f51c4e1f447188b2d16ce3b3489392691ca223047e88d01088a3adc6298ded1c42300c6a981f51c4e3dd459688c11fa2314c9698de31806354c0fa8e27001e437c76b8b2d20e21f44718912724d239444608fd11b922d7c68084451d6e37dc6298aed18ce31bc9958d8d1eca479464a8c931bc63adc2d2871f20ae3c340a08de0a3cb46bc3bb889923ca29dc80b92431b663802969d2d320be378c3e88e3103ea34042228eb7199a331c66a8cd319ae1c7c78690290b4a050482b4e219c42324c64a8cb119724cac6c68f651bfa3e2c75b810f16f23e9c5318def05ee415c5a38f0c9f174a44248889904323e2c72a9251223538866f68e211eea07d45b38ecd224e49a472888c11a02111475b8fd125a631246fe8ccd198e334c66b810f16f23e9c531811d05ee415c8bb8f0d02823bbc2288f069b2b)) (q (ReplayFast.packedGroup 6 0x2bb45a68d0b00123dd43e488c11d7619e49788ea71f06442c5d48bbb0a7e415c981917f2036378c07784e12722311c61993311da24a5c39f8e049f073adc7e88d0b1b4e3b645938f4b1f0600247ba87c9034237446f992371f9a49347e78aed169a19348bf91cf17654d7672a935d1d4e4f2465a50479d9a411c7138da71ec94d6e75b8e67164e3e0c0048f7503423aec33c8e1d22364d6c910905717da2fbc254872d1c9e3b347248da719353e3e75b8ebb0cf23e3c7d98ebd1ed63e3c9e48ecc9f67411c7548e2725ee3ecc6fe8b9f177206945d84fb39d9a369c7b24bb197623eca9e4ceb71f9e06846f98aed1b4e4f248a29057164e497c7a591b3169e449c8bb8d0d1ccb36fc7324f6b9f1e3af47668eb71d7619e45768b4d25e23a9c76c81a11ba2369c8a28009078e3dac5d0910b17522eec82b93031aa24c2c79b8b949ed73adc7e881a11b4e45145938f4b1f061f240048aed1db237446f992371f9a3544926d057167612a49264fcd9f9a3dac6dd8dbd242618bc87e4d519f9e19348e94f8f9d6e399c75d86791c3a3af47c78d511b4e3b326a8ceb71fa2068470e8dd11d7619e48a280090f922c9c7c18d511d6e3b2c8768e37223637cc5768e0d17422edc5d292811d6e124c88d8e1d1ba22bb45fd8fd11c3a374457b8e5297f741fc78c8bfb072a2fbc5ca874517114a0667492811da1383675b8fd1223638746e892371d9a3bdc87e8af71ca5354682b84a90e5a3b34926928a9f1f411c71391071f1d3af676687070d2240fa926c3950842326e64d900a9ca74a2c21088c720152f7e8468df317be3f4475b908d1be63aec33c849303424bc47618da30d56394c1e88eed1d4a3c649268ecc97bf3adc75d8679269a2f7c7768ebca253231c036900aa11b423489492ff1bfa2e7c5dc8bb11f254d7675b8c0511822bb45b481a11a164d740048f751a22415c92f8b4f260d4bfe75b8ebb0cf24bfc9788ea6a5ff3adc733912915da3aec33c92ff1fa23adc5769129169a37445f28be31d7619e46a892e316d63b3488380090f922c9c1e390ab1f0638348999282a5ff453c82b92ff1d9a369c9e452ffa08e389c88392ff1aae39228a7d2311a8a453a9e4c4930342451400490ed27922c9c7a583c70f92395477b90fd15ee1ae46099345242e32247f35283a0ae2ee441a9282a5c72d3469a8bab25c544ce75b8fd103423aec33c923716d60e54210900b118e04cc70592170f4e32bc8995129a2524c4c76651299d6e3aec33c912925e23a9a894cd512252411c7138f64a6271c1c348903ea25338746e88aed034244a475b8fd10342446c70e8dd115da3aec33c8bb716d60e548838d9b08421f245938f111f064c4c8058d891d9a435c75b8fcf246e231c099831d1c16415467d8ca11dee45d46e090570df64bd41cd91770b4a0f2c7dd5129a28a38348948b8b168242626a8cd5116a1383675b8fd1034237445768ebb0cf2451400483c722522e848858ba920ae4c0c5b5930ba1da124c1ca84211e324c2c87e51299d6e3f445938f8303423aec33c8b6b072a10848058ecd193748dc78883c70012231c0998e0b2342415464d85b9226542368468fd11d6e3aec33c9129231e4bc476151299fa23adc5768ebb0cf244a480c8e0ca25344a491f8ecca2533adc6eb8ebb0cf244a48dc8da3034245146208ecca3734d34776931d23724bc4753508d9d6e446c8468c0b247e3b328e3c00924e9423675b8fd11d7619e49788ec29817302c8238e2724e9383675b8aed1d7619e47068eb71fa23aec33c92f11d8548fe3838691207d3b365e58bd1233944a675b8fd11d7619e49788ec2a03337f45cf901925ee3aa40d092f11d4e3b0c8948da30d563ccc841925f20ae4df477680091a2d38366d186ab18164d3491c8eed263a4df4706905698173adc3558da315da3aec33c81a11e6645140048c411dda32d49be8ea720ae44a4706d25f169e3432817cda3205d3ef69a68bdf1dda4c728dcceb71f9e3aec33c8ea9222246e2620c6ab17ca2f8c00487c91dda43b48558e5d0926068478c4eb79d6e3f3e86b84449a1706846854bc19b862f02741c7c91b4e441c7418fcea577327447f92ba987f02e470e4edda3ee3b748234cf793ba10ec30090da98b333cc5764e2d8ba626ec85d4b3d967a2bb266fcf75269944ce3488da7034245145938f4b0f924a5c83b8c111b763f34899807919be156c76a8e2c99bf1a4463e50f3888a3bb46d18e531be61aac24990f321d2166c39b8a9319be33ec62c8f0d19ee00841348c3f18823ef46f189c8a08f2f8c5f29046a787156c9e15127a2522f1e5e38ea698f300243e4932b264231e487e4e679d3a3f465768fd11cce449c70692f7181648fc7664bc7978e4bc27e8cfd1211a2bb440891c71b924dbc84651c7a38e4c1492c8ff51e6e35ec6f58d2f1dd611148e94dc9a11a20447e88dc91cce37c46d2926915da46943e88b2d001e07d47218d1d21be389c758910324ca2d749c28d171bd637f45cf8dfb221e3cec8e38d791806401479a8c0d16be36c49348fd11bce3a7c6378cea9b6345ec4548db11e423a6c6f68ccd088a2de485e8fab1d6e378c64a8c6f19223b1c6f98fa31ade28144e4911aa21f06847e84e67a11a49a47e88de71cce07d48878e2716b9399e7338fe91d8211149348de7211a20447e88da515da) (q (ReplayFast.packedGroup 6 0x2f945f1937d0fb23bb485580090342345a9b9c83515164dca89bd07f1659309661290ee9c23368c1588e11226e31c460c5137942244da7e3cd2b1f8d30666d187d90f9230629b3d107054a4d9c0045275a4ce45da9becda326f94236842908d1bfa2d9433c92f11d6e49d47538ec3238e463c776926f20ae34b473b92f715da343c8c790ef250a3b3c79993071ace438a846d08d16ca19e497890851d6e3c6476150918b1e12048484f199e32415c8c790ef172241345764b919cee4bdc6128de7032a026481f4c2595163092696caed169634b45c88d3521de3f1c836918f25ee492c79990829f8f359c7e34f198d562f945f1926f0fb20f448558ea50342124c78c9014a11b423493acaed17ca2f8c8778b650cf24bc48428eb71d4e3b0c93a91c7231e1aac3e483c71c4e3bb487690ab24de4c748ca8b690342124c82b8bed1e32412c5b7911b1bb20f2c90b90d721e5485e8bb8bc1242d2dbe5b78e7721e24c1a5b7cb6f16da416a871cba721c64c1a846cb650cf24bc48428eb71d4e3b0c8e3918f0d563bb48ca926f263a415c57690ef211a359c59e8b4520222ebc4678d42a11b2bb4877908d15da34d45c88d2d16963f1c8368b3ca11b2e9c68690e3a5ee34ac871506da0222ebc467906c9f8f11fc7e350efa1de2e0c5b2908d1e824bec5768b4d1eb94bee97d91cd1bfa43bc6ae914b187e476a97dd08d210947565c18f5ca39b2d948778b83211a3d0457691cd169a3d728e6cecd239a230488d8e1d21de47545768dd125f620446a990b920ae3f448858f01232e37cc9a68e911eea466c7f292f4a5f72bb475b92fb239a2d9433c92f11d4e2bb470e90ef23aa357481e8b3922923c948538f9b26c9452661f914b2292297c6878ecf1a0e357481e8c3f2296446c9678bb71ff24bd494790569a0f2f54683828917962f446ff52fba09a343285cd11b17ca2f8c68887450fa24bec85c4d539022446c6028e1d16ca19e490d8e491aa6465c66f528f8ab64a3a8e6d0ef15da2d9433c92f11d4e42347a08dab174e41345764dab97064bdc5a28f5ca3ab423484250efa1de47546fe908d16ca19e470e911b1b5647346029085243639246ce8e60a39b47347664dab96ca19e49788ec2a1df42345b28f4115da34d45a68f5ca6fb1aac576931d26fa43bc82b51cda39a28745818e0aa39b37f470e908d16ca421490d911b17ca2f8c33c91cd0fb242ac24991cd07a23a947968e810fb236ac3558aed1c920e2c2108f19225241fc77b912e9dbb49ac76e931ca4d738748be926b25ed2e6e5cd92f4a54f2d345764ff9926a3fe28eacb9b1d9a475484692a715da470488d8b4d1a6a2d947a08f5ca3834704722800f17c62f943ec90ab04ea48828eacecd23aa37cc5768be517c6423478a91cd0fb23bb4855891f0fae4af484691d51e2a4e3c88d8bd315d94af670e92bd13ea15f4732925522ee42149238c74a71f2f8c5f28df3239a1f648558eed0fae2bb45b286791db24e3c77b90851dce382a9c7d057271e39948bb8d31079631d45a5905aa71f42145b2867925e23adc753917d25ee41345d351d5a3aa3b345768be517c642349c78b9b16ca19e49998fbd16ca423433c8dad211a3b642be8aed16ca19e497890851d6e3b0c4fa931d16a63bb448f8dcd25ee41345e34dad9b5a446a999caed211a2d9433c933315da42345da8ed915da2d9433c92f1210a3adc7618b5320ae467c97b9083178e2d6452f9314976b2f4c88d538f9c3a4e3c5da86ab13ea4c743ec83d11dda42ac752891f0fae124c2be93c524aa4e4c82b8e6522ee46d484792f71e36491c5e351d59d9a423495391c11c8a003c5f18be50fb242ac13a8aed1a6a2d947a0922122362d347ae52a796ca19e49788ec2a5df2d1497750efa4be43bc686524795da491c953834125e92ed65b2867925e23b0a9c7cf15257b1aac5768e1d169a34d48428eb7257a415c92f8d0d21064e3c97b52bd9b56395470e937d1d020cdc95e8de7176a475278acb650cf24bc47614ff9841a3e526d6c57d1b5a4bc48428ec313ea4c74776891f0fae49547fc8aed20ae177463a8d3110c2491c9538deb06823c527fcd17702b63fe292acdad0e8a268c92a4dcda0ae36b46e68b45211e399c8bb918102b63fc2999cea924724ccc97b8bcd22fb467c88d4bd3969a34d45b2908d1e823d725e6cb4d271e34346af868524f1467e9b48b451cce3432897cdbd19424a2489791771bb231d46988b4b20b52d4e3558dab13464df43ec8b531c163b9e3558dab26fa3a0426989a30fb22d4c1e8858309260ca45ff8b890842156c72493011dcd42365b28679211a4bc48cf8bcd17a63e548be8e5d1d86411c97f4e5da38e49d47768e5d0f91358e6b18b509d6f3adc8934bc79d6e2f1c5d34e679d6e4f2c7334fd19fa23adc59d4c759d6e31d484c8ebb0cf2307c7858ea718224c148eb8e9d25ee4bcc9868eb2a4873adc9214b6b96d63f42945d28b1fa14cce7338eb72665434e75b90d29f9f3f3c8884f1b9d6e31d478d8dd2a10b3adc8428e669fab3f3c63a8f1b1fa92cf659e920ca2ef3f3c8bb511b9d6e446a5b2ceb71d75341e6838b3d16c93b0e7618fd09e1b3f3c78650579d6e415a724ce491ccd474e7e791d29c7f38fc733508da11a2f7c823cebd208e3adc7c78ebb0cf2342c9ad935d1a164d6c7668eb71db2) (ReplayFast.packedGroup 6 0x36529d7c3df24f648dc9d75243a0ae490c9728c6f167a4e2c8d389f51de24c7259ed08d26ee3d446d18b650cf248e497b8b3d21063bc49c05337a11a31a49bb8f511b462bb45b2867922364cdc83d90571ca23f3c8468c691ea23d347664fcf973e3f3c8468b650cf248e475a908325ee2d148478e0f22ee49ec84a87c91ec93f3e7e792f11d4d39468468c6920f6415c88d933726ee3d445768b650cf23b347a691a11ca242346d78c9d180e368c6c08b650cf248e475a908325ee2d1484792ef1a2a383c8bb8f0d1bc649ec6be9383212a306463c8f649ca33f3c9788ea6a0ff387472a933720fe415c92f8e511d9e4234576907f20ae4ddc5b2867924724cdc92f908327164bda767cecf25e23a9a83fd08d1b5e4cdc60393771ea236045768b650cf2160c93787d91d024cac26983371b2a41fc63281b90652395c5c48deb1bce31649788ea698b32d9433c923918b248246958ecd1ace3da2904d08325ee06949048e0924a62d2444e8b811f9131665b3918d234e4bdc9368c5907be4bd283fcceb1d9a41fc88b802d251249d2778d08d1de236a477683bf0012247c3ec8be517c636046298f33208a35e48d191f323862a347e593852642370c90952e599d63b3497292371d3640bc9b991a0a63f30448588e31053e174c98f8e2d168e1e849ac4fc596ca19e46958097021e3f149b3929d21314d9e2ec93671c91495e8468d7924ae4ca493a9116973f33a45cf8e109f9f2d9c608911b231a469c5ea8fce9e9b4234634907b20ae446c99b937715da2d9433c923925e23a9c7a68b671822446c73d918d234e2f547e74f4da5ee3d3475a9082a0f7446c83d908d18de36540dc8583065249bc74084d317123bb41df83d10fb24cdc3558f51202a4254454850f206641442518bfe9b2b49bc3ec8d95275d31a65b2867925e23b0a633cc670fb23bb46ca8c689e9b2d9c8468ea71d8646349bb92f6a0f736bc846926f0fb2360488d8c07265641fc650907b0b5a4052608cc1121192d9e5b3908c9b5f36bc846d08d1e9a43bc7808f4d211a2bb48758d6917062d347ae50eba11a43bc875911b2422475468881f51d62395c6759237180a3a6a908d08d1e9a48445eb51d595da42347a68d6923aa3adc5a58e771b553c0682b88431e013d368428f4d269a2bb47a68c2d1bfa42348778dfb1c4e45e475b92c92422468482b8d631e864bd4726904d1a193d368428aed21de42347a6914f185a373c7a68ba71caa32745f28be31bfa366c0b78e29066e3c4461581a12285453e82b8843229d3d367a68dcfa11a43bc9cc91a0985b30b49a68dcea423423487780bd234130163aa8c9d180a1a04688893b0de248429a6d08d21de4b2482b90851b36471c46084e10d024d3480e8d0aa69b4d347ba8e371792311c7144dcf985a389c6e7908d21de30b47139085234202f45b28679211a37445b592a1211a43bc6b28ba3055a2bb446092c920ae1a048bc80091eea2e3497a93bd2341373e8428e55211a43bc5f28be31aca468405e91c517722e8c82b8f931b9e34446fa87d11eea3a948b94e27a11a43bc88d92c920ae34440fa8e272342423470e90ef1ba22d9433c80bd16d64a848424c2d985a42345768b51174e395464e90ef17ca2f8c8428bcb17a249148b28df31086415c0b78e29066e19248d990bf185645dc0d0849322de365c81f8c131c1545969228aed211a43bc72a8c9d17ca2f8c6b2914f20ae366c0b78e29066e42fc6159165236606842498dcf22ee29848b782cf207d2e9e8428ed916ca19e484690ef25e23a9c57692c920ae37445e58bd1209a49145d392f725164ba48838f0d1e220a7c0a080691e2d366e423893b1c152d466168f4d95da42145b28679211a43bc70e92f11d4e446c6b28dd117962f448269245174e4bdc7a68e4f25162d445a2883f1c7e366c6f990111cfa4aec1c48b9a985b43bc8468c2d2341325e6c08c9719263b1c19b8e8122724312737c61d142239bc72b508da11a4c945b2867925e23b0a73ac02703623ca270ac2751c2a39d489b8e5aa64b2bb469a93251c3a4a9c6b48f5ca64b2bb469a8d69264a30745a68f5c983b09d48778c1d22361aac4608c05243604840138f291da2385473a8e0aa4372d9433c921b1c9236747b753259ad22bb469a9325254e3d72992caed264a43bc60e911b1dba2bb482b90ef1bae2d9433c8121184a486c97b8ea925e2392475b91f71d4e49aa76ecedd1bfa14540138f291f2a3b445cd8efd263a3adc82b8dd721de45f497b8e772106297c7e34efd91fe32743ec8e81066e3bf49879031190241fa76ecaed1bae2d9433c921b25e2392475b8ea71db94c966b48aed1a6a4c945a68f5ca64b43bc60e911b0d564c940908515004e3ca47688b9b193a18746fe915ea64b1aac2c18be517c643bc6fd8b650cf24c9490d8dd51c92367499d87d907a239148558f2d216a124c210900b17fe42dc8248cdb11a6459a908d211165a3d8c5c990771daa365c8aa4bbb9bfa2eec4de91b71b3232dc7d88b9b12b235b48484cb79bf626f47a14e119c223b4280ec0091eea407293dd27b17353ca665b8f28a35f46bc7088de6a11b4234696908518e23bb49be4d2d96ca19e49788ec2a31f46848e3c195013240fa638d34d0012368c0d08d16a6fb387475b937ca11b42148468b650cf24bc475b8ec31b46)))) (q (q (ReplayFast.packedGroup 5 0x357c34292789823446c5768b650cf231a49788ea698d32d9c8428b650cf248e47369083234e4e8497b4e6da10a2d9c9b48e6c9ad335a4842d08515da31a4608939920ae48c46a48b4d17063d72608d08d1822442c634931320ae38749648ecd1ba23f444638bd52236301c8678bed0ece4a6c7ea5399a732471c5768bb91caa4e645b286791ba2474c945910700121f245938e372342366c705832925be3792705cd9b1c1648ac6e2906ea38f471c8d05399a7323af45dc8e5515da369c35c8ceb1be61e9c9718e9a9b4f369c72a8b650cf237446a891d3251636fc834910697732ee46be908d18220ca457b8c0715da46cc8bb8a5b05de46846cd8c9d02de395c26a8649139608e485d8b9321b633dc71890b1053e40a419293589afb35f49ccd3991d9935f675e908d17721ae46d38aed236635f48bb4ebd9bf63af26beca5b1afa0bbc3268dbf1ff52ee65768bb92342489c846816f193a33ac52d8d7d22f2369c1bd840b0c9a39628bccecd22f23a6c6cd8cf4a44f46cc8bb4cf5a44e33d25dccaed169a2ee46ee8ef7175214fc74b4ef799d648dc77b4ddda7323b3277bcef71d354c4e88593131822377488d8c6917aa46840b78847238e434a989cc6926264e64766531397aa4c4c88586b91b4e31bc7b28c11223631a400487c9164e3dd47a58d111f9a1d147ea510ba11a446c70e8aed16ca19e46348ceb22162edc8d08c11223605bc6ee8c6917aa463c6cd90d2a217415c88592c91c9e48dc74d8ecd1c7e32846de8da71d0642346d3911b20ae442c74d8ca1180e38748e284a91a8a458c68b82ad00121f24874909522ee0f2c82d8b8b1f263a346fe8de313be31f43ef8899222d3a0e8d0918f0b723a0c70c8f3d2425434e86993be976f33ac88d8aed18d22edc91b8e9b1dee4e647664ef78de232846d38ef71b7a1e9c3e48e83225a487c34890bca77f4efc7ea4c69a10a42346088aed16ca19e4634907f211a2d9c6348f5115da4cdc76c924316ca19e497852439d4e490c8468ed924de1f648398c0107a2160c5768b4d0d564ddc7a88b650cf248e46d18c6f0372365498f8f0d24822e7c974927b24ce18b48bb923325ee4ca431682f7177a025c0878fc51f923b4450c8f28a6534ca4841527ba4f646ba974cb67231a4ba497b4da3a11a49bc77687d90b062bb45a686ab26ee3d446d18b650cf248e46758ecd24ae49b477d908d1ea22ee49298eed1b46319c7508bbb1d35494e88b86a724a62ec277dd1a124563bec78692c70c5a3f149198fd8a58f49ec750526da11a2d9c57686ab19d63d44766925726ee463497b91a724da4b1c9d78aed19e649b488b83df246e) (ReplayFast.packedGroup 4 0x2e0c6b48f5c9abb4e846ae908497072e0c9d0d3a116ca19e498e908d16ca19e49d08d2525e23b0a98ed31d1a4242346d7908516ce1aac13a8d352236477470e8b650cf24bc47538d811182300c5cd93011c924cb43ec932b1c2a38cc88c91a6a63b4bc47614d359ad22bb45a68d351eb945ae8468d7922d54bde71a8b9aa7434e845768d691c3a2d3469a8f5ca74335a49d08aed1a6a2d347ae53a196ce446c9d08b650cf24bc47538ec325ee423498e8e81066e36043ec83d10d564afc4fa8c39211a421498e8eed123e1aac95f89f51b5235e45b286791cde454c7194c399a4236bc846908513522d9433c8b9b1c664c0461c82fd1d9239246fe8c9f0b5a0e643b3920f22454bde8c692f71ad22bb469a8b451eb9454e8a98d611aaa33a486e8e48a2a7421484691531cea3f6c6744e33a10a2e6c76888b1187139be8468c07193a39bc30e816f1c66325c3ec83d11d02413c19b8ed519de42f29d0cb67210a4e8472a8e1d15da2d9433c923925e23a9c761939d16ce42148468aed16ca19e49788ea7236645dc9b4925f1a564bdc82b918d131e4dac724933b212a1f629ced083234e4e7497b53a1a10a2d9c5768b650cf248e49d08b67210a2bb46088b4d16ca19e48988d5f25ee46349788ea6a743420c97b93a1234e4bc47534d5fa10a)) (q (ReplayFast.packedGroup 3 0x9444ec8d0921fa3d2c86893c296cb357484693a115da36bc76891c520ae446c5b2867925e23a9c6349177210a42346fe919b25ed45de8bb8e1d1c3e46ca634cc69193a38726d7cb831ad22bb46d78e1d169a3d7264ecd6917062d347ae4daf9b5e357484291db229545de6ae90852296476e84293a10172476a8d9d1b322ed36be8468daf1bfa446c64e8c0715da2d9433c92f11d4e2d9c3aa8c3b03ea3ac48188c930f3a13546818c7696cf35a45b393a1210a423476c8dfd193a301c5b28679247239b46d5918d21064b9c17e8d79173622648b592a51c6a45ec8b490d9047e19247da8c55261d446e576911b169a) (q (ReplayFast.packedGroup 1 0x387670e8b4d1eb94e869d08d5d210a42346d78ed1238a415c5b28681223615bc6fe8ff9233624d4090820d1736467444c855b1cfe2d847f78e030cc2) (ReplayFast.packedGroup 0 0xd21170635a45768e1d210a35749d091db2295)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x180010000008000000840000000040401000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x180010000008000000840000000040401000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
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
  exact peel_all [8,34,48,58,66,102,107,135,160,175,176] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b24,b29,b33,b51,b53,b67,b80,b87,b88]) rfl
