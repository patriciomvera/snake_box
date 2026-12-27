import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 140203907735759)) (leaf 123709622493385)) (.fork (.fork (leaf 44964896879) (leaf 812149115899509319876720754696)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 688339999733990172990103502854)) (leaf 4456961)) (.fork (leaf 4489725) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 88520417992841)) (leaf 4407731)) (.fork (.fork (leaf 100617059377319) (leaf 732911281978543932467369508872)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 53221707)) (leaf 64328209031237)) (.fork (leaf 70926621089897) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 70926084087873)) (leaf 66526426767385)) (.fork (.fork (leaf 58384665) (leaf 4374849)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 4325665) (leaf 55630449)) (leaf 4473241)) (.fork (leaf 1158785629363652716749034520660) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 85214097530899)) (leaf 66526426865737)) (.fork (.fork (leaf 44) (leaf 4555257)) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 4563499)) (leaf 671)) (.fork (leaf 4506001) (leaf 56335047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 48933972287557)) (leaf 4227373)) (.fork (.fork (leaf 88521357598865) (leaf 66524279119897)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 66526963769429)) (leaf 1158785629363639204299945443412)) (.fork (leaf 132503030833297) (leaf 131405532487823)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 136904298930391)) (leaf 4440531)) (.fork (.fork (leaf 57662313) (leaf 1030033818471898054197563752480)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 1242968575382764907675556167798)) (leaf 599)) (.fork (leaf 88521223397517) (leaf 41743278143))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 53689057392)) (leaf 105015105904807)) (.fork (.fork (leaf 105014032031895) (leaf 1228113899115955198962762645616)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 51809779796) (leaf 127008827564131)) (leaf 136905372803301)) (.fork (leaf 18143888236565) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 78624276406403)) (leaf 693292364427837485998026178568)) (.fork (leaf 4571549) (leaf 4440451))) (.fork (.fork (.fork (leaf 4506083) (leaf 97318390292525)) (leaf 4260129)) (.fork (leaf 4424149) (leaf 4473271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 226)) (leaf 80814775779332)) (.fork (.fork (leaf 135805190037703) (leaf 124806046703747)) (leaf 4325655))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 40266702889)) (leaf 46843117578)) (.fork (leaf 31339638497305) (leaf 62129856897103)))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 56629748359175)) (leaf 464718308107)) (.fork (.fork (leaf 457201197817) (leaf 16079760531812474907)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 4587983) (leaf 16084304263614980227)) (leaf 841863303177095435342177665044)) (.fork (leaf 4211023) (leaf 4260217))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1143923699357457876775989264462)) (leaf 124801482793059)) (.fork (.fork (leaf 4473237) (leaf 62129454243913)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 97318390276241)) (leaf 931005867666333555936184696888)) (.fork (leaf 68727597867061) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 67623924949019)) (leaf 1143928535060736335292688089166)) (.fork (leaf 55269957) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 58384741) (leaf 990414902064898750246649167888)) (leaf 48932092911641)) (.fork (leaf 70926889525345) (leaf 96218744414351))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 911196409186092210184164016176)) (leaf 615)) (.fork (.fork (leaf 130307497500845) (leaf 99509896421429)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 140204444672215)) (leaf 436126442177)) (.fork (leaf 4325697) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 931005867666333557035696324664)) (leaf 139103322218701)) (.fork (.fork (leaf 48051224604) (leaf 47832447000599)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 649)) (leaf 4227333)) (.fork (leaf 4424105) (leaf 1064700371882249584611865968686))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 123708011454623)) (leaf 4505993)) (.fork (.fork (leaf 4473321) (leaf 132507057823917)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 114912724066501)) (leaf 134705544077493)) (.fork (leaf 931005867408065628105368862776) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 451026428647)) (leaf 439079592649)) (.fork (leaf 45636067449) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 53025075)) (leaf 1129071441495734758279361364040)) (.fork (leaf 437603017411) (leaf 4440499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 114909770817673)) (leaf 4391241)) (.fork (.fork (leaf 4424097) (leaf 4366867)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 4489629) (leaf 85222151577731)) (leaf 136904835801289)) (.fork (leaf 53823291506) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 137997233135739)) (leaf 4497955)) (.fork (.fork (leaf 141304358985951) (leaf 105015105872015)) (leaf 172))) (.fork (.fork (.fork (leaf 56367819) (leaf 105014032031887)) (leaf 55056939)) (.fork (leaf 67623924883483) (leaf 4456929))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 460154348287)) (leaf 68726792233005)) (.fork (.fork (leaf 4292909) (leaf 836910939368709853920291733522)) (leaf 4506063))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 970595771292620742025836265480)) (leaf 1188499817268446144018875940960)) (.fork (leaf 631) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 55974555)) (leaf 56171187)) (.fork (leaf 117111747322053) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 4522395)) (leaf 473980461859)) (.fork (leaf 138003407855771) (leaf 62127843418185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 123709890863261)) (leaf 56631493189671)) (.fork (.fork (leaf 123709622493337) (leaf 4440525)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4538837) (leaf 136904835670185)) (leaf 87421443301511)) (.fork (leaf 4456905) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 124801482776643)) (leaf 134705812644067)) (.fork (.fork (leaf 140203907735727) (leaf 138003542139035)) (leaf 1064700371882245078263190896686))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 105015105904783)) (leaf 18144022437905)) (.fork (leaf 48856629288) (leaf 4334095))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 66524816023605)) (leaf 4407703)) (.fork (.fork (leaf 141304224751841) (leaf 99517815234611)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 42145980485) (leaf 123709085556937)) (leaf 653)) (.fork (leaf 53331750035473) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 137997098901563) (leaf 1109252612881106658073752371264)) (leaf 639)) (.fork (leaf 141304358969569) (leaf 47245819920))) (.fork (.fork (.fork (leaf 40132468775) (leaf 117110136348821)) (leaf 106114751766697)) (.fork (leaf 455456154355) (leaf 4538829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 688339999733882083300511727622)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 31339772813353) (leaf 693292363247137775041065943048)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 26940249612303) (leaf 911196409186092210183895384112)) (leaf 114912724066449)) (.fork (leaf 69827109511271) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 92919001391241)) (leaf 48934106603603)) (.fork (.fork (leaf 55528894341157) (leaf 657)) (leaf 4424117))) (.fork (.fork (.fork (leaf 476933612333) (leaf 2163392811492445440261135065858036871672676356)) (leaf 61029942616163)) (.fork (leaf 583) (leaf 4440549))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4465183)) (leaf 53331750395977)) (.fork (.fork (leaf 623) (leaf 437468783299)) (leaf 4522391))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 4243741)) (leaf 4399639)) (.fork (leaf 4227417) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 57809787)) (leaf 107211175518211)) (.fork (leaf 53008689) (leaf 61028197523471))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1247920940039705221737177874552)) (leaf 31339772813337)) (.fork (leaf 665) (leaf 66527500509225))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4342021)) (leaf 114912724033613)) (.fork (.fork (leaf 7194383321030331514884) (leaf 120406926254107)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 1257824460501553204927940493436)) (leaf 39035280089091)) (.fork (leaf 137997098901619) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 478275953455)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 137997233119323) (leaf 4456849)) (leaf 681))) (.fork (.fork (.fork (leaf 4440523) (leaf 123708011454617)) (leaf 132506789159081)) (.fork (leaf 140204713140347) (leaf 950815326183454880137596502112))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 56695539)) (leaf 66528440279095)) (.fork (.fork (leaf 106115691372719) (leaf 1105924)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 42334217674757)) (leaf 4571547)) (.fork (leaf 58399683) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 26)) (leaf 4530727)) (.fork (leaf 136905775308983) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 85216110829595) (leaf 53332287234073)) (leaf 46440415236)) (.fork (leaf 1228113899115955198964373258352) (leaf 4505987))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 141300197744801)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 56628540137479) (leaf 1010224360840251973481320742936)) (leaf 58384669))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 65427989127267)) (leaf 955748349207967563039883952259)) (.fork (leaf 127007083520135) (leaf 713101823203226734181224775696)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4309289)) (leaf 99509627953173)) (.fork (.fork (leaf 4334095) (leaf 127005338427527)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 4588009) (leaf 130306155323469)) (leaf 129207851311203)) (.fork (leaf 132506789388457) (leaf 734096635537178628))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 62129722662957)) (leaf 35737416605737)) (.fork (.fork (leaf 130303739125805) (leaf 132506252353737)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 66524279136309)) (leaf 140200686117039)) (.fork (leaf 118208171548823) (leaf 56627600613383)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 16084238292916330507)) (leaf 70926620958785)) (.fork (leaf 95115071037453) (leaf 4522493))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4407755)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4325725) (leaf 54319569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [27, 3, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 116008879808643)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 132503030849709) (leaf 4456841)) (leaf 4391281))) (.fork (.fork (.fork (leaf 4506029) (leaf 70926621089889)) (leaf 51944013910)) (.fork (leaf 136904298930329) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4522393)) (leaf 57731273482279)) (.fork (.fork (leaf 575) (leaf 103916265447477)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 58219437)) (leaf 123709890928845)) (.fork (leaf 30238247673863) (leaf 53188935))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 1084492905179650891422031331382)) (leaf 62129453998121)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4571567)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 55450203) (leaf 4538849)) (leaf 4210959)) (.fork (leaf 138004481728715) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 88521223397525)) (leaf 43432789811215)) (.fork (leaf 4374789) (leaf 56711925))) (.fork (.fork (.fork (leaf 55220799) (leaf 125908377215173)) (leaf 106113677910169)) (.fork (leaf 52883652708) (leaf 440556167885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 4473299)) (leaf 4424161)) (.fork (.fork (leaf 55614063) (leaf 4268551)) (leaf 4506085))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 52642485)) (leaf 4588001)) (.fork (leaf 439213826761) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 42280214599)) (leaf 54876693)) (.fork (.fork (leaf 4571529) (leaf 106115288703129)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 461630923525)) (leaf 95115071070253)) (.fork (leaf 473577759523) (leaf 95119232573485))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 475188568873)) (leaf 96217938911367)) (.fork (.fork (leaf 42334217707533) (leaf 633)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 54696447) (leaf 119311307448473)) (leaf 4407799)) (.fork (leaf 4407711) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 441898509007)) (leaf 4538785)) (.fork (leaf 53332689936415) (leaf 53746059))) (.fork (.fork (.fork (leaf 4571561) (leaf 137996964618331)) (leaf 455590388467)) (.fork (leaf 136905372803273) (leaf 4260121))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4538781)) (leaf 434515632827)) (.fork (.fork (leaf 56548065) (leaf 18144022454287)) (leaf 4260225))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 76424849481731)) (leaf 822024830477183337389646970892)) (.fork (leaf 4358441) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4456951)) (leaf 52822711)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 55531042086981)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 827006209981051255601953849414)) (leaf 70926889394241)) (.fork (leaf 130) (leaf 26941055115281))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 123709622395033)) (leaf 29140078370853)) (.fork (.fork (leaf 461496689413) (leaf 56515293)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 4555237)) (leaf 99513654485013)) (.fork (leaf 4473335) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 1049828770395719859609753681960)) (leaf 4325749)) (.fork (leaf 443643552467) (leaf 72022508003331))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 88521357615247)) (leaf 87421577486363)) (.fork (leaf 68727329169461) (leaf 38521659407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4211027)) (leaf 86322065793051)) (.fork (.fork (leaf 4440533) (leaf 113810124972175)) (leaf 4309293))) (.fork (.fork (.fork (leaf 4276485) (leaf 134702859460661)) (leaf 45631544647683)) (.fork (leaf 53332690018337) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4555259)) (leaf 132507192058031)) (.fork (.fork (leaf 132506789404841) (leaf 70926889590881)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 141304224686305)) (leaf 1049843277800734667185996464168)) (.fork (leaf 53959077) (leaf 732911281978507899821858521096))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 96216999387271)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 47834058006599) (leaf 141304224768237)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4489713)) (leaf 445254361817)) (.fork (leaf 437334549187) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 101717107974297)) (leaf 87420906365063)) (.fork (leaf 50601672770) (leaf 55777923))) (.fork (.fork (.fork (leaf 137996964618299) (leaf 1109271653573455062323789299776)) (leaf 4440493)) (.fork (leaf 48934106505241) (leaf 125906229502117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 432904823479)) (leaf 24740152582149)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 57629541)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 45099130993)) (leaf 4210999)) (.fork (leaf 464449839883) (leaf 135804653068439)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 54368727)) (leaf 55253571)) (.fork (.fork (leaf 464852542219) (leaf 112705378295877)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 136904835915945)) (leaf 112707257376845)) (.fork (leaf 55073325) (leaf 57252663))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4391285)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 16516610251866202171) (leaf 89619258433539)) (leaf 4522419))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 4440571)) (leaf 111610833232003)) (.fork (leaf 1188499817268455153417153937504) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 55531042054213)) (leaf 140202833862815)) (.fork (leaf 85218258542619) (leaf 114909770817679))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 5021876)) (leaf 136903762026697)) (.fork (leaf 35737953558581) (leaf 123708011454621))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(monoC true 9 7 (by decide))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(monoC true 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 65428391780451)) (leaf 103915460059181)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 119311441272983)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 57072417)) (leaf 72022507970563)) (.fork (leaf 88521223381137) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 1025081454921766890906921844766)) (leaf 128104447402121)) (.fork (.fork (leaf 136905641205941) (leaf 4587999)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4538831)) (leaf 4571537)) (.fork (leaf 83022322917507) (leaf 24740957921293))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 118210990497927)) (leaf 58186665)) (.fork (.fork (leaf 53205321) (leaf 66528305913909)) (leaf 668530539777937239348428750854))) (.fork (.fork (.fork (leaf 4489723) (leaf 87421577420827)) (leaf 70927023743073)) (.fork (leaf 123709622509721) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 762606125262424593148619816980)) (leaf 4440573)) (.fork (leaf 911196409186092210184164016208) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4391269) (leaf 58384737)) (leaf 970605442699177659059233914888)) (.fork (leaf 473846227747) (leaf 132506789404873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 141304358969585)) (leaf 122606352326811)) (.fork (.fork (leaf 4489697) (leaf 29139004465157)) (leaf 56351433))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 53286355050)) (leaf 141304224555201)) (.fork (leaf 130303739076653) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 140204578824415)) (leaf 57088803)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 140204577906811)) (leaf 54172095))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 577)) (leaf 56138415)) (.fork (leaf 55530505150469) (leaf 4456937))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4292929)) (leaf 123705863938193)) (.fork (.fork (leaf 113811198697607) (leaf 4407695)) (leaf 54431396159491))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 767577834835439091427274276902)) (leaf 30238650343447)) (.fork (leaf 70927023611969) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 139105067032699)) (leaf 106114751766673)) (.fork (leaf 58022805) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 4473303)) (leaf 4522465)) (.fork (leaf 106114751783085) (leaf 1134023806189564056888371396682))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(monoC true 8 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4407707)) (leaf 80823433846787)) (.fork (.fork (leaf 442301211343) (leaf 1208304440598833875863278780520)) (leaf 4301323))) (.fork (.fork (.fork (leaf 52828443) (leaf 124807791796355)) (leaf 136904298930377)) (.fork (leaf 693292364427837485998026178580) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 54712833)) (leaf 68725718556749)) (.fork (.fork (leaf 58203051) (leaf 931005867666333557036501762104)) (leaf 137997233119291))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 53328528744465)) (leaf 42336097181701)) (.fork (leaf 16079734143533146123) (leaf 4342033))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 85218258280459)) (leaf 141304358772929)) (.fork (.fork (leaf 72022507954179) (leaf 125909316690019)) (leaf 124801348558915))) (.fork (.fork (.fork (leaf 4506097) (leaf 43431850270727)) (leaf 673482905652376172523805573128)) (.fork (leaf 52212482138) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 119311441666247)) (leaf 123710025179351)) (.fork (.fork (leaf 140204578660475) (leaf 4473257)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 34636696870927)) (leaf 69823350956087)) (.fork (leaf 101716973494325) (leaf 5014111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 7 14 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 128108474425541)) (leaf 134705007239381)) (.fork (.fork (leaf 57465681) (leaf 140202699514015)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 4522401) (leaf 1163730740281207899548793618518)) (leaf 121510330736837)) (.fork (leaf 4522497) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 138004750229731)) (leaf 124808194449539)) (.fork (.fork (leaf 4473267) (leaf 473711993635)) (leaf 121510062301381))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 127005338443943)) (leaf 4358453)) (.fork (leaf 56908557) (leaf 84122371432583))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 455858856691)) (leaf 141304358985975)) (.fork (.fork (leaf 21441483431939) (leaf 57432909)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 4588005) (leaf 46574649350)) (leaf 55958169)) (.fork (leaf 4260169) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 70926084202577)) (leaf 127008023060679)) (.fork (leaf 57105189) (leaf 4473289))) (.fork (.fork (.fork (leaf 4538769) (leaf 97318389293101)) (leaf 4456945)) (.fork (leaf 66527500755017) (leaf 43354087511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 140204578791547)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 118208171532423) (leaf 58039191)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 109411541508227)) (leaf 4260161)) (.fork (leaf 128106594902153) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 100615985504407)) (leaf 46732801122309)) (.fork (.fork (leaf 647) (leaf 136904835899561)) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 53332287299657)) (leaf 139105067163771)) (.fork (leaf 1030033819615609698666218127392) (leaf 58384657))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 62127843434569)) (leaf 5014110)) (.fork (.fork (leaf 453979579121) (leaf 135805726941411)) (leaf 4325657))) (.fork (.fork (.fork (leaf 4563499) (leaf 1267728283084220674327277469824)) (leaf 62128917192777)) (.fork (leaf 1228113899115946189564484649072) (leaf 121506840682651)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 95118293082253)) (leaf 53331750412361)) (.fork (leaf 1079557465668652625655670014100) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 122) (leaf 55040553)) (leaf 57731273269289)) (.fork (leaf 85214231748619) (leaf 141304358985967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 112706183602245)) (leaf 139103053652125)) (.fork (.fork (leaf 120407060602907) (leaf 4465183)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 455724622579) (leaf 57990033)) (leaf 53330676293649)) (.fork (leaf 129207986053219) (leaf 16084264681195659291)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 53331750363153)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 127008828317795) (leaf 4489665)) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 85221748859011)) (leaf 53332287332425)) (.fork (leaf 58384761) (leaf 141304224751857))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 132504104607917)) (leaf 53778831)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 87421711769627)) (leaf 4538755))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 43435608825863)) (leaf 861672762837928402911926845468)) (.fork (leaf 62127843385361) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4473337)) (leaf 4342049)) (.fork (leaf 113809185431687) (leaf 58384695))) (.fork (.fork (.fork (leaf 57056031) (leaf 35736342732825)) (leaf 139104127393965)) (.fork (leaf 121509793341517) (leaf 51132995575837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 54893079)) (leaf 132507057627309)) (.fork (.fork (leaf 4424109) (leaf 46173003905)) (leaf 4407803))) (.fork (.fork (.fork (leaf 467537224469) (leaf 55237185)) (leaf 120407194820635)) (.fork (leaf 1005271995260933923337441165334) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 72019286777859)) (leaf 4587977)) (.fork (.fork (leaf 4276505) (leaf 53332287348761)) (leaf 4325717))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 21442020302851)) (leaf 4456953)) (.fork (leaf 112711552868493) (leaf 54548973))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 679)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 51407077454) (leaf 58384705)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 438945358537)) (leaf 985462536780692576485103419406)) (.fork (leaf 110511187435657) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4260111)) (leaf 45501833335)) (.fork (leaf 61029808365639) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 56875785)) (leaf 74225826193411)) (.fork (leaf 1223161534459014884902752075886) (leaf 1242968575345848894931856703606))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4407687)) (leaf 55401045)) (.fork (.fork (leaf 107211712913411) (leaf 123705863938201)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 56154801)) (leaf 629)) (.fork (leaf 120406926319643) (leaf 140204578693311)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 1188499817268455151218130681952)) (leaf 98416693764227)) (.fork (.fork (leaf 4440475) (leaf 109410601984131)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 43756789853) (leaf 15971647750865510403)) (leaf 911196409186092209084383756336)) (.fork (leaf 46734143692805) (leaf 87421577519247))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1138976170883411369896697168012)) (leaf 457066963705)) (.fork (.fork (leaf 62125695672361) (leaf 119311441666201)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 72019286745091)) (leaf 67624193450011)) (.fork (leaf 105015642808479) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 881482221023039860632889884708)) (leaf 35737953542169)) (.fork (leaf 4407767) (leaf 4358465))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 4440501)) (leaf 67626341195803)) (.fork (leaf 635) (leaf 139104933028021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 124808731320451)) (leaf 72019286728707)) (.fork (.fork (leaf 53565813) (leaf 66528037642313)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 673) (leaf 4440477)) (leaf 58384685)) (.fork (leaf 4588017) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 53385567)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 4587981) (leaf 33538661785629)) (leaf 5021748))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 445120127705)) (leaf 4555235)) (.fork (leaf 101716972740661) (leaf 55417431))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 693292364427837482149534138376)) (leaf 99517413531813)) (.fork (.fork (leaf 92918464454791) (leaf 713101823203226734181224775704)) (leaf 55827081))) (.fork (.fork (.fork (leaf 58384681) (leaf 4211019)) (leaf 140204578889919)) (.fork (leaf 141303956250817) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 39058595863)) (leaf 4555181)) (.fork (leaf 53330676293663) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 4571585) (leaf 1049843277800703140339202981928)) (leaf 123710025162911)) (.fork (leaf 141302345244833) (leaf 54628696190))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 48933972287513)) (leaf 132507192074449)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 464584073995)) (leaf 4506089))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4522453)) (leaf 4456879)) (.fork (leaf 58384693) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 131403384971407)) (leaf 4522397)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 55089711)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 112707257344075) (leaf 4571571)) (leaf 119309428007063)) (.fork (leaf 4555201) (leaf 812149115899473287231209766920))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 29139004497941)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 70927023349823) (leaf 1188490447982663666200514658400)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 4407727) (leaf 625)) (leaf 56892171)) (.fork (leaf 140204578824383) (leaf 16512158879041937563)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 841863304062557166928214507588)) (leaf 123705863954577)) (.fork (leaf 124805644050563) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 141304358904033)) (leaf 792339655980340863884071403552)) (.fork (leaf 57449295) (leaf 17044242358287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 47782756376)) (leaf 16516663028425121947)) (.fork (.fork (leaf 44535523156041) (leaf 106115557138605)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4588003)) (leaf 4325661)) (.fork (leaf 66527500738601) (leaf 130305886822477)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 132506252353741)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 131403384971431) (leaf 7129)) (leaf 1049843277800734667185996234792))) (.fork (.fork (.fork (leaf 4456857) (leaf 67627817787491)) (leaf 990414901474535384244131266576)) (.fork (leaf 655) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 1208304440340565946931072008296)) (leaf 4538839)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 137997098901595)) (leaf 54335955))) (.fork (.fork (.fork (leaf 470893077275) (leaf 140202833862863)) (leaf 124802288115811)) (.fork (leaf 95117218521101) (leaf 1030033819615609698666218192928)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 132506789388489)) (leaf 85216110796811)) (.fork (leaf 4522451) (leaf 4235779))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 70926084202601)) (leaf 53331750412365)) (.fork (leaf 593) (leaf 4456911))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 134702322327605)) (leaf 4210967)) (.fork (.fork (leaf 67626206978075) (leaf 53762445)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 4424189) (leaf 85216110796819)) (leaf 131407277777123)) (.fork (leaf 4432411) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 673482904471784551806394269704)) (leaf 44535388905541)) (.fork (.fork (leaf 4530727) (leaf 585)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4366867)) (leaf 91819355463811)) (.fork (leaf 4424129) (leaf 53328528777233))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 42951385169)) (leaf 54494462076)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 141303419248833)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4227369)) (leaf 101717107974313)) (.fork (leaf 4538777) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 466060649233)) (leaf 1084509830362490931464203714614)) (.fork (leaf 66526426865689) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 65427854876743)) (leaf 470758843163)) (.fork (leaf 100615985488007) (leaf 29140078338053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 70926889607277)) (leaf 54532587)) (.fork (.fork (leaf 17043571204103) (leaf 4555261)) (leaf 55433817))) (.fork (.fork (.fork (leaf 460020114175) (leaf 35736342749209)) (leaf 4276521)) (.fork (leaf 123709890896077) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 4440541)) (leaf 137997233119347)) (.fork (.fork (leaf 53795217) (leaf 871577492225609516479219892256)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 673482905652448238364382052364)) (leaf 4596271)) (.fork (leaf 99517816021045) (leaf 4243757))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4571565)) (leaf 4407759)) (.fork (.fork (leaf 4571573) (leaf 110512261243017)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 4260137) (leaf 107212249784323)) (leaf 58383297)) (.fork (leaf 4506031) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 30239321546759)) (leaf 58006419)) (.fork (leaf 139103322218653) (leaf 4424141))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 4325715)) (leaf 1084509830362490931463398277174)) (.fork (leaf 101716973658265) (leaf 1124119076801887445271303995462))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 467671458581)) (leaf 35736342732817)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4506057)) (leaf 16512106102483017787))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4489645)) (leaf 122608365592731)) (.fork (leaf 123709085556881) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 127004935774343)) (leaf 35736342749201)) (.fork (.fork (leaf 54909465) (leaf 4407779)) (leaf 4342113))) (.fork (.fork (.fork (leaf 4571523) (leaf 139104664461493)) (leaf 85218258313243)) (.fork (leaf 4555177) (leaf 4587991))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4407683)) (leaf 4506061)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 4260113)) (leaf 4489627))) (.fork (.fork (.fork (leaf 57285435) (leaf 454113813233)) (leaf 4596271)) (.fork (leaf 100617059360903) (leaf 89619526868995)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 58384753)) (leaf 43435743043599)) (.fork (leaf 1143928535577249675705230868558) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 1064700371882249584611597336622)) (leaf 125909315919971)) (.fork (leaf 4342093) (leaf 99513654517813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 58384719)) (leaf 56531679)) (.fork (.fork (leaf 66527500754985) (leaf 443777786579)) (leaf 4268551))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 53332690001999)) (leaf 4407743)) (.fork (leaf 641) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 1158785629216065251710269030484)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 4473239) (leaf 85218258296859)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 54352341) (leaf 62126769446957)) (leaf 250)) (.fork (leaf 56628540153895) (leaf 132506252353743))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 54155709)) (leaf 139100905971885)) (.fork (.fork (leaf 4473317) (leaf 1158785629363652716749034913876)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 123705863954585)) (leaf 114912858317001)) (.fork (leaf 121509793800269) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 43891023967)) (leaf 443509318355)) (.fork (leaf 99516339658901) (leaf 43085619283))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 46734412161093)) (leaf 4473301)) (.fork (leaf 4432411) (leaf 476665144109))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 53328528793617)) (leaf 4522421)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 53332555702301)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62127843434573)) (leaf 110512261111943)) (.fork (leaf 29138736029701) (leaf 85216110813211)))) (.fork (.fork (.fork (.fork (leaf 443912020691) (leaf 123709085573325)) (leaf 134702322458677)) (.fork (.fork (leaf 99515801968661) (leaf 56924943)) (leaf 4456919))) (.fork (.fork (.fork (leaf 4407775) (leaf 4538775)) (leaf 4424093)) (.fork (leaf 4497955) (leaf 12645390409731))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4555249)) (leaf 645)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 1129071441495734758279226654792)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4358445)) (leaf 53942691)) (.fork (leaf 132505178595533) (leaf 4571551)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 990405230067978467210733617168)) (leaf 114912455172233)) (.fork (leaf 56187573) (leaf 54729219))) (.fork (.fork (.fork (leaf 4407791) (leaf 121510330736797)) (leaf 89620063739907)) (.fork (leaf 970605443289509498214958530568) (leaf 472235418401))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 8 16 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 11 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 50467438656)) (leaf 138004481663099)) (.fork (.fork (leaf 4424177) (leaf 643)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 54139323) (leaf 4243717)) (leaf 4522491)) (.fork (leaf 57613155) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 141303956250849)) (leaf 98)) (.fork (.fork (leaf 106113677861009) (leaf 53975463)) (leaf 53002939))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 53331750395921)) (leaf 103915996749877)) (.fork (leaf 59928820162629) (leaf 4555189))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 66527500738633)) (leaf 4301323)) (.fork (.fork (leaf 53330676293661) (leaf 4292941)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 14844950634499)) (leaf 85214231765019)) (.fork (leaf 76425118900227) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4473305)) (leaf 4587989)) (.fork (leaf 112707257344069) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 49796268086) (leaf 72018481422339)) (leaf 53582199)) (.fork (leaf 1059748007188411278803332268172) (leaf 55810695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 136905775325399)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 47380054034)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 53598585) (leaf 127008828350631)) (leaf 138004616012003)) (.fork (leaf 4588027) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 70927023743041)) (leaf 4309253)) (.fork (.fork (leaf 58384725) (leaf 841863304062557166928214392852)) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 4538779) (leaf 99509359386645)) (leaf 136901614280857)) (.fork (leaf 4473315) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 127008962797667)) (leaf 57645927)) (.fork (.fork (leaf 44535388905489) (leaf 54499815)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 92919001325703)) (leaf 1109271653573455062324326301760)) (.fork (leaf 85214097530891) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 119311441764563)) (leaf 53332555767885)) (.fork (leaf 4235779) (leaf 42414448713))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 86322064891931)) (leaf 54680061)) (.fork (leaf 1267728283084202655529647472768) (leaf 112705109844037))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23425a4cb5993e2454081882d011a258c566851099a3332c6628cd10ade289c2ef88d5019232bc52c825d011a32d42888afd17b20ac265ac6d50ade289c2ef80c911aa32d2668ccc5199623542b780c916022c24667c2b1199b2f5433d4ccb8daa331610d8cc9913609744f88cc719922b1c5668cc49993332416c87a511360d3412e8a3f011a2e8c2884cc9820612d448a8c9f158a258c5cd8b9d0a2228fc34f834d0f49331e5648acf198b29e464f8963198720b448a4cc185fa0f7423f4cbf8476207a65ecacb15a21e140e24cbb8cf62bf41584cb995962b4453c8c9f12c601a448a882d196f10d42884cb58cf632bc5ef8a590a2209740464cb193da32c2659c69b19631f0c2294caf995e2bf458382b117ae28fa657c67b17aa2f741588aff147d32b62338b830fb532ae5c28b8b1953119c63c87da994f0c245c2893d18f6119a652ca1319472694650ca8706f1327e38e85f8993b1cac2c74c9b86f6163a64cc8bd0b1d325e2ad858e992b06742c74c938ca2163a648c2890b1d323e3e9858e991b118c2c74c8b8076163a644ca4d0b1d321e37b858e990b091c2c74c838b1e107c0e94c818b1e0b0c0e94c7f8b1e204c0e94c7d8b1e23f40e94c7b8b1e164c0e94c798b1e0ee40e94c778be61a2263ac2310d1131ce3bf868898e3102c3444c6f80be1a22636ca710d1131ae40887130b1d31a640883650b1d319e40888a30b1d3196408853f0b1d318e49f881098c308444084c5f808a204262eca531021316e293881098b3208c4084c578952204262ac0f71021314e3ae881098a320442c2849e989f20440e4849e989b204433f849e98972044159849e98932044070849e988f2044521849e988b2044199849e9887204443f849e9883163c0f580ee987f163c1e480ee987b163c00d80ee9877163c55480ee9873204440d83b4986f204425183b4986b204407983b49867204448183b49863281c3444c2f86421a22616c8730d1130ae27e8688985305243444c2792a21a22612c5e90d11308e112868898431dcc3444c1f87fa1a2260ec0550d11306e1ef868898331a2401c82c0982f1a2419e82c0982b1a2430482c098271a2412282c098231a243ca82c0981f1a2420e82c0981b1a244f082c098170ed4059881098130ed45088810980f0ed43608810980b0ed417d8810980714dc0774c0182ea03ba5ffc98901dd2ff631380ee97f709840774bf98f5603ba5fbc43d01dd2fd604980ee97e727d40774bf18d4a03ba5f7c01f01dd2fb63a980ee97d70e840774be991ca03ba5f3c48f01dd2f960778a3911f12f8e077832b11f12f86077850b11f12f7e077895d11f12f7607785f511f12f6e077823311f12f66077840d11f12f5e077806111f12f560778a7311f12f4e077882507692f4607784ab07692f3e07780f907692f36077890907692f2e3a0868897930e2c3444bc791a61a225e2c3b50ada03ba5e1c3b5036203ba5e0c3b5136603ba5dfc3b50cc203ba5dec10107692eee48983b49773169c1da4bb7803a0ed25dacaab07692ece3a883b497630e741da4baf91c20ed25d6c3b5029e00025d5c3b512ae00025d4c3b50bde00025d3c3b5045600025d2c3b50eee00025d1c3b5080600025d0c3b500b200025cfc3b514da00025cec3b50e1a00025cdc3b506be00025ccc81703a52e5e0e98abd0b1d2e560e987630b1d2e4e0e981cd0b1d2e460e989d50b1d2e3e0e986830b1d2e360e982b90b1d2e2e0e984970b1d2e260e980e90b1d2e1e0e98a470b1d2e160e983390b1d2e0e0e988890b1d2e060e98987093d2dfe22482c096fb02841604b7b8d620b025bcc84505812dde214849e96eb01fc24f4b7393ce127a5b8c693093d2dbe165849e96db207424f4b6b894a127a5b4c0f5093d2d9e482849e96cb166424f4b638b02127a5b0c49f12c220425afc49f0bee20425aec49f115220425adc49f0a8e20425acc49f0c8620425abc49f08a220425aac1d3029623e25a9c1d30bd623e25a8c1d3044e23e25a7c49f0cfa00025a6ca9b05812d2e47c838903a52d2647c88d103a52d1e47c856b03a52d1647c81ad03a52d0e0bf82c09683263c1604b3f8c620b0259ec26b05812cee3da82c0967311141604b37858201e43444b358582278c3444b338d1a0b02598c2c1058a1a22597c2c10b2a1a22596c2c103ae1a22595c2c100121a22594c2c101ca1a22593c47505812c964e188f896471fec47c4b21946a23e258fc70f11f12c761b088f8963723e404f80ee963323e44ff80ee962f23e417680ee962b23e442180ee962723e426380ee962323e408a80ee961f23e449380ee961b23e42db80ee961723e40fc80ee961323e41e980ee960f23e401280ee960b23e454780ee960723e439780ee960323e41bf80ee95ff23e446080ee95fb23e42af80ee95f723e4286800095f323e44af800095ef0b041a3868895eb059c1604af392f20b02578c25505812bbe3ce82c095db10b41604aeb80021a5c47c4ae98a720002573c17900012b964c5800095c718ac0004ae184c6000256fc7af00012b7600084d907692b6e000893507692b6600085cb07692b5e000803707692b5600086f507692b4e000888b07692b46000851d07692b3e000896b07692b36000860707692b2e000824307692b26000841b07692b1e000807707692b1600089df0769) (q (ReplayFast.packedGroup 6 0xd0c64087db1ba622e4327833b09ae215455180bd145a1dc43d6891d0af61b94207863d132a13240b087371a1e1f7c69281331a6e34ec30b8977103e12b41d6880b1106105c2a68e47875230942c64e45895a1d840ef4cdf99ae0ac45ea8bd717b219ec66f8a3e99af331466b8743147e2f7433d4e439b6a064c0908861049631b433a80509c8316345d982bc9643062c59082769c7f344c6d5807d1a06343c0b04e3d875219342c64e3b95020ea2716c3a912fe19347164e399bc228fa715cbc9185623bc0e5829f0a3238aa71bcd5f18ea2f2460d4e358bfe274c0714e3397361442718c5df0fca0ac2717c84d04b619345e48d5f070a1bc471181ce9c5b357c47a81cf1b06009c715c8071c4e02026f7cdef158538a66dc82c912aa355c0af4e279a0e2bcc68985831a0538965798d130c3a1e8c04088070b06341c6814e23876e384c0e54e219c1a253270fcb3f1b3210dc13b4e1d8776054c4b24e1b9b92263433a8a60998f360c47a4cb795a632dc6634caf871a1c0c1f885df144e1f943a18cae9c1336a461081451c11386632688f49c2f1bc40e54e1597422e9c65a4e059c0a2142709c9c103c537fe5e483371c1e37fc4e84e119a7a02f2707cbc918ee12c419b886a9657342c5958af5169a2c643028075023208b44198d029c1b0ebc5614e0b90b228a2704c18d11d1381e0f8891b14661e242a44e058ebe380e1e784569c0327041dd4dff9452216455c4dfd8aee16726fdc72704ed37e6378886a9bef0ca46fac859041937ce3c489651466270448d83bb03e235a433c4df18dc637be1d780109bdb0f0427c800a9bd72b0c6f4c3af1565337657e8aff0cf628fc3a18cdc9bcf289c2ef4de5823e0e3466287e50ade1d0c2ef84cf0cf607145838b9f147e32d46f0ca5904b9378e5cf8ba5196933d667a8de3194e11fc1118cf51bc2374c49e8c45189e320c1a18b871bb2339c2bd86e5081e18f426487370fbe04cc5ae82cc9bc724f4641830917220d0a673c62919cd378649e8c7f19061f6c5c68342994f24f463d8c7f194e374c3ed8b831716377a653c74909ae0a0c32782fd07ba329a6efc467061232846eec2fd07b9376e6e987da99eb24f40bb8c45189e2d7416681330fbe1cdc264863d081e124467a83a29bb30a0c17e83dd08fe0fec2f38a2d127a2a8c63d8dd789ae193c2334dd5842a0304464892b0f8229d451d857b0c5233cc25e83a30922103c31e84c90e6e1f7c0998b5d0599374e5438728994332840cc4ca3994602d2665c8d5199533160648cc49993252c6644dd18e3a26626e7c0ab1415373635c82f09b97212c2654dc9823624b26e3c5c1040137161ec802c9b872a6439e4dc1870e233a6dfc569035536f64d8865e9b770a4c3f14db988de03126dbca1f0d9d36d618788669b6713a409b4db187d601226d7ca550dfd36b61a488949b5714ac0b44da992f618626d3c2590f41369621880889b4703f44884da18b4207a26cfc3c7002d3676553874c9b370e6446d4d99937a19c26cbc2a50fe932c62b88cb09b2b06cc6584d93936e32c26c8c6671961363e14e8cb09b1b1fac6584d8b9962113c3444d89996202a43444c31986232c26c3c5bf196136160fe8cb09b070f5c6584d81805632c26bfca95196135f639c8cb09af723346584d798ace32c26bbc1a7196135d61698cb0996732c44138cb29ae732c42578cb29ae332c407d8cb29adf32c44868cb29adb32c42cf8cb29ad732c40f38cb29ad332c41e18cb29acf32c40098cb29acb32c45528cb29ac732c43a58cb29ac332c41cb8cb29abf32c43e686889abb32c422d86889ab71c740424d5993d232c26abc695196135561678cb09aa71c744a44d518e3a17726a7c71d07dd353638e85050769352e3b68cb29a930fd46594d4794ba32ca6a2c7091965350e1a88cb29a8332cc01782c0969b2d346594d3f99661cfc1604d3d944232ca69dc6d1196534e61888cb29a6f21a46594d3589d632ca699c139196534c64a28cb29a5f17646594d2d843232ca695c3ed196534a6658874f1965349e658839b1965349646e8cb29a4732cc2ba8cb09a4332cc4df8cb09a3f32cc3fb8cb09a3b32c42428cb29a3732cc06a8cb09a3332cc5188cb09a2f32cc5348cb09a2b32cc14c82c09a2732cc3f382c0964f2c9c6594d1199660abc6584d0f892632ca686c0dd1965342e51e8cb29a131b9c6594d07865e32ca682c87b1965340e38e81f49a031b342b185bd0f8209d4495816111922554235808099ff218c5ae82cc99fb32c444c83d711de1ad467dc01119f30ebc2a04ca5994a328454380350b920bf4184828303321ca46554cf7989e24f4372857b19e6179c23f8cf719422a1c6528c47050606646708729068632ac248830907461724150814702ee33d267bc2fd07ba2d6c1844cf58d4e3392679cc470c52339a678c2930fc630d461c892299df3284543819905fa0f7423f85e719d215ec43c8a3b13960d0c6768c810ee21f6c51687291546193c26b4ced989233ae3d6810b19c933a63148c4919cf20dc672cb5707c9338e5658ad115aa2b5c3c24ce199422a1c5c68b87050606643948ca899bf32d43a1825d19bb289c66dc5df14b133663318033199d335e662838d01921f943a185df0cf629645ef8cd584ba32d2669c9bd0ce20ad265ac9f1196a2b1456389630a22) (ReplayFast.packedGroup 6 0x30c45768d131c4e160c4038d031afe34446878161196238f42c18db507c6397c500824b0d561e3c0214e3d817a0d6c0a686791c7a0d02723ce47185a372459b8a7915da36646898daf118e38fc7248489129a0d4c2d682df14ce09dc68180431306343c403816102da32c44aa8df69c8f020459b8d5f16be056c03a8d131c7e391c24485cf049e397468183ab02c232c429080831aae37141c28561100e0ea47088a809c8f30b46d48c31166e056c03a8d131566253471385830b5a201c6818d7f1a46347433c8e471b92299c1a98dc5070a38ea723cdcf06b6010c05e83e30d56391a702cb7b10c138b653c881f1cca2dec2d682df10c2308c53c8aed1b32344c71f82771a06188472e880709be399c7164e25987630f461f8c41190624f45c78b89162e2e4c1848e4b081e265463e846719021f6c6e9864f09ae2a8c51687710f5a24743e08a7510f2239c4e581f3012a014c068831f072a215449987cf1172042c03a851b1cb6398c374884d14f2344c6208c3b16962d1463a8bc915e638945998b7b10c230bc3788e17157228cc5148e3f10d5399e2bb81d49ccb344c6d18d331cc32a045b586009cbb34446878161196214826fbce291bee29ba721c859065139266d78d5f16be29e456186e3049e020c7248bb3177a1de271ecdf50ead398e07680751cc62cd45968d5f057e03b403a8a791a262d0c59f8b3b10c2207c1d483851afa38f43b38ac3076e28cc24489c1041a1e644a680d91c86397433a824b1cc236bc2c186131a0638fc1378d111a1e36f437c81609cbb31b46af8b5f07f201446e78a6706b610e40ac8043017a020c04086ab1a523972731c6e914f2389463a8bc91cc6207c7328e63179231d453c8e25166a36bc7138583100e0a7c7338bc91b5a184c125872305e6381415a4e679cce0a7c6bf8c310bc6050c4378a33054e27042e6800b03c638dc47489a91c55399e7338dc518b221347158ab9146628a44358db50f75399e59a8e671b6a11643e4804310c2299c1a94e6794f2389c40385831c4a2cd46bf8e67167a0ea43268687109a0edc7098e2a9ccf36bc43086f106a6299c1ad8043017a1aac1f186389ccb020428c869110d628a45198ab9109a38aa731cb3516822ce44308e2f075139861c28c6d1abe2d7c53c80810a5e05643488353010629bc5338cb11b7a010c0b08d0f001a13fc6948abe9cbf36bc2c186130f7539761f18e469cb72d5c1f24e59875e253272bc4f90285385e5e48e169cab35740e74e51971e2c5c4278a0f0c8e01bc0aa84950b12242c3cd85d50182232449587c114ea33bc0e24cf5962e2c3c7298dd5068633d410a80c1119224ac3e08a7510f2272c58b8e531baa0d0c641893d17260c245c48c7d08ce2e3c64087db1ba6193c26b8aa3145a1dc43d6810b19ca2e4c5c78b89162e2c4c5818c45188e24f41848e4b081e18f426487370fbe04cc1668cb913020fc409f866305622f6c1a18dd50bce3764728847e99eb2f8c51f4e539ca611fc11185e719e9394e5c98309171e2e246ec8e519ba60f743ed82fd18f232842334cd988e62c2c5818a9f19b1393e4858589092a0554037864705ea337e5878b0b1606337a726cb950849392e372857b123a1eb43b88a2d1546135c72587db1ba63764327862908ce12f463e83a309220d0a646c919165e0b72725cc791902119c1a18ca109220bf41d183dd097a11fc2f386289c8f0ecc076807316e6028a6b1cd5f1892311c1d38757064e28cc43b85cd1a9a2efc5e18c1a9adf191c0378155092a1624485879b1596311c16685d5018223244958b930612311449e8d5f18862e245a48b45162e34a46b78d631ad6363c6c98cb118ae119c72483b1064e030c2aa8e471b96392c65082fd07ba11fc2f38629097a0e8c3e08a751a263204646834314763754248857b0c2e25dc207891d095a26543d683ad02c21dc44058d0f145a220c551841709ae1b0c32780bd0aae0cec2a68d251a6e34ec40f83a9184a16346f5857e9c9726840ca8da5017e2192723cc45127a2e4c1848b891b26119c65082fd07ba11fc2f38629097a0e8c6588d8f1ad6358c694858912161e6c5658c47059a175406088c912561f0453a8b8f16922d1458b8d131c8e2e4c1848c45127a1624485879b1596311c16685d50182232449587c114ea21e44e581f3012a014c18f839512662e246c984670f9e32c46c78d6b1ac634a45a48b451a26374c45c864f0676135c42a8aa3017a28b43b887ad123a15ec372840f0c7a265426481610e6e343c3ef8d25026634c430b84e71c89391e3ed8c81068628ec6ea84910af6185c207891d095a26543d6876102c21dc46878a2d1546135c361864f017a155c19d8d251a62139c0ef4e4997260c24622893d0c8e01bc0aa84950b12242c3cd8acb188e0b342ea80c1119224ac3e08a7510f2272c0f9809500a60c7c1ca89331712364c23387cf18ae32c46c78d6b1a52357c5c78b49168a2c5c6898e49188a24f45c983091712364c2338ca105fa0f7423f85e70c5212f41d18c571962363c6b58d290c8e01bc0aa84950b12242c3cd8acb188e0b342ea80c1119224ac3e08a751abe2d245a28d1314763754248857b0c2e25dc207891d095a26543d683ad02c21dc44058d0f145a220c551841709ae1b0c2a6864f017a155c19d8d251a6e34ec723881e9c93))) (q (q (ReplayFast.packedGroup 6 0x36a44744cdb9b8e025a6eecc37186631dc34e886a99c32e446708ddd061133765d08e4f038933b65d68ce319da0b344e583e9065a1b3438b8563014e16f2654cc311b5205144e64ca1971e2e241418ca11ba632a2677cc51127a2e4c1848b8f17122c5c677846718f231f41a187db1476374c2bd8dd919d132be5f28be317c22f6c1c68caf19ba26041588cb70fca336c51f4f3b80e6347c4584dfb968620bc6fd4f399c921d7a79bc4f907813cd66048c07173e2f645ea87b104ca1c846cb854a99af33142b7811f099e32bc0e28981173e2e945d48cb71bca2c6c66b4f339bde23d2798c899198d3cbe24d8d6b13b13cb66d18899063a3c7a790cda91a7e3c82795c7c909713ca642d868f02553c9e00582a702863c966e48c710552026c5304f239b9231c415489fb14c13c8648b8d350bf53c7e6ae88f51bde334a702ce0508ad3c767898df119a5384e1dd8e1319a53a2e745820c9e3725dc40f4f1985061b0a78bc1a5116e276a78acc310cf205444744f13986630d41174f119b1612c463b89389e1f0c9c55b8c529e1b063c5074e6f9b5230c447483db0afd33fe1d788f29ce70d0c739823503120bbc014865b128233fc3ef8cf71cdd330663c8c7f08ce33041844e9595962b1c74a4e599cb223ca76dc3cf06a93bae60f818d1dd538764dc8da91862299c70e8eda9e1736a4618854501360aa42bf8a611e13395c0054f07899e332c33d4f0599f22aca781c9551aae0ec43b38003076e0c9c51982a7138203c410688a501b23844052822f1b6e067c5e94f01804e1a445374eb196ae3ac276ccda9186214f42588ed89dff3b345c18dd8987f30945ee8bdf031a3bac1d38ab3064e122443b8ac31a9a19346634ed1834a3b42641cc83127a179c61f847e9cef125473b83a89dfb0f3c0614c3f990230fa77dcd5712aa1ad261fcc3f17062e1477cc7db0612374c743c3dd05060bf261fce87187d32b626b845d0c9e22e46564ef796b62d5c75f4ebd94762d6c2bd83091d7a247277ac7c1022d3bce10a897704a6393c2ea8ba105993bc648e857a9ddf2ca43164eeb98623baa776cc6718d618b2775cda90bca23a2774cc33186a1de2763c0711d8d3b36764847f07f6179c516893d1d9a0c22721c6911c8533966248ca719c93b9e6dc8abe9dcb2a8c0684ee38aee076a763cc1d1aba19d42dc8ec700a13b86679857a9dbf372c3e54edd8c7a21241254e839d0624f276dca671372152276cc5491c3b387433c4ed7817a119c65086c29c87363c39a8e429dab1e7c6ba4ed39c061b5a768c30500b53b3e674857a9d9b2a8c63f84d70fb63b2e45c845c9d93155c14182fd07ba0c22758c4bd194e18a41f28c451d613296652866a9ce739cc1564ca7994e1a9a763ce21057939fe6ec8629097a2cdc14182fd0af61d546738ec1008628b41848aa307ba135c3f7864f183a21842338887070a26346c584b11b2639fa74cc5571d313a9e75389329d8b3b04761ca2d15460c22760c91d19ce1eb46228eaa9d7f311c62783e5127a0c240858ebd95461eb451687709d5f3abc5374ebb859a3ae62ea879a9d6f0ebc2e74eb5914a3ace27c80029d630c2449e83dd1d053abe2458e6713b53ab63b884d7154628b2755c77112793aa6464846a9cfb39f43cc4ea78fb622e43e74ea581b23a8e0a983b69d430cb42de8717014d3a7e6db8bd29d3b0ebc3714e87971631f46408c8308ce1f6c743893c9957155c22e864f117232aa74dc4d71d33117432788b919513a5e15386c49c87357c7214e959b621df2749c3af13f937666ec83089d2337641844e8f8fde2182746c2f50e8530fe61f83089d1721643c44e2b8e6e38aa744c2a7146d3a1e6e985e70c9e11fc26b87489d0b1dc43d64e8388fe179a740cd8b127139fe49c835309ba39f642c85e2998f35746634e7b879e0baa73cc15500de191a73bc15500de266a73aca3b14e939ce55782e3194f05dc6538ca5054139c639b87de9cdf1cdc2078e6d8c7a1322735ce590dc539a667388e7008538ae148808099470f7465180bc9c6f27044374e3b8aee1c52708ca4f19661be272ec80b110537de24a815500dd39261e7817a987f31f46418467198324f46508cc10bcd2f4e5e98c39187e076271fc10b139538f60bd83cf043d389e3e280e30bfe29fa723c8370af5329e1118147194e11fa702c3cf074d38b61058c1a9c87020c5378e430f31389663383ca9cc7372425c4e5b94f2258a728c161010226542358e4b9256232267acb0b0cf633d430b84ad075a202c4418417031e2e4c5c78b8916962d1458b8b1316062f6c5f28c3b187a30fc6208c7d1902320c158851108ce1f6c184893d198a198c34f8dd31c961d0c09f864f081e0fc426b863d13022a8c2648cb9145a1cdc3b887ad123a39445d68e1504ba29642ef87e50066283c0e24e51859a394401987e50bbe332452c825d0c3e32d45cf8a791a26071417a86470a9a01bc0aa84950b12242c3cd89770baa030414888c9125621243e0899514ea21e44e588e703e6042c04a8053063e03441ca893310aa1f3c45c80750f26056c28d8e5b1cc638945768b331c5a146c53c8d13168a2d2c5768b330f2638146cf8a7915da36642d682769c0b146c53c8d13168a2d2c5768b331c0a146c53c8d13168a2d2c5768b3301da1e4c03a8e4714f205640408c2d1b52) (ReplayFast.packedGroup 6 0x32f665e8b9d1c9d32f65d481c49d733ae465e8acb14f2393a75cccdd059932ae3a48cab09ad33365858b03199937866f08eb9193d37865d38de10599327e64f8b9b1c9d327e5d281c49987330c64f4ad795ae2b465658ad115aa10426f0cacb15a201a2677ccef1bc22b6c5638cb899df2b4c7a78a3e997329e465a4cdd975a33727a7cf4f197203bc4c883b4997332e447c88c501dd32e600089ab07693d3e7a78cb9000219541da4cb991f20e0c0774f4f81de060c1da4ad795aa2b5c7a78cb8997b2b5456b8cbc9d5737141928875108d3bce6e682ba996f385412e8bab174e1c0c52c8981196e28fa668cba11e9633445d684cf03893b166a382e70aa1374e6e28a029def36a433c4e99975a33743cd80470d9a158c2de80a70e2e2f6c58b8343065a272c74c8ef709ae374c3278b8908cd3a665c787da9bf330dc6198df89d9b30dc61a8db30b893ab66dc8c39186605346c8888e970f2f1c5ed8bd917ae35746cc8f4d170e118454488ef0ebe2ae41938a3310ee182c2e68d4d1836313c6448c84970f368c6ae8f1f11ea3ccc3b389a9146617344c28c1a9e9b21343268f329d632d6c7584be397c62c3c7a68a3e9e67368c6ae8d991e6623ba5c6cb31165e056c03a8d131cc234746814b9197222e345c38ec8997f36646658277197e344c5658b451696337c599811f0a361f1453f85ff01c6274c0f2842b1d5a337c08f87c514fe17fc07189d303ca2e3c5c98d13168a2d2c599851b1d9a2e2474c84d71d8a15ec5658ac91c9e1e6c02386cd0ac616f47798a3f17562f8c1668eab06853ab60e28bad1d5a33bc1668ced14ea0d0c3e08cf512561e6c4648cba99eb242c2c4849502aa01bc323884f153e2ea45f08b0f19ea28fa665cd1314ee28543cb8b4516962cca65dc0c10ba937966d2897c997f2b2c5648ccd173a2e7c5d08a3f038a0b3426787c514fe17fc07189d303ca10ac1f486cd0ac616f4779c0a70e2e160c6898acb168a2d1c5a58b89171e2e4c59984210f2e0924306896f0a360bfc50a845f050a269c7668e9912b6144c1b18635021a0f141fb8cf309ae340c0b28ec51a3a343c168857b15760adc377878b115a02bc7a68343065a28ec4738a750f8209d4495816111920304779881f197e14cc6e780430b4a15cc29a8e951cbe0f8c52887b8998b33141584cd597822f0c3164e7d9b3a09ca73ccb5f1a26347c73c4f3f82b23cfc73e835296cf37342a88b670e492f9608f838d08e604fc5f28cd5173e07145f28be317c22f6c2678de5199632ea66accaf19a93d365f08b0b19ea080c33d4ce5975a338c1668ce502662e1c5c687df1e9a33a466087db1ba62d6c7484f4d9e9a1cda7a3cb9f03ca274c66f80e31e8e047a7adcc07180a07ec6c2858c9eb337346918d1d15052f4e6db88ff17a53d5e5e48c71185e1bc40e583531e8738dc0f14f55963208b275fcc3b188221aa795ca511e55335e3df8d6914092d666cf804c99e72d746794cd994b2187a73cc8eb1a3a0774681855905c93a8650a879716653af630185169c6b155c71a8c1d184630846408c7f172e2c0c5858b0f16262c5c5a28b4b17122e4c66683431d323764184893d09ae2a8c75e8a2d14ea1f0449588c901823a846ea8617095a0eb44058883082e063c5c98b13161e39e466c879b141e32f45ac4ea1827e3a845cd8b9d174229e466b8511147e2b2c215869f038a2d6416684cf1de61e6c1f4890b0d9a16242b184950b7a0554053806f0e2e191c4cd832d05ea0ea44e58ccf03e6177c04a8a5900a6187c06886e91d7e218266bcb9f038a07944e98b0b01c63d1c66b4ea186122a8c5168ea10f362d645658ad1197210447a74ea19c9e071275fcaed183e207c6898b351cca055c50a879716f62cca7a7cf4f13012d6602385d516b21b3416685631d7e272c7504e359c6a307c0ad8f551e86207c5d68ce3059a2e7c6778cdf14ea047c3e087c5125629fc46485ff0182038c2ea89d304a607927a1cc1d166a2c3c7a183a91a6639827a1cb0b1e853d565d68ce3059a1e6c2ea80c1119224ac3e08cef14e933066608ce89cf3242c2c48cd9092a39e44274cc196b6330271acb1719022e7c1a18cdf1d5a047c67687c5085629fc0f28e349ea71f044954f51964e08fa651cca306113aae51d85d514ea392e06087c11c9533ae6408ad115b20b340e28e4f0f36175406088c912561f0453a8a3b162e0d0a756cc5117122e3c5c98e9906123ab449e4ec189c234743644f319b463cc26fccc711bf12d6602386cd0ac616f40538717065a272c5af8b591d8215ec51d8a750f8224ac46480c10baa0b346278eab19d53d3e1f88a3e99e718a425e83a301b608d40c482ef0052196c4a088630fbe0b3439b8cf31e9b13242bd863d0dca103a7a5c103096a24544b18ac5193d3b266ec8ce79982376a672cbad1892338c67282cd074604cc3ef8737099218f420786e5092215ec1a18c8319cd32ae6558ec89e9317541294f478bfe29fc3e24f4596be368c6898a8102ae285448f87591a06348c4754df79bee191a5dacdaf14de2ed42f84f43975228fc5d28b9f196a097452c85df1216162424a815500de266c581811f199f0e3451387e50e86333a730cda3164e3982666c56f199633146674cd799ae133c1588ccb19993d066d18b27041e34ec11f4f3f9abe1a440414f3d9862)) (q (ReplayFast.packedGroup 6 0xcc33d50a988ce02f432788549d4f3a9c2334ecb817a1f6c76588549e333c6405e50a78f021492754c0811d523ae2652c93d10c232942f34e859d0a24f2852c93d00a60252851c043097a1d52850c043123a239a599c7a90c1a2cca681c7a9097e340a84fc7a911094276301810d1a05426e301828a990b054c4468c8498a7054c2cd8c529dab054c76a4c1b82a6136c60d509982a62b0284bc4f903c2314a84ac4f9024a306a6a6c4f90ff23532849c4f90c75424627c8356a11f13e4238508d89f211da845c3af077e314a6bac3af010e35d2844c3af01ae3532843c3af06e942161d78270a1070ebc46f5081875e205283fc3af051d41f606f82e51a0541ee06f8a409a4b28242d18d24a0f328244b78b32a0ef2824375507594120cd2839c59704ae35d2838c59710ae306a7e6c5970ede3f325f3c5970af22f9a837c597036e3532836c597052941ae2cb8a64a0d30f3c3058c84a0cf0f3c1aa8fcca0cb0f3c4018be695b30f3c4158ad8a0c70f3c0f75061879e06ba82fc3cf01e141761e789c4a0b70f3c3985059879e143a82bc3cf08d141561e78a7ca0a71b1c1c850518d8e256a827c6c7084d41363638564a0971b1c40650498d8e14b2823c60f003234927aac60f12b23d52822c60f123e340a821c807052e0c52820c80708e613c281fc807144e3322719ca3f0dd20fc40b74cd9947e1ba466c8e32a07b21644b68c84a07721640078c52a07321644f58d74a06f21642e68c1aa06b21641558be6a06721643708d4ca063216444b502f90b21282816c859037135063b48d40a0570cec692502984922cca813c51b166540962838f54a04718147aa50219072340a80fc5b11a05407603a8d02a03705746425019867e321280bc51f190940564838c52a0271a646ba5011885e35d2807c937183540360df8be6a01719dc5f3500993922f9a803c08b15b140163398d4ca0072364516500194c61eb27ffc1f313953ff646480c09ff712b41d64ff9921616227fbc11f07193fd6239813e998714c46614e799302330e21a8cc29d932e3c5c98b891d913c766d78f1c9e8b39e47a24ec79b463b1a76ccdc31db137fe6cc8dfe9e0336bc7804e5f840e397a56dcd4715b5390e6d78b5f18ea390a794cd9d1e513b166e68ec4964336645904f2598463c9277dcd9d1df53fce6dc80049fe336f42434fef9b9229827f6cdc907f13fae6e1836c9fd336cc17b4fe79b6613427f2cdb310a13f8e6ce8a189fc3367c3a34fdf9b32161a7eecd9913a13f6e6cc86809fb336644774fd79b8a1aca7eacd9f14b53f4e6cf87049fa336f41334fcf9b4a04d27e6cb1b11393f2e6cc88a69f9336942eb4fc79b3a216a7e2cdcd0aa12e065c0821c9f8736e42904fc19b1207c27dfcdb9111d3ef66dc815e9f7736e41a04fb99b861c7a7dbcdc311553ed66ce844c9f6736740524fb19b8615227d7cdc314f536ee6dd81109f5b36bc2024fab9b5e29ba7d4cdaf045d3e9e6d7805a9f4b367435a4fa39b5e17c256ccad909653e8660580d29f3f36940b54f9d9b9a1a127cdcdcd01d53e666cf8aa09f2f367c1c94f959b862a5a7c9cd9d02553e466ce83029f1f370c0ff4f8d9b9a0dc27c5cdaf01453e266d7844a9f0f36bc5004f859b5e09ba7c1cdb308f53e066e481069eff37242d54f7d9b9e0ffa7bdcdcf12a53de66e1873a9eef366413b4f759b5e18e27b9cdaf0f753dc66e488309edf2d7c4754f6d9b32265a7b5cd990a853da66cc863e9ecf36640c54f659b6619927b1cdb313693d866af80829ebf36bc3bc4f5d9b92014276dcd9903952b5669f8ad49dd72c6c2948d7f08aa06342f28eeb113a3b6c1d34ef798623bda654cc2b19512d3659d8e609eab2d347aa4f519b463d42774cdaf1dd13c4e6d78f129e2b36a478a4e6596763992663cda3198d38466dc8e109e5f37347974e4d9b3a335a6adcbcd1ab5340e6898d029a8335047264f3b9b9a3cea760cd9d1d813a466dc88fb1a461642646cdc9191938266188e089e63309c7984cc19afe3baa7a7cf4f082133a66748cc10b1e101c0774cc19982074c136858e998323e454880ee99d333a466088f90e6603ba660c1d30c6e163a674c58f0ef603ba657cc311afe3bda65dcdc906a533d627d8d99186e30cc35d8dfe9d2f05844ca892a9e232e5461b8c331c1e3c4474b847699db13e43244adb9b72273c2608abe95ab36a4035827b0bf5327e6e288469d5b355c7564ccf996e177c5d68ccf05ea071266fcbad1742337c17a81c49d6336944324dd5985e1bc45e48cd29ca736942734e199aba368c12d8e189bd337a44794ccd875e1f827a5c26905d23a6272dc52512561e043e04acd97ae2f646698f1d0ebe35341e788769e7f30b44638dc918ea2d7c6c9817d1e7d38ce34f82d9096a38cc5668ac71cb538ce7198f4a9e1b202c44184171e193d1e7a381c503ca274c07185ff14fe1f142678ccc9c9f393c7298dd49943393c65082fd1d622f8e1d184909c9f393c5f18b17068533965f18e4f9c9e02bc35e818f082e220c40583ad095a185c67281c497231c5c739c0a719e716f4568c5630d9a3ae675c842b1e8e2b42727c8ad0f161bbc15b8abb05a205947278cf3172239ca727cc8319e52b460e28eb9085607944e980e30bfe29fc3e284cf19993ae6023879b07d23ae265eccbd0f3617545d58ad10599) (ReplayFast.packedGroup 6 0x426473d91c105f224c48898e9920e618bc60b9104a38336046dd8ef3192246fe3178e98a28b18a48dc8c47228946f659e84651efd46ee8dc913f1726446476151b9962e2e428dbcc39186636547e1513397122e3c5c99132a36b160c80e51b3a2162ae47ec51b19aba36245e48899063a442c87b8f2d157242543e88fd8a27f313c623913ea35f2d5c72351ad9fc646ae84d887ca3530a0462051a798ea01f485f4dbb987230d46dd51a59a7243aa8d1cbdf17ba40ca8d0cd091f8d467e6c28c40a33b1aec7ec519b8a8a43228cccbd917ae353288bd041222e33228cbc9a3188146567278f1aa327323c64c8fea993b32746498feaa3232f848344fa19a2e0ebc1518fa0a31f31f48044e599f36396465d518d984619d47ae518b8cea3fba673c8bf03ee339a825cea91ea6339473a4fd195da2ab45904ff39dce3fcc7e8849906b2412c5a74fd19dce3fcc24c8fd0a31328ac4a791879d1a33128c2c5a512d20b247d48e1110ba3a7a8c1cde316162c0c728d0b51e0e2f546624eb99d7200342c18e509a03340475c51818dfa065c4bf8d83183a45f41b58cc71ac20ec48bfcefd1d6145f660e864d1b0625fc57d8eb51cf944ee85b913aa0032c5c5c88b93171e2e246228c7b18fe38fc7538f49200145ee76486291de245e45ab8e46a2f32e4c62291779d863a1286ccf5315a204b47545049a09e41245a48b4716163e7c6f2807b21b145d674b8ea8a2e734d47c9517195b20ec28b7cd33219d45b66038b9f144a1d9c57d8c41062635428b5cbcb221545a65818b0b17262c5c88c916717223b0c8a151679bce3fe46fb916517aa3a328b2d0b71c61458e5bd9026a2332e3c5c49118a2373fdc6f384b7086e446a8b0d0ab1c61457e60e915d9b0a39028adcc211b0a38628accff5153e42ac57e90aea2af2b245678a791d292e466728b90a2ab352c884515395e6343c80e5151815a3f728a7cb0f1c6532b62ab8caca29b375c5c58ddaa2972d5c65351499ff237dc4278bd5161642aa6f1cb9f19de378c5648acf1d29451e6248629228b2d5c77a514398a2312489fce85227d45066aa8bd51cfa449489c513f96ae38fa89eccb100fa16947de513ba07e33245ea8e8ca27335547d25137996e378c81d51359d1e44ce743912da25a377a898cbcd179e39f2897cf191dae44b663c8dda974713144208ca31d1d378e5d48de2a23b44747464cd999b22e8c374870302dd2e8e5ce8ba3196944ae26685291fb233ec73e4f2d9aaa309c5e58cc71e5a1d9c311910a9bc738e46f1511ba23642b2894cd7d15f5449e5ea90ab2082355473e8fa5224b287487851238d5611e479d51219afa30741408279223f2bec6f58f3c961b2c345828ccea23b42dc88dcbd51c61374658a8b111e9e1e1411c8dd0a233155c74d511797b22f5c71c8cb89e072f243918cd29b7336bc6dc8f029d5f36bc6ae8eae9c0f2c646c48e069be736a46188df29ba329e40348dd099fb309c6ce8cfc9e3f309c6d18f1ea22b37247634e1d985a370c70e4c3f9b4635f461f4e2f9b32368c7174e7980d214444b18a3f07e239e2661c0690a22258c374804b19853cb66138d831e593cae6e48b7b1e553c2e6e48c231e153b462978daf1da1387e5778e1e9c3731bc6118e1a9d032e540a98a171d01444e2cb89bb1f413f0658c859705c23f02888c3cf09023e82887cb9510b21374740510d90b21fc47d0510b9632216448d8fc09edf34540ee8f6ea21334540e88f6ea20f2e540938e80a20b2e541808e80a2072e5405b8e80a2032e543628e80a1ff19b47d050fd963216bc7e050fb963220d47e050f9963204247e050f7963212ec7e04cd7844236743d1852919ad43d669e8ec49e47221c6118f229c47309c6d18d85179235746cc87010a3224a471182bc9e2f35746d1852f1e2d43ce5e78d9b061543c65e78d9b026143be6d68c35034543b66d68c350fad43ae5938da3083143a65938da30f19439e5938da3150143966e08c3d018d438e5758d9708d943865758d970cb9437e5a88dbf0ae543766df8c3b0c35436e6cd8af9120143666cd8af91031435e69f8da90f0d435669f8da900d5434e69f8da9082543465938da31501433e5938da30c01433669f8da90475432e69f8da90bf543266d48c310afd431e6d48c31139943166d38236a18736a461881c29c4b371c7124afb9aba368c47a4e559b463952720cda31aba39026dbcda31aba0af2620cda31aba163270bcc2f1b32385a6d8cc371b6231043fe4b4f969e36dc57d8a489ab734441d782511ab53a56034851112c61c0c73c4f5b9b4630a47ad4b5596aa3a525c0cd2910da2e02860cd2909ea2e027b0cb5f02a625d47b050bf96be13e430a8f60a17b2d7c1d7824f1ec142ee5af88590f323d8285ccb5f02c63d8272ec3a91cba105c2a64e8d838a3a3433d4f079e0e0712786cf0d038942de0e282f5071942d60e284cf0add42ce0ef890b11e142c615888070cc613c2664c2b1100e1f9466450af8562198c09f4ee586123b944304e879d0e0c227a4c309072a0c7a77ac3e5008620dc4734ca787ca010c65387549c8f391c1f24e3f9c7e0f92739c3430a4a39cc51d806297c70d0c25e8be29ceb39d41a14b9197220cb41a14cf399e609d40b04ad184963bd45684f47859a207c7a48f469ce30b347388132a15b19ec08f8742a157)))) (q (q (q (ReplayFast.packedGroup 6 0x3e6a8efcbad23b63c325fbcffd1cea3d4a7f0cb0323823f8410a861716b63b247708cdd1e3646e489f8ec317ee2eb47fd8f0d196e21c477c4bf7a28a2eb410a86171ff63c3454f8b1719ca36f465b8b89171e3be45fa8bf117ee1794858810f151602648ef91c31ce644bc6788d811b221edc3578ee31bd1441654f8b03215d3f867fe8f5323ee3f8466e919523fa46ec7fe910523a23b846418cf7081e476c3c98c351756313c61b8ba11ed2365c57591e515fe47fc59a8b3b168639746528d7d18e22cac73c89431dba0dbc33a8f0b1fce1f1c4ce903d1c6e48028f2d1fd23822d6c8dd8ffd220a47445d68ee123b63c3454f8c8319ee103c7368c4f1d061e4c65b8e3123ca47148058e2b214e3db2900c17d1fdd429e2f290a72162360404c8ca29edb3da46cb8bad23b63c346418cf7081e3ff461a8bab189e2e9c61b9009215633b48f084e51eda2d0c76e90991949429e5d691db1e1a2a7c67b840f1ea636f465b8c3918662fd45f88bf70bca42c40878a8b01323a5c8538ca319e236443db86af1dc637d47088de99bd2322c60f90c89bd3313c6f4903c9f532bac5d58ba1160e085c73c500b975a476c7868a9f19ee103c65b8bab174e27e42d986ab21623a5c65185e51d5a3adc80551e59ed2365c5d691db1e1a320c67b840f186a2eac6278ba7186e21c480490ab19da47842728b431dba329445790998cea3f9a882cbad23822d6c77091db1e1a2a7c6418cf7081e313c7418f531b7a30e46198ff5215e2bf48558bf517e22fdc2f28871208647140878a8b01323a5c8538ca319e236046c88c1f1bd21edc3578ee31bea40f48648c8b1c21478e2ae83d1124a44ba6fdcc1f187a46e489f8c35186e30cc7b48dfb1b2e13947478edd18e20dbc7f2867503221f1c4ce906b1c1638dc75f8fef1822201404b4b2d986a30cc8ee8fac9ed33da45968f6a9fc346e489f91c123fa2d6c7618dbd19ba32dc5d68c4f161a42dc8b291f51fea2f845fa8bf117ee47445778fe1238247d48fe8bad216e3fd48e88cb722ca2c345ad8dbd19ba1e4c8ff8b4323c647ac68290410bca46527f0c55719563a0c7708e751ea63ff410a8f1b0bca21c482091451a0a2a2c04c91df1ce63c646df8cf11b023d543db8a771dc647fc59a8b4321920d6c74751e397c233dc2078cdd196e313c61c8c3323c63b848e28e83194a21c44a78c711e36410410a91fb1fc23ff46df87f31bbe3a5c6ca898d2209478e5f08cdd196e313c61c8c331cea3d4c7fe82151e3617944389041228a47ec7f08e83194a36fc3f98ddf18e2470c6ca817d220b384475b9104a3ff2bbc7bb51fd9d9247f27f0c66f23f547f68e08cb7175a47f477091c1196e2eb47f08c3b23fe3f8461d91c119ba32dc5d68bf104422fdc0a291db1e1a2a7c8f18ee123ed478e7a98ffd042a3c6c8f18b1716b63b846de8d35021e27e454580992386412c7398cf1013a1abc2238e891bea42648dd91b9227e3b0c52591e51f5216d41be912ea3ff2c5c73a8f531ffa085430b8ffb1e1a3be28fed14509f6476c7868ef89a93120c6a48d40a3f7341457a9022a3f3341c11c4ef996062c2c8b051e5a3ca30e46198d9107aa3efc6b48fa9237244fc6e7884106fa3bcc74789311df13ea65a390d69fc33f8410a8ffd1ea63b848fb4c7d990231f48f88e869fc32eb430b8ffb1e1a3b848e08dbd196e2eac61c8ba7186633947f08145053e47bc08791c31c222f9c26f4fe18c2e2eb47fd8f0d153e3b848e08cb71fc22fc41108bf723be478a7f0cce51dc22c5c6e191c11b7a30d45d58c39174e30cc80490651d1208241f08fe11c2204f48e185b3209614647d451f1a3e2377a8faccb71bce2eb48fa51f7962e33a473a51f59d1a2bf48b251f39dae3c648f8cb831bb547be54f90b1208247b657e90aaa3d72bd45179022a3d3376c6eb51e3960642c28efcb1719ca36f461c8c33021e2a2c8e18e731c2233c473d83e0a38336f48dc913f19ba32dc5d68bdb17aa47048ed8f0d23be11f418e8cdf232a46ec5258ec91dc22d6c8a28ec323c63ff47a98b171ce9478e10a8b170c2e2c2c5a38b89171e44cc85591d720822cd45a08b391a6a043c4fc80991d1e397486b91c3209644bc28c8c711b0a373c8f151dfa38233748ef8bad23b63c345ea8b0b2155477e7fa91d1232a2bc48ef4ce7989e45147418cab14962d0467390d4a3cf30dc6198c7110d5479661a8c331f5a13bc7d151e39b220f5472c51e195e22c828efcb3f23761e4c7bb51dd9d4a36da8edcffb23b3393c30b4e4b9cea392c10a51d7975a3fec7868bd5196e42ac8208d35168e46ec52590caa3ab2bc45904ce796b6339c74351d3986e30cc638888710d547465d58e151742330e7198ac9159e2b4c66151cf801a454a8e6caf116122c1c3c98f6b042e08e48e5cd07236947264b48d52a38f2c2c85551c197d22fb43f686db1d9247026f4cc1f1b0224c43568ef31bd2466a8e2cc4722953db67fe8af11ed9354e744908f186a30cc5d08f131f460c4c6a94f6d989e3a0c65587930a9e056476e8f6d1949470677091c12289470e6799073962e39d27b6c4e516863db28e0cbd51b122f6c6de91b9227e32dc5d68bab187230cc5858b4917122e3c5c98b171c9e3b0c73a86171ff63c348559041021e2a2c04c8cf31ce644bc7088d911b02137c09483e11d6e) (ReplayFast.packedGroup 6 0x3faa91bc03d1b2a440a686caf51a1948d68ff91d0a467224c61388991c9a48c667d8cd2a45f397444c82811e3d48b671b8f22a457374c6205229939e3e1a6ddc9311b753e8664a8fb69aeb3e846ba52279be63ec2912cd5901fe381a911c87524430d2c78e5099985e426405681911bfa3f7290fcec91dc137ee6fd8e86a43b32ec7358fa2a4373b8c7e08d691ded486660f8ef69bf7110c29e91f098fb2bc413f8f76a39347242fe8fb09bd337a47d24b15979620a48e98b11a11a43da900c4430a7a3a6289ac98d13f63a62769cd7d1ded480e4148bcb18e2474c14d87e91f8238dc6598f231d023a62909c5b910ea2cb257cc8411d1d484628c8edaa41f2c0c9074f6d99ca41ca907d20f23be32dc7b6921115f233740a28ef8960f026c0be835b23e52c265848b0724263b046839202a40f2c245838241240e482c11c4af9996e48445ad8ec915f245148dd8a4b241e477c54f8ed3196e48448dd8a4b1c62483c8ef8a9f161642ac11090b11a6a44d458b8f6d196e2eb490891651bee2d6c7648af9228a13148dc913f1d860df42da912f1b9e31c490786f123be38c458590ab23b62a7c11090b11a6a2f8461791bb149609049008e751ea63ff410a8617161e2c4c5a390cb167239740fd8d8519763b0418d91731cce341c8d48239074a391289acb4721ad3b4e7698221216234d489a8b4721ad3b4e8ef8ef9196d44d68dc913f06fa21042da913495f332dc908920f23be13ec77c52119eda483c5f58bed17b646e489f921115f2192c2e38db520e63b4c8998e8ea0e741cc5684ed39bf23b4c84c4af9a37244fc5ad8ec324223db490780cf19ba476c18e8beb17da2f545ed920123be32dc66f91bb1616292c4ee90ab16a2410473a8d351ea63ff410a861723ae2d1c5c48b8f22662cd45a08b3921ae3a3c72e8dcf098a1bc46388df9225e1fa40fd8e3719754846907847d1d92451284ccc35186e02b484c4f6d9d923b828fbc17d207947968f2899ca04731c48c5520f9606483a686cd0d0fe6408a907d20f2402477c54f91b9227e32dc5d6921723a22bc48fb8be117aa2fd48ed91651bee2d6c7618ec923761e4c12089dd1eda32dc8fb8bd52376292c764921723a2477c54f8b3f2422267c8a2894f216234d45a390caa4232cfc8dd879315e23dda7b6ccdd1eda17948a290b1133e2d4473a8f531ffa085430b8b0f16262e245c791331eee2cec5a18ec11ed239747478adf1afa08e46838f931a7a34bc89792111c89481627f8ee6a3ef483c90b91d115e248048ef8cb723ee267c902920f242e47448fb899f15e2477c65b8ec92376451457c91bb04821e4c59f920123be32dc5ed8a2b161642ac8eb90410c2e08547fe8f531cea2c4458a8fcb22e63b0456f91f895f338c47d490aaa40b3374902899f0fda3b248a252059c6242ac5838b091d9246ec8a28241137247bc76081c10472341c556901ca3ef483c90b91d123be32dc8fb92051ffa08546728b170c2e46ec66f8ef904821e4c7fd8af12402477c8dc913f196e2fb45f48beb0db62c2c5878b13226642ac8208af91eee3da4760904b16762d0c56f8e5d1d1e08e46be8c7102b2473c8f38f0b2386032c74c8eb7236d4816907921723a247dc9028af10dca103c90091df196e3d4c5ad91bb0f2627745a88e7517b631f47188dfb21552d465a98b511f1d481690091df196e3b248a289b90fda47bc71890ab23761e4c1209204a3ef483c66e921723a22bc490b91d1167e46ec3c98f7699bb337478d82151ffa47dc7a95217a3be2a7c7fa90af17aa2c2c85552159dba134c71552139a723e4a908cc1f06b607ec6f5d0c91bd646a2907cec91dc147768ee8ee8a41b36dc7528f5ea417341c904caf32369481e0e08ec095f32bc4120879317562e847b48ec115d62be456f91cb1cf148167b48b231d81480e0e082389edb33744389194a14f34248b9520196064802805c12115a147166df85a52046343467951c1a3be44128f2ce371fdd480690091df153e42bc8f28cb7238233748e28ec91dc247da8e2cf531ffa085478d81451df1470658b8ce51d923b8465b92012376292c8ef8a9f238239d48e29145132606a4825900b2382477c54f9201215e47946da8dbd027a3c4c2458dfd1792171c6108e4b15a1402e8588d35168e435a725c0ad1db547168ef8a9f240242bc8f28cb709f63be267bce0b0f1148065ed8cdd1d923b849008ec917aa47048ef8cb719ee11f418e9145035246ec5258b0b168e42ac8e290d6a40348048f280cf1e362c5c72551c59a6a4102900cbad1fea2f548ed8f0d161642aa8f2d1c119ee47448f28cdd1d9248047648ee11ffa47dc7a95201842a3c6c8ef91d1238232dc4cf914510e23be28f2cec919ba47947708bdb1ffa3d4c58b8e74a3cb085478d87ed133e451267bd1df153e33dc85791df1fea2f5458590aa99ef477c54f91c1196e474459f8cf71c6246ec5258ec923ca2d1c86590d31a6a06a4858894f228947968e891df23ca42aa763ca571d8d47967d491ba99ef474459f8cf71ffa3d4c5ed91e51d923b828f2cb171ce933de10a86171d9247048dd8a4b16162d1c86991d7035228ac8a24fa994961e4c59f8af11f962c947d490cb1fa23f8668e901ca3fb251c74c51c1960647048fe91df153e3f8485791d1167e46ec3c98af11eed320e7d98de99966)) (q (ReplayFast.packedGroup 6 0x483c8ef8a9f237244fc85791331d1e3ea45f08e4f1b6a267c2e391d115ee41ca727cc2323b6497c8ef8a9f215e292c3c9924f237244fc761920f1c9e487c66e8af1167e3dda727d1d117921bc435d8fdd03c638dc3788bc9184631c465b925f175a459490f8cdd241e477c54f8b4717122e3c72792510c2e2ce472e923321ae34d491790b09f5332dc92f91df1df12bde5e49098a467373c2628cbb03f644ba756d1df153e32dc4fc85b321623ab48e1525198e230bc65b925f175a459490f8cdd241e477c54f8b4717122e3c86990cb1b9e13146998d35225e3974858889903f637547a18cbaa49f46ec9278db5237244fc761925116f6064c66f8ec9228a2c0c6fb925f23be2a7c85791d12466497c8ef8ef9196d48ce90f8cdd1682292c69f8b471696393c86586171a3648cc57b9026a4a3493c66f8ec9228a2c0c8dc913f22663a3c92f91df153e32dc857925118e2292c6da925f243e337461a8c37167e09fc0908ff31f522f8483991db027647fc61186450cea43547f28dcf23c93ea68ef8a9f24be42bc65b8e31243e33747d490aaa4a347449288ef8961b1c047f951ffa3be2a7c65b8d271a6634d472e90b11852484a927d1bb249e46e489f8ec324be487c66e920f189e30dc6198a4b23fe3b248a28b0d17c247046ff879316822bc47bb4dffa3a20cdc5e48c210d763f746ff8ab91bfa40f428a84ed24c22c1457a91c524ae3faa586d25f23be3be465b51ff8f26493c92f8df723ea47fc5868ccea4c348cc7278616a467487c66f8cdd1682497c90791df153e32dc9198b472162488669a90caa467476c5a08b4717122e3c86990cb022634ac699912f1c8a39741929232a49f46ec927922124a23b248a25221a43e497c8e0879319ba47445788b3f1eed49564fd898d1959494690791b9227e44cc747922d985e0cdc5e48c4f186e30cc35d8dff1fba1d7c0f1922d23212c3619b8bc9243e483c65b8bad189e30dc6198df7161a459461086bb15ea47146ff8fdd0ebe2ae46fe8e492322382c28a806710d6464c6098096a4b337bc57d524fa4be477c77c8cb699ef2f248e98e0b0f121b5c830888719ee3ec4872c4c321c948be6fb8d271a5634cc9178e44a38b30ec73a91c4a49b46e489f8c4f1d063a3c9019144a4bf487c66e925f249a496c8dd524da4be493490f8b19242e267c8e88bdb0b8e41cc8dc913f178e36d4907913321323a3a926d1bb243e493492f924f178e46e489f8dc31b9e2f6c9078c4f13ba496459a91331d063a3c92886f124a649547bc91c31b7a16cc91052599496487c66e924d1b9e2d1c8695221a4423fca927d24f24bf333c90f8cdd249a497c92c92610f923fcc5ed892f20e636d46e4920f1e962f1c5d68c35189630dc6198ba1188e30840568fdd0ebe00447018e9d210a3f9408e8acd1f461c047eb5261a4be46ec92bcb4116f6373c47b8f8116ca3dfa92cd21f19ba493492f8b411b9e2c6490b91b9227e313c8e892590aae32ac7418b5b228a3b0c7a58f1924ae34dc3c190771d35497e92f8ec92289497e8dc913f226a44cc747524d96b6487c66e924d24be496c8dd525fa43e33749268bdb24be498449787c903da2ab483991d7241e313c6aa91fd228a339c6708e82a4c346ec8eb8add1d92451292fd21f19ba49345a08b19242e474492b87932375497628c91dc9e5b2264796525b90822d045258b4721a549665a08a4b168e434a74dc5571682435456a81f71d35333e7649144a3af2d0458591d71c9e185a6e8c7011e3947f619b8829179630dc619910b21ee1e248468feb1c1e47f256ecd5501da2f2c5ed921f241e2b7461b8c3310520cdc88590f71c0e1e248468dbd10ea08a41ae8feb1c1e3fcc8e18e99139e251c8398f8522a609344b98dd11ce5495e0c98af11eed3ad675a8cc6a49b46e489f8bdb243e483c62791331d063a3c5e5924d228a493c37892570b8e42648395257a37244fc8998e8f249a313c7419145249e487c66e9257199e46ea92bd1bb24ab2f6c90f920f24a6470c8a28bd519ba477c65b8241161642ac8208d351a12043c7c952539ab227bc6fc525197b6487c9078dbf09fe37e46ac91c2999f2c645258ccf13ba2f6c90f920f1aaa37e44f791c308663a646df86f1185e31c45e59099055241cc7f782d506363e3c6fe85b31baa0d2c7f94ccf999e2d1c9078d551bf210cc74c86f1185e31c48ed82a91fde0c6c6fe8dd51132397459c8d33219537e65e58b111bf1350e6a191c2a49f487c58c921719ba47444cf8af123762cfc3c98f76a49b46e489f91331d1e483c9014ff3962e412a909ca57242533866ce8bcb17b6487c6708e7519560afc9078d1f1a3a34dc7f98ca3238634046a1512d9d0e0df42da912ca3e33a1c0be809b23e1492e6b4910aa49309e479e52479d0e1ab431791f0a37f1ab48df524582fa026c74c51759792188c28c910b1aaa41044fc810f22e93c9e005908d18562f2479351ff996e2eb485b91651fea47fa921c69d236d490685791d09c0b3f9c7028ef6a42b39b490a8ffca47f33e489c4ddd9b2a377434e908d220148f663792399b1a443a793c6f11bf23c9c91c4d439ab227bc91d8d429d033a0487d523b9f82137a91cc4331d31350636e8b7f151a35026a1cc39186635646c88fbe9a83350c6a051ffa3a22d0c0c991fe99ef2f244438df919ee) (ReplayFast.packedGroup 6 0x442c7f98dbf13de48bc7c75235a43e48d465b5243975a37dc85b8bc717b609049278c2b243e32dc6688c391866490c73b8ddd237e2c44820920716123fcc6de810f24a2470c49d89ef1c2137765ed924f243e483c65b8caf218e41042a28b091d32043c63b8ddd23852c46927920f186e30cc6aa8d7f1e2a3a646448c8b162221aa921d24f185630c490f920f196e2eb46be8ef71e7a3c545c3923591321c0491a4f95975a37dc85b91ff178e2f6c4ee924f1856487c9078cb70c461c8c28c8f6d1fe60b5490390411aaa35fc8858fc10eae137c6578f151b9e3a647ca9243245d48d682092071fe537e66fc91fea3db493c2a28d7d243e2c3c5ed80ed04823b046cd91f91c8a0a048d48fc91b8a02c48f68f8aa3f33b0469783a523f23e4a6fcd24f1e4e37e2903c9f9240d2b7656e8cb723be3be28eccd39219d43967d890e51fd53f3e5d58ba719ca402261dcb3d01764342788c34b11323fcc75fd1bd1cb933de8ff833717922eac5d38c3318e233dc0058757211a3afc81a4cf7a41e0cdc5e49099249e299c6158bab189e2e9c8638ef70a8a35ac67b8f1118762f9c80c4ee98e023ba256ed1ff19be37dc7649145249e48048ef8b0b21562f1c58c82411856483c65b8c3718662e8419b882915ba489c90d8df31fd641046de829b0986383c74c8c9d192a431c3ab8ab3221641fc6668d691a2235848798f931f9e34bc722d1d91c8937fe79b91009bf3493c9228c2b241e431c77b85451ad23a642198df8a3ff47fc6ff8aeb133e4742575cb03242d333e04c8f929bff37fc3c991ba9bff46ec6ff8bd52382474457891ff237244fc761913319be2c3c5898ccf243e2f548e091d115e2476c927920f189e30b46388aeb18e2493c616921f17c22f548e091d115e2476c9078c4f1eee3da40c68b3b1cba35f479e923500161d5c1d38e571bea47944ee80ed15e2487c8ef8a9f196e30e4619862306de41cc4a182390b0640748a98d07238642c47088dbd03022d4493051e59e1646448f28583203a454c6889243238547960be82391fde250c8f24aeb9fe605640c68aeb1676473472e817d013635f48c89256999f3a3c5a18f76a04b340c8125257874e3cf2575cf7723a1479633a8f6ca4c33e148f6c24d1ce537fe8dd8dff0f2647b48e88af1249e46e489f9261248a44cc7478b431eed37fe65b91df1df12bbe8858766a24f44848934e1d985a35f42dc8e1d1ded48d6517924f183e27743c991d1243e483c61a8c37246a3da46cb8f6d0cea0dbc7f381911dc63bdc6e78b070d563de2582c1590b7232ea930c79315e246e489f926122662c14578879323b6487c5778dff23b61e4c92791e5249e30b45e58bdb243e188c1b79073161e476c3c98af1249e483c7bb8f6916762bac4a18e5d047235f42c18ef723aa40728f2d1e51afa397459d8c7c9bff37fc8f24b059d1e2d0c7bb5261996e379c5d68b0b1d1937fe0ac8ff295df493c6be8e5d16763dda8f2cc71249e30b45e5920f1dee3c2c0058e99211a10cc8f351d58eae3444885522f8b66470a8ffd1ff245e2f548e091d123aa48bc5ea91c123a247fc92791b9227e064c59591e4a3ab45146278e83249e064c8f291f1194948be8ff8c4f23da4744917914523aa313c91791451d0632ac8ff924f23e22bba8eac193194948be8dd922f23da47448ff91b9227e064c8998e8ea4a330d46258c33188e3a248498fa31e260c4c7eb522fa3fe493c5338aee965737ec5338e8ea3ff46ec8ff8b2b245e1e4c5ea91c123a22bc492791b9227e49446fd8a671d1e2d0c7bb522f9d9245128ffd1ff237647b48e88af1249e46e489f8793245e37ec5338e8f16863dda8ffcec9228947966da8be1243e064c090907323ca04ec5f0924f241e46e489f91331d1e30b48ff91d4a3cb3b248a251078962441a8ffcc71189e002c3ab8ee31cae14547f78feb100212c481e51d5a49e483c0c690c6a4a32f548e091d115e21e4c8dc913f24a2487c5ea91c123a22bc40768793249e483c6388cdf23aa31c49278c2d15e2476c5f0921f241e313c7bb8b3b1cba06346be90c71e16002c1d38ee32322395c76c8cbb1b7a48dc6e29229238547567f991cd1eed49468998e8f16863dda8e6cc2d23b62cec72e818d0b72431c70ecf0919752cae59588871d924512595cbd5238247445788793237244fc8998e8f16863dda91ac79323a22bfc58092351ed22cac8fdc94304712bbe6da921f23da474492791df196e2c2c8558ec9228a393c58b8e3115de47140f6827f23f63fcc8208d7f10ea3872917c793237244fc91791ed23a244cc7478b4315e23dda917d1bb243e393c58b91db23ea31c4443924f185a47b48e8920f23be32dc3c98af1245e487c8f691d1110e393c3c98af123b647d4638924f185a483c8e68ff324a2002c77b8d7d1cba2cec8ea522fa15638c491a91c5167639746be8ef71e16002c1d38ee31cae418428a92339fde3ec47f5867521c949466388887249e30b472b8cbb1eee16e459d8e5ca39b2bf43c9921f249e30b48f691d1241e477c54f8cb7239a42c47b48caf09ca002c72b8fef0cea33948394e4fa49e30b490791d3979620a490d829b23a547b68ef8ff523da485a92fcd1b1a32409a92dc8991e6530f661d8c3d1fd5493e5ad91bb249e487c66e925b1606497a7d4cb4b20f1497e927925f243e))) (q (q (ReplayFast.packedGroup 6 0x1e4c8ef8bdb16322f2c90b8ec91dc1485e8ed92171d9244cc5898b0f23a2260c3108af1228a3374414920123a63a3c5a181931ece307c6f9921b0536472490f8af123761e4c5a181931ece188466e8ec913064514076815b236229448e58e5d047235f45718e05007e3e2a8e4cff312d247247f58ddd08023a648e18947239e47ec7b651dfa43e477c65b8aff243e477c54f8afd0b52490257fd0ab1fea38c458ac6a123a1449e41d92289d7f487c6cf91df237244fc65b8de7175a3afc57591d1224e3afc57591d1243e477c8dc913f196e2c5457f8ebf15d6474458a8af1237244fc8998e8f23762d0c0c9879316412bfe855904122663a3c5bd819315fe46e489f91bb01da1e4c8998e8f03262d0c578921f1b3e2f6c5898b0f179620a46aa90f91d6e33448e18f4b1fe6273c5288f6722a63dcc571823895ff38c457f8b01163a10dc66e8d7f1c0a3fcc4b491bb11ee2d0c60f8c3d1b9e3e045b28f7e987b35fc90f8d9f17562e9c77b87571dc6145461e9034a24f2c2c8558e8d20823b24899914506d214cc3d38cdd1c6235fc5ed8bcb1aaa476c8938bcb243e367c61692451dee002c3ab8e572216188c2198f251d31449e7478b7b1686307c928910b086627bc74c91c315e2487c1b4853319ba2dec60f8b43237603b43c98f671b2e449c5288df8a24f3fcc6bf921f1b3e3c545598cf920fe002c84891db237623dc0ad8545224e397402090d121d2398c92f8da11b8e3bba8fcc00d22a5449e6bf921f1b3e477c65b8ba114ae449a928c7570ece35fc8dd88f7243e367c6578dcf1efe371452880411fe6397452b8db69c0b46ec47b879303262d0c5bd8af1243e367c61a8c3714a23d9c8da8e631efe365c11c8dc71b9e250c7b68c1f115e38127a5d21f1b3e20a45e58d5521ee25a443a8e071e96494258ad21f1b3e477c65b8bab174e221c58590ab20822c54718843719ba299c6168caf0eae3b8c28a8c3d20692c5690f8d9f1629381e6e188751aaa381a58acd551629474e616921f1b3e474a75fcec91dc1426690f8cb71bce2eb485b8e8d1fea16a48e8520f9a76328a927c5b923bb295c8ee51ff961642aa6fcc9cf0b663e1a740c85f19ef2df48844cd1987230cc07f82291c21487e5ad921e9f9f2fec7da521fa43e3f3c7f98cd119ee3a046fc91db17aa47fc927920f23be2a7c65b91bb19be2c0c0ad90b11c9e426472e4e4f8d7630ac6be87011c1237b47ed4fcfa49e37e48ed8cdf19ee32dc6688bd523be2a7c58190b12376056c8d88e5d1afa3a048ff8c2b241e1aec704800b1e6e2f247ee4cd19d0237e492791ff241e2f247884cf79d0237e492791ff185646e489f920f189e44cc7478bc9031a1aec7ee875f03c6380471b8ca91e4a05f48c84f1198561aec6608ded1fb93a068ff921f1d0214647f94e819d0236d46fc8bd523fe477c54f8cb71d9246ec5878b1314a203b419b91451e223ab458190b09d5b27e456e4f11a43e3b248ff8e81237244fc76191bb11ee0cdc8a280ed14a237e45898b0f19be2dec6da91db17aa2f849278c2b241e2f2435d8cc100161d5c79b8df51fb222647888add1cba478c7568b3d02b647ac68e90d095ef22646db4e81a3fe46e489f91330de23a3a8aacb7d22a937e68ff91b9227e487c9078df91b6a3b248998e81228a192c2e38e8f15ee3db2740d1b9227e3a048fa91bb02b6487c89991db1bf236d492791ff1856483c8ef8cb719ee3a3c3e4892f1fe63db478991ef19a2487c6fc8e81226646e489f8cf71d1e1f247f9924f23fe30ac6da8701241e24bc7b68fcf015a393a668d0991cb9393e79b8fdaa13334e459e8e609e270d2c43a8f13091637f40568fda99ef33dc740cdf91d02192c8dc913f213244cc7475099a43e37e474085c71eda47fc5e38db5241e4262740d1ff178e37e46da924f1856487c90791b9227e3b24899914524023a0492792011c9d3a06747892f1eda3a040058f37015a3f72709cc2b195e0d2c7094df99bf246ea56ecf871f16160c44882389bf3477c65b8df91df13d163658f449bf337e48ed91ff178e2b7447b89dd02b609049278c2b243e483c8ef91b9227e32dc6f38bad19a244cc5858e8f21563a345bd8ebf237244fc90f91331d1e47fc5e38bdb11ee0afc12086e5081e483c65b86230a3226147f991f90eae442c6888d591aaa45d48e1904109fe273c7738d1f1f253afe75f800b0eae2acc79b908d1d6633347498fdd19a602b47b68ddd1d323e544ee924f1856487c65b88990e0241047f989f916a22c4c8f64f959cba2cf47ca91db17b647fc8dc913f1d86487c7888f8f23c62d4c6e0890f1ce6015c6dd4f95a08234e47304ebf96f6476c5e3924f18563afc9278c2b1862487c9078bad1afa3bdc79e8f15170e3a643808c89191647e47f94ebf9cba2cf47408dcf1d7d33466fc91ff178e2f6c56e89dd0482493c615921f241e32dc6f38cd1175a2e846fb90b71d1a3e54921800b0eae3cdc8478fdd19a602b47b682d5246a39dc7c790411a9e2c246de810f1a8649426eecc37186610cc63b886a9d7f3e045b28f7e9d03493c9078ef7218e35a46b585451d3210cc63b8e80a36334e459e846521a147e6587924f1856483c65b91f916f6476c6158d55195e46c46e78ebea3f341044fc8b1323f248be72292499aee49227c7cbc717b6487c9078d550696) (ReplayFast.packedGroup 6 0x3bd28d6c7671c1a45d480d4fd18b523ca47f18dbd16463c046da8f6aa3c3307432685a91a0e2b2c75d8af31a264ad48f08fcb1fa2412c2d68d97164a2c8c8108d03235a194c7a392791fc63b447778d19076209e483c8e4916520992965cfbd25933f0c3198e9ea2232cec8b852a9967634e46838af30b524aa469c878320ea2d32954cfcb25522c8c68186531fc544866be8b491b1230746ae8ce51cea32f42c1800d077a412c679852f1da2356489087670762383488890012036365481c52c782fa443a962cacb1d76490a961ca671ded4b065a28b4b15e6344c55685ad213a40a295fcd9f0fda4af67bb92bb933e45e2665caf314ee332c95cc2df208945c669c8af31a262d2c5a2917105be3af68148ebd1cc14ade11085291842019c22a8d832392193470c8c11076239248338c990c594ad6578827f16414ace18e8d5518564abc9584eff9af63bfa958cd7f1e294abe5e5800b0eae3cdc885862319a545365c2914c976f2edc73e523f93de48fa91acc71246a2c1277fc6fd1cf937666ec8b851dfd4ab65dc89f6a0bf2ae46fa875f20be4aae7e18bd31f794aa659d8fd0a54f39241d852a5984e05146be8f149fbf35f47204dff9bfe3f7a951cd7122154a7694e8feea543178c65d529f9b1235545e59256a53b3c24864529b98e212347ae5299a3b63c32729d0571dfa394a8b0c105011e458294bd0ab13e638c294acc051812362c8a9cc77206d48ae4148d89180a31346038c09189231dc7d7903704d226343b387bd24553ebe6c48c05181231dc5669095196644028d0c83b234148962d28d891ab249dc91290fd159a1e248348c911f5d3a9e6038eb324fa3a9a666cab319f233347da8d6122a54a4e74f8fbaa5232f2c414923e98c314a46608f051c9948fe6aa923f21f138e658b8ce91ce9455e8ab8ad31c7143be82d8efd15b23f2463090eea4f7308493d528f97b22f5c8ab8cb49da3193493e4f018a5e3c047689136a51b35f460f8bdf17ba06348ab8f3d196a002c3268eb324f9447688e8de6a517084c2ed9066a4cf2c5c6748e74a00f2024378872324ce401a92ccbc90a321c0492c8edaa51334bc1d28fe29d4f301c5cf8eb3211e3544894527d9afa49f2799c1451e65400e3ea8f929bb332ac2ab83fb1d0637648018c7b18fe2e2c75352879526390473390b89dff155c77f52858c424882941c8e3138e3e2a879cc2121e54a06414847d249549f693e9128a4ff2bec93ec3131881492e6698f1f24962ae2758c5191d6147365e58d89180a31446048d5913de47347e08acd1e2a4062879c0cf20fd3ac66be87011e3d41fe6058c07173e09e46bb9249156641fc6668e539ca63ac405f90f2a30b10048c2527b84b635f47a64c538c9a35745e48c210a32187476d8ab90022078c7068e191caa35948ba8c52a2e334e4683904502ae3982629c1a5004e314a799cd7d1e65436682590d90a5e45c489452799a5e15f47f15277979635644f7910aa35734d48d551ad9a6a46b4865527582b643428d5c171021e432c8d59172a4e30a7c9388fd8a4e72f2419b866919a549c679b8d7f24df002c79e526d9bae008c78c526b9bce3fe473b8b0b215949a628c8cd2a4cf317c7124bb592aa0b245da526598ea1a447b052638b762eec7d34afda08640fc56b8ebb1ff237dc4278ce115fa2c6474691ef1bc533866738de3208245248584ce79ff237dc585913aa3fb2ec47da51d79bc630146288c091afe30c46a78d5517961b6c8e68f15159a40647e0804f20e12b365e5843318ee495e60d90faa39b2f2c6028c091862002c3ab9095009e442a8a9c6fd22a52c066878b00a4c3307c6bf82790dfa3cf47828e7c9dcf347c7735073a23245e28f2c6db1796355460f8d7f186235743268b510ece3834759917522162acc2198f15202d47fe10a86171ff63fd485791491d76338c78691fe95f3450c764913315f2451a886cd1722192c166388b04a40f2d5c90b4e07979628ac41489691c0d2c46096827d15b146fe7c78c3c9a873fe46fb8cc516163a32584ce272159353e7fc8df7109e3be291ad0370bc5490e58591669b7730f45a9cc1d1f1f25fc8f6c64d198d2d464bf8cc69f2b339465e8de10ece3acc81a8a2b1aaa2f2c41490f6987b3fe473b8c3c9d270eac80e517598d6319481b4eefa166389c61ecb0b1e0d2c7653c8e7896030eac822515386ee3ac2773c68b1dcd30fe5cf897f187d3d2e43a8969129e33946f08cb9196a2bb4294816d1c9a22940c38e3b19f23a248178df50a2a46147dc8fb119e613b42588d0f19a2406c5ab900099a3056c80e90d11b5637147d551dfa2f244645a28b491a021b7c68791df20553ad64bf8eb4a4832d145a48d131a1e40aa75acc1d0a52193475a8e4ca3f7343c8fd4fb99f6e0c5c7dc4f65849a3d9257fc1a11bb547ee1d5904502ae3982702d0b11bc644ea7fbccc51fee42d47188de2a4b7360c92d51b1a1961dac86651c98f4630846c18f4ca3a70cc484f8e60a2f34284764862922f22d5c77a5217a2322e4c7ff90011dca42928efd0a11d9218a45c78b891a8e352c89791791de92d663b58b58a2af455c71c4cd784421e8c66b8cfb1fb142665ea8b03215d453e5818ad71d762c4c66c8b1b197a37848b38b9f229e32d266cd15719b13afe219910aa373487c6cf91b9227e3afc6ce90992376)) (q (ReplayFast.packedGroup 6 0x10cc8008e8e9a4b3d1c9488ce71bc232f47839157196a2b2c75d884d1842350c6c48bc919ca48fc61e825b20423d347ec8d690ebe46cc21990689f5321346108bc91aba096c32682650a76392481b875f130a3b6a714cd351672433a91fcb3922e1498e5e4833710523f7455c81e3221638046b48ef70a7a40f2800c17d0de2486c7ee9103157232cc885529199ce378465e8f0722ae32d45658ebb109a30846a18d891792033c7a39291204230f459c9170a5232b2c6738ebb1a86033c7a3847d1b3e3c1c58b8de1197a455c65a8b9119ce4a4461e911922f240045a091fb240d40866338c6b1aba19348ba853b087d40065a58b47209e481c8fdc64d04b621346108bc90de238bc70b8ebd0ebe39541468f0ea5232ce48b85177a2ee4282580cb7b0c963e0284fcd3321960cc484f8e609e2f35f478b4ebd9c1a00445d8c84d1db548ce6228e689e43065c6bc927e99cf2c0c6734f5582da21d472650259a162bd48128f7714ee41144198f54a04b342c57a81ed155a4092673cce71ffa38e47a95299a5322a7a592caf3158a3f2c7bb8121155a438c826901e964316a469f8b3f16423f2c2d68b2524c23c82830cd391cc1339e6f08cbd1e0e455c65c8ac719b2339c7838de1197a455c65c8acb1d76350c5e58d55162e32d467292bd2096418413f8d43162e39d46ce8af31b5235fc36d8c1f23ca30f459d92330dfa2ec47778d2d1d7a370c58092909d7b2cec7a286db179635545c88af31a262d2c5a291191d7a45e45bd91fb240e33cc4f7927721fa1d5c8008caea4672cec6a186db1afe36a413f8bcb1aaa367457992331b8620a487c8cf916023ed2919cb3b1e8a307c6a186db1796355458b8b9115e6344c5a58b45223245e48fd8cf313de49dc87e8757249232bc7778d2d1d7a2dec8009206a0c33d1c8908a2b10523e5487e90f71f82418472b85151b76350c4148b3f04fe2c5c5c88af31a663d147ea8cbf166e2dec5a3921723a6433461188871b9e48ca839cd9f1b2e3daa773c02720293c5e79e800b15663acc78b8e41004e422a7eacb3f256a1e0c83a8e64a2432c5c5c89121167e160c13f8af31eee1e0c53b9077208a34745a390ca960308a46798b0114ee178495a8fd51eed40060be900120d13d162c18af316fa3d128fdc58315e6343c2d984ff1a063b9c8fd52bd9bc232f4783915719722b2c75d8d43179635546728b171cea32d40b692bd1ad6349c6c18d7f187a3d1c59d90731b3e4082839d23b19e64b1c0ab90d11b8a41cc414896910ea43e467c8e9d24c541ce58b8b91204214cc83952bd9bc232f47839157196a05b465c8acb1d76350c58b8b9119ca4af491f8f4722424082931d2631c9948ee5e58d5513de48ec7145021967e34fc5798d13204234fc5798d130f0629dc83b8b4b1d420b7c8228d1d168e432a810cf77155a16b49308b47219634747d49020a4c30cc45a58b32a47f350c0b68daf162e39d436d923f258e055c6a186db02da35548f29261187a3bbc6968b4ca47f2f2c91f52c795e600346879044a24314cc839504f9a7e2bcc6898b7b10823a8428990d2a57b28ac95e51538ece454c8d652bd90ea4a428c4cd9f23124af291fccf31a0248fa6d9c6db1afe2f2c2c1800d209633cc680816d247d3c1e10a86171ff63c349218a9f1d7647fc56b4ce7958e2b2c75d8ce7258a33645658ebb1ff23c1c8888e77183a378465e92c522ae32d46728b171cea2e446838af31a262b146a18d8917962d245a28b89223244546d98b2f167e2d0c7a38d7d209e2f2c6c48c1d1aba339473a8b910b0600341de9121209633cc90b8bed1da231c48d687671b2a4b1a827d021203e42746819045209a413c52f80150ca60d8c8f0904b04fe437c6cf898322f234947068ab32586481a692ce411b8a3e1c2e88441107634945ab90c09b67341c88a9119168a2d2c5858bcb183a2e445798d1315962b149608f771ece367c31089831e8e45e489088292042407c83c904d16f62df487192171b66221c533921b1be62a7487252798b06340a86fc27f1afa2e245858f6921c6436c4fc883b22f2437c67987ed0a6a49dc27b87671ee6371472050db9d823e147c9824d1a5e436a8f0cc1d1aba3b443b38e671c1a45d418d9207160a05f480d51159796362460e8d5d19ca39d45c88af31596378453b8ccb208a2cfc5a18dab0b0600341de8f47209633cc90b8d7d0a5e3b444f78c7102b21d9c88a902d1c1645d46d8886a9e0f2b2c75d91111bc232f49629157196a2c5c5c88fff19ca39d46838af315923b243148f071fee30f42d48d89179635743268c1d23c235745e58d891cea341c5798a7700ca411484d8dab0b06003493c904b19e63bbc29789ef1ab235e457d8767205e37d48ba903d1b2a4b2a8f0d1e1165e2cfc5a18f471afa414460e8d5d1796362473a8ac91b562ab42c1800d1ed2412c67984e51da227bc6ac8ad10ece399c706854f205e37d48ba848b20363c046ca92c8a0a3407c84e8d0320fa414452f80150ca649e47778279164609e46be8c1d1aba2f2c6c48fff0aae3b443b38e671c1a45d42458ab3207a43240be862f16b63f4469e8f191dca4292591d04b04fe3da46cb84e516462b445aa8fe31d8214d468f89f91076437c5ca8b85195a46b47208dc51ede4b348488eed13ee429433a8ee4a59b002c7379017188a) (ReplayFast.packedGroup 6 0x36745658ebb17aa3fdc713911923b63c3454f9099229e499c7a98b1717223fe46fb8af3158a2c6c80f852922322e4c5c78bd51fee11545c88fff1ea62bcc58d8be11afe30fc2f28cc1031a307c73b800b0eae2acc7718cd1212240bc6fa8cf92006429480c8ec31e923a1471f8cc1156633e42f28d7f17c205b477d8c6119e636f436f8a6b258e3b2c73987911a76351c10791e09c7f3aa413f85831e8a3d9c71f8d930ba63afc963904519e6344434e807d1f862f4c7da501f9e8e407c5ee915722322c5c7fc8db322322d2c5a38bd51fee2f7c5ee9157196a2e446fb8af315922c6c6cf894f22f2267c8279207176a39dc6689188a03f3aa413f8583197e2dec9038c2320ee438c73b8d8322fa46046658d1121663d9c822901f1a5641245b58ebe9c4b39dc61f8f46a1c709fc5798ac519a239942e98f6712ce41d4826805d21c541de5a38b9115e6367c83b91889b672f7c65a852917aa3fdc7138b1717223fe458d8db317be32d40b68529168e2e446688d331c4a14cc8bc8f4b1eaa373c4528187219a3a248178df50a2646149638cf29c4b2d145a38af31a263ddc86585ad24c136ce73b8d83183a45f475a8ccb1a2221d4592853322f13afe56283631196438e72f90e2a3c303347c6528b9ff62b2c75d8bd51fee44645ef8bdd258a455c65a845523b63c3454f9099229e499c7a98b1717223fe45f08ce125822cd459d8b3f168639dc7a392070c9a35f40c6928b1862193493e91e1076230447248264a5173aa486d8f3d00162acc75990911882498c1c2828d2115436e6838af30b0641144658a7706c649e43298611158a2c6c6cf887122f2267c4fc90db21c63daa960cd0715963aec5ef8bdd22ae32d422a92671ea62c5c5c88ff915e62b1c5f08bb922e24b046cf89830c4239dc8bc8f470c9a30746be818d251a3cf4754800b074e160c759928b208a310473983631b8a0f347c352c596064b12780ca4b0f262bcc5658d9f0bca3ddc7a3839f1fc2432a77acb890c5242849198ef522f23a148998dd71e7e3a3a663cd072039332e4bf8d9d158a1c646658d111a3a39f44528eb3198e36840cb9049216533463c18ccb20ea347473050778f06332c83b8cd0976b30a46c18c71168e05642dc8e410ece399c245831b176a32ec7ae8cf31b9e319c27f90d320ee3c0435b8dbd1ef12ee65658ebb15e640946708d0719964b047bb4ffb9ff63c1e71c8f531ffa378465e8b0319723c1c8ab524b95e6492a91fcb7d204d3a466e28f5e9ff7499c7fd523ba4ee061c0b6923b1ad63bea948c5192521473e54989ad20753fee7a98ffd16062b2c75d8de1197a4b148ab8cb51a861b942078e6d1ce2185c7fd8f0d153e33948e78afd1aaa3a445e387a3063a30844268fd923661d7c0088f370866392482c8cf91dfe48fc6aa8bb8a47f431480190169d233d4c7fe8b0315963aec6a186e5081e39b473886171ff63c3454f91cf15fa35546c48de1197a4b148ab8cb519ca2b1c7488cd9179648fc75f8d43162e3394579815b1b66479461e8b3b203a34747304ebf9e8e454c61e8d5d183a19345a887671d7e46b28a9c15b1cc948fe5818acb1d76350c5e58d891bc232f49629157196a33945798d131d22292c6cf86db1e8e34fc59f923f187a357460e864d16a2454c594902705be3c82925c27f1eed3c86525901d168e334668e90caa47f34cc5a390caa39f3d4c7fe8b0315963aec58b8b911bc232f49629157196a350c5798ac71d2209047648d072416412c8e78cd9178e187428c8c21109a3b6c3af8ab90022392482c90631c1a48fc067927723f233ca91fcf471a6a48fc7a98ffd15963d1c28c8b03258a3aec6108de1197a455c65a861d1a862f1c4268edb00223a747068ab91b12367c6688c3d0c9a408472a81a5004e40ea91fd277247e33cc61e864d1e42395492590c50b720694013882913ee39a47128171021e2c446cd8f9099a334d46838241167245cc6de8cd0a39f341c7a98ffd1bc232f458192c522ae32d45658ebb1a862bcc3c991cf19e640745f69111155a49dc61e8767183a3b447a38621167e3dda5f6cd0715e640746d58b0315963aec6a18d591b12378465e92c522ae32d467287931b3e2fb45f59111155a30f47bb8d5d183a2cfc7a38ed10ece46b48178df51b2a4aaa748ce911606339a748ce391ea63ff45818de1197a3c1c681d1571971447e610825b0c9a35f488f4ce799ce3ff49338f52a37b2dec3e491bc9a4b455c65a52919db63b9e0088dfd1c1a39540d28ee6a4f3341c579927899cf339c6f08cbd1e0e455c65a92911a4a1e8c5e48acb1d7633946a18d55184221348d98fd908661d7c0088e4920b233e477f8bb9218a41a4801cc6b18ce025a5dcce491afe39f45dc906924c731ac633843e9a4b2b2c75d831d1a854a46372840f1cda2b2c73886171ff63c3454f8afd19ce378465e8f0722ae32d475d8ce51d924a446928b5b179249ec61e884d1842350c6c48b171cea2e448b88b3d24c62f2493d8c3d1a7221346108d0717222bcc80180b9240e1bc47ee8ab903c649dc7008cf32492003427f92c71dde340c3ea89d70d163f1c7488ab1169d400e5e4927b187a34e44268c211a0e2e4490386f11fba2ae493b8cf3021e4b1c8015263a4c648cc19b88291fba2ae49519174a4c7498c5e48cab22ee42846568e8518ee))))) (q (q (q (ReplayFast.packedGroup 6 0x455c65a8acb109a308412d864d25223aa493d8f470aae2c5c5c88d0724f2194c198868b20ba3d347ec8d691b0a2ae488592771b7e20a46798adb10763c648bb9172a13b2bf474dc31d239145de0b89176a0bb34d46558d9f08fa45cc4fc905d22ee3a6c8fd8e8ea4f72f1c067927a976715140678c21109a2f1c6ac89ef24ee46cc29d8757176627dc64790c6a4773fec7a98ffd1e0e4b14563911519b22b2c75d8c211bc232f48ab8cb5109a2c0c6a18bc7253231fc30e85191db62ae400881e31bfa33e474e923b1ff63d4c7fe8f07258a2b1c88a8cd915963aec6f08cbd22ae32d45818d431a724274610861d109a2f1c28c8edb03c638040088e9d0ebe392455c80cf0a8a3c5493b90c71ad233cc647910b258e27dc1a781571b422ef474890eaa13b3d1c59c9170a4772bf46aa831d2566442c91d8f47069e33cc59c8d33258e055c8688dc51ebe2eec1828e7d202a35ac93251159e0e3d4c88a8ea90b063ff46f08cbd1ff64b148ab8cb516062b2c75d8d4315e64a6484e8afd224247e467992b51e8e2cfc7908d9f24ee1d9c8a98dbaa2433c1c7fd8f531ffa2c0c5658ebb1a864a6484e8afd1aaa2f2c88a8ea91bc232f49629157196a4ad47a39121145638d47ca88291f820c6c79191bf167e09fc58b8b9115e63d147ea8cbf16f6485a95acd4304fe2bcc64086db23ca307c61e92b116761d5c93b8cf31a1e4b1c53b92b51d7e3d9a84ecf071ea6445475485831ffa378465e8ffb258a455c65a8acb1d762bcc5818ceb1a0e472c93c9045213a0d8c53b88cb14be444461e92bd0c9a0f14329861104fe2c5c5c88d430a8a307c6be911920e6367c95f8b2f21bd41ce79e800b0eae3acc93b8c4119e6371441d8f86a57b3d1c59f862118f94456783911523f233cc3c98f531ffa378465e92c522ae32d45818acb1d76350c5799299257a44543c98f531ffa378465e8ffb1e0e4b148ab8cb515963aec5798d1318fe331c16f8aad16962d148138b3516762cfc61e8f470a8a38e48398f16a57b2bf491d8d9f0db63d1c59f8f21155a3dda88acf531ffa2c0c94c9115257a2bf288acf531ffa44645858f071a0e3fec5658ebb162e2e446f08cbd258a455c65a8b031a862bcc8888c3d222a2ccc60e8c7f0a8a38e478b8d971b3e1fb495d8f6a96673d1c59f8b329c73307432685451da235f41d88e0d1c922acc4fb8c8f21913fee7fd8ffd1c723d4a7fdcffb17ba2f7c9458cb922ae476c7868a9f21322b5c75d92439606490a5c6cc771afe14f42588caf0eae2acc8878cf924c332cc73e528b9ff64a2c7fe8f5317c22c5c73a50758f0641d47304dad8b0609fc22a85290c9a25fc60e8b5107622b646d68af320f241f47bb84091b3e3e146de8eb4a053364c85d507995e6344c83c52b99a7e2bcc6898d07166641e63c18a7716964ae483c4c5388723ef2845c99f0a663dda599cd070c422c9275fc58315e641142e98ebea0f7221c65d528b96064a2a919cdc51ea145de91991769e6708846b38d712255447e0c68145223d41769198e8521414a2e7fd8bdf17ba4b148ab8cb5251613345658ebb162e2e447fc91db1e1a2a7c5ea8ff71792308482e8f3318422f245658ebb099a2c5c5c88be116722cf47a3818d028a41ec5998c2117922d145a48b1724ce2bcc6898d071a72482c81591f9203a412c6948cf31b561874934875f03c6392470090031e7a35a482f869d19092cce5998ce0a0f705140c68c2117922f8490386f11fba1d7c55c81e31c92380480191f719513cce73b864d04b646ac7998ce11e8e2d0483d920b2096146492c8edb1aca00448108e0d1caa0694013908aa0f7096c3268c21240e385c3af8e4924c647ea82ed28b1ff64b145658ebb18422f245ef8bdd22ae32d426692671ea62c5c5c891db1e1a2a7c82e864d04b63ccc7a391ab19c241ec629920b1d5141ee88c825b1aba30845e48b45169613345798d131a0e314c754858320f642747ec8f4d20522ae46b28b7b22ea47ec903505d98422f245658ebb17aa3fdc5a28b4b168e13346cc8b171ff22bcc6898b1b17be2f8473b917119c208843d18cd71fb21d7c55c801103c641748428e011c6e33047a38d3324c22cdc5bd82df171a34cc3d18b47172244649038b61213e474c3788e0b184236646e7876b23163d5c7f791791d56319c62c8db11c1e40f28e9d1d32199427e5a3909ea4c3498483c90cb219a13cc5ac4b338f4649c28d5c221239141ee69a8d0717122d145a58b49168e2bcc6898d9f09f648848bc83310a2621f483d91ab1666411c84d8b7d199e2e02945cb032516203c7fd8bdf17ba4b148ab8cb515963aec22a91db1e1a2a7c84c914f162e2e449338ff915e62b1c5ea8be11d923fdc5c78ddb158a2cd459d8b3f168639dc7a3864d187e0634670920b198e412c1de87ff155a14bc946927d17e221c41d890d91dea392456c89f71b5a21746e38e73121e3d8a562cacb1d762f547fb8b4516962d1c5ef8bdd258a455c65a8ff923b63c3454f8af31a26409c16f8cc719c22b145a28b4b15e6344c81382df187e2e3473b4ac59e8e2b140ad8e64958b39dc2948af31e024074688917ca5172c0c945517796b645da945cffb258a2b2c75d8bdf17ba455c65a91db1e1a2a7c84c914f1ff22f547fb928b158a2cec59f8e24958b3fec5ef8bdd258a455c65a928b0a52) (q (ReplayFast.packedGroup 6 0x2e448a18de319c630146048bdb163239d47a98ffd1d762c4c58791490f0a445c5e58c1f1cca2c8459d8b4324d635f48b6903718e244cc7474b2182b61e4c60f8af11bc6379c59090ad1c4e2d2c5a28d211b3e4ab483f926b216634e47804e65a2d2378a780c8d7219d3486120879315e23f2c7bb8adf0b5a409c92f8d211fc52c862d482171f95472e8e58ffd24ce3d4a8e5d1cb15e6344c7838b9122862e945cf8cb51bc6338c5d48c071812339475d8e751ff237dc4278a9f16422f5484c8cc31d5e3c045799143181630146288c07181230c46bf8e650f2647e46798d572266063460f8cc100161d5c848903904ca1ec46ca8d970c8a40f456882a902423a3c5a18f669ccb45a46f14f019e8e34fc59f8b4716963b248b49133204e1e4c0ad8a4b23f22dec16f85ad1e02422c6798e8f203a3d9c8a38d571846221c7328d1d1b2e08a42d29025219a360c6e78fb10bfa14548488e3b1f9e0992757cff91bee213c54f8b0321612c867838ce31d763fe46fb884f153e472c5d28b9f196a2ea45908f0719c63aec7fc8df7109e2a7c57e8ce51cea3c1c6718ebb15e6344c5c88de3180a30246a78bb91e8e34fc59f8eaf0f2647e48458cf313de4a7c0ad8e64a53f49ac60e8b4b1d92409c8a38b37253d3abe8b48de29a0333cc8258d010592295c2dc81591d5d2ee660f91d69d8f360c763529f94564a7a8e5d1cb1ffa499c7a951cba3963c1c5d28b9f196a338c5d48ebb1ff237dc4278a9f1772426466190791e8e2f546ce8c1f031a42748128d7d1d4e49ba5dccf0719c63aec7fc8df7109e2a7c5d28b9f196a2ea45908f0719c6472c83c8f471e0e338c75d8ce51b3a378c6a78bcb255a49ac59d9170a55b31446be8c2522da4a54753901700163c528e5caf31e0e2e448a191cb255a3ff49338f52a55b367c6ce8f07174a2e7c65a8ce31752301c6048ebb1ff237dc4278a9f255a2f545fa8bf32132330c5dc92a920f22cd47a3902524fa0ec47248264a55b3c1c6718ebb1ff237dc4278a9f174a2e7c65a8ba9255a30c47838ce31d763fe46fb884f153e33946cf8d9d1bc62e945cf8cb5175230146038b0323fe353c6618bcb255249ac6be8c2524fe45b494a83b1235a41547249074a55b3d1c83c8b20a397412c8e58b5b22323b0a812cff91cee4ae65818ff69643330c58191fea0f334fc6838af31a262cfc83c8b21257141d62a28f34a553341c59d8d39255241d45924f07a4ce3c1a563cab91ba93fee4fc91729d6b307c9584f07a3b63d4c7fe8de1197a3c1c5ea8b1b1d6a3fec7a98ffd258a2b2c75d8ac7204a33646108bc9255a3d1c69f8f0700ce378465e9157196a115458b8af31a262c6c6758c81256e3fec7a98ffd258a2b2c75d8ac7204a33646108bc9255a3d1c7838de1197a455c65a8455162e2e445798c7918fe341c7548b3922e13aa694c825b0c9a4a447548583239649e483e86530c4a155c12d8c2117923ffc5c48b93223242947618f491d0a42847a68d8523f642a49038a1b16f62d043e49076a56f445429482210f464adc66b8fd925321d7c59c8e4920ce37043698a23193239cc568809713ee2ca46d0916f12ce055c8269053258e3a848708d010b5a06ec7b24eb59972455c75a8ebb15ae3c348824eb59606459a83bc1131efd42866cf84fb22e627e485050259ea63ff456592ad1e8e2cfc69f8ffb1e0e4b1475d80671bc232f48ab8cb508aa2c5c5c88af31a262c6c5ea90251fee389c95c91150a5241dc75a8b3f16363d4c8718b3f204a3d4c7fe8db32232056c73250e3a1c63aa275ad299183a25fc6c1864d23023ad4665917d15f642cc8458d11076234ac6d69067209613b48ef52ad9ff63d4c7fe92c515963aec60f8de1197a455c65a8f0708aa2c5c5c88af3158e4ab45818ffb1ea63ff49628acb1d76307c78380671bc232f48ab8cb508aa476c7868a9f17aa33ac7fb8e271dd63ff45ea8ff715963aec60f80671bc232f48ab8cb508aa2c5c5c88af31b3a427494c8d7d0c9a38e475491cb22324b0486d8b431e2a481c00582a9212227da775d115187e330477592990016326459d909113ee36841bb90b31a5a41244b390cea55b33645e48145223e4a646488fd91fba1e8c30e86f1222a3aa48e59171167a481a648c145183e019c22a875f03c639247008ca91922323c9569066a13b2cec8b8507796962d1c8128d3f15963aec7fc8df715e6344c58d907722323c048135025886e409294ccff91cee460a88ad1db1e1a2a7c5818ce09d372f1c74d4eff99f23bfa783cf071ff63d4c7fe8b0315963aec6a192c5158e445466c8bc71bc232f48ab8cb5162e2bcc94c8c7f213a47e46798d5913de213461091b315fa472c825861d247630f43269290a3672f1c3d1831d236542767838ffb1ea63ff45818acb1d76350c9628ac7222a33645e38de1197a455c65a929918fe3b2484e8ffb1ea63ff478392c5158e445466c8acb1d7630846f08cbd22ae32d44268b031a862f1c94c905d1e0e3d4c91d8ea90b063fec7fe92c5158e445466c8acb1d76378465e9157196a2c0c6a18af31a0e49e469c90450ca605040ab836317662ce47304bb39a723d4c7fe8f47176633cc41d8f291f263f4c22c85d31bf1417657e87a31aaa0c7495991b31e8e27bc59c8d3319e64b1c0ab8e60a13b30f484e8f53178e3ff46f08cbd258a) (ReplayFast.packedGroup 6 0x9046138c07019e35f4758904b24161e148e68de31bce34bc8798b08a39b47348798cf316120e948d04d959e8e3b245ad8ec31b2a34d45e38d891496309c6028c0718121c0428c9281228e05c45a390d71b9e48d457c4d95a096482c3c28d95178e27e48a3847d066e48926cacb47226636546cf8171228e20a47d78b411d1e31c4716909520e243dc18d8d691e4648ac8344faf905209045258bdb1b122c3c589920b0f0a2d1c8998d951b3e2e3c5c48d35219a373c7d78dd71bb64a0c6b48d851f8244bc18d81131e463a3a941d13316922d1c6f18de7161e2c4c905878511ee03b43798241180a301c60492831ca62c241d282051f3d4a0e4148d890762087c87e8e2d18823c8c6888b371b8a3a3c7e387c91cc62b9c9414e539816301c5cf871b1ca536566f18de7181630146288c0718122e7c8b98ec12442344468483a5168233cc5848e8f1af231c471690951ca6404438d8d9520d132267838b9122862d6c88c8ec2a44b370c5ed8c0518a230246de883b244a33ca940cbc7184e4a025f2cba51e0e378c6718c0518a2301c6048be517c22f5473a8f531ffa3aec75790251a7232240ad8c8f1e8e2ce47304c8f8d7630845e48c31031a323c13289851c9238b2644cf0717ca338c5f08e751ea63ff475d91691bc5323e35d818d028a30ac6188be11fba1d7c55c81e31c9240dc700862d1952323c644903c97cb49ac7838be51752412c88b8df7109e2a7c5d28f0719c62f6c73a8f531ffa3aec57e8d392556378c6f38b0f162641fc0ad920b0f0a43cc58488d70ba6469283fd1691bc54aae7a38b392556056c73052aba2d2378a5f2cd4f1ffa499c7a9526ba22e3c1c6f18ce31cee49ac5f28bf71d75353e6718ebb1a9d472e6e78cba97532ea47fe92671ea52ea688b8df7109e2a7c5c88f071bc6338c6728ebb15fa39d49358ba91a722e947838ce31d76353c5e38de31bce2c3c5898b0319ca450c0678c2b239609040ad8519255641fc6798d0923f21e147648b5b16120e949448fc70172451c4148d391e020e9459e8fc71b7a2cac91351cb9e0e338c75d91691bc52ea67a38de324d62ce469c8ba902b639825d4d1691bc52c268598b0b16114aae6ac89ef239a0b2487c8d6b21023adc9554ba5962e3c1c5d28b9f196a378c6718ba91722450c8e591171bee213c54f91ff17c22f5473a8f531ffa3aec84c8b1319862bc4587878516423fdc59091cb1e0e338c8ff8be11cea3d4c7fe8ebb16262f545878785174a2e7c65a8ba9222e37dc4278a9f2132330c80591ff1e0e2f8473a8f531ffa338c75d8de30f2645a2805d00b166a2cec5a190251afe17946188af117c239d45c891431bc630146038c09031a330476491692266002c77180ed101e3a3c75990910a2a31c493f8c410f62099484a904b1b8a024421d8dc70cea365c60083f304fe2b447f58f6b12e6451c7c1830d1f15402e7838be11cea301c6048af1031a330460f800b212209946cb864520163d9a7fbcf47167e3fdc6f1879322d13fde8458ff717263b248b491331d86451c7638b47169642b46cf8a4b0de62e3c5c48b49167e2bc45bd819324be3d9c8668d9715c2250c56f8dcf02262b447cf912f115e04ec85983251f6e224c1b58fcd0a293b1e7478c711d8e056c3a2916e9d8f40947638887184631446038c091b2e250c5688675087e14ec724821f1c363c8c81e4ec79ece09fc090904b1d8e2b427fbcaf1167e422c6ce8b911bc631446038e271fee446c70f8fcb1b6a09fc09081931b2e2b848258ad124aa056c686916f19e640941648d83183a340452b927f194a36e48e29146a0c32cec8305255a286301c6048cab1bb23a3c5ad914718e2308c33a8ec324aa10fc71e918a9e0334b47804b219e0e338c8ff8be11cea3d4c7fe8ebb17aa2e945cf8cb51752445c6fb884f153e42646618de31d5e2c847838de323fe2f546718be11cea3d4c7fe8ebb1d5e472c5898b0f0f0a2e945cf8cb51752445c6fb884f153e42646618b91228639945dc8c7d166a2cec5a190251d4e35f48b6800b17c231440c69133219247dc7474c7d82b62bc47838ce317c239d47a98ffd1d762f545c8914318fa367c4c1818d16962d147649133228e4a9c60f8c071812365c570826523b2392481283a71afa3cf2953cf671b6a09fc0c985ad20963a3c8138c7114ce2c9c70e902498fb056c5788bd5180e30247e58c7d1b2e2b8482591d9204a309493e818d254d2ee68b48de296433d1c3108b47169642b48b452a7a54e09928fbc09b23ed45267138ff69ccb378c3c991689a9f353c6f151ff9e0e445c6fb884f23fe3be46f151ffa22e37dc4278a9f23962e447838ba5173e32d46718ba917b62c6473a8f531ffa3aec8ff8b13161e330c3c28af11cca1e4c0ad91491aaa2c845ed8bb896433d1c59f908b17962d1c5a58ec9228e28ac414910b21fa01b429d8b211bc636245ed8c0518a2301c6048d9715c245bc9358c1d159a3cd421f8c9b20d12c867b3827f1642412a8a4ce6514963c1c5d28b9f196a2ea488b8df7109e2a7c58c8bdb1cea3d4c7fe91ff1986338c57e91491e8e34d459f8621168e432a856cb3f14961e4c5788f77219616b492f4b21949616b4703925f1b9e4332732cf0717b639d47a98ffd19c63aec8b48de2a22f3c1c6718ff91d763ff47a98ce91ce9452661891cb1e0e))) (q (q (ReplayFast.packedGroup 6 0x2c0c8585155956a45528ebcb3f15da1e4c6638aad1eed338e4dc8ce299cb1a4485d51a79962469a5fcc61307c63e2a943cd851b1e4a1a92dcaed06e63dda83dcc7120f5333e69e8983199d378e13c90c89c4f351418383bd22113f860ad8fe11699353e57991b51a463d4a7d3cfa71f354ac68748b711e554a566c78c6d1cb132e66618cb897ff2ddc87550259a0e4072604c1b51ded2de618c8f3a9a97352c5bc88ed025e4422603cd831b6d4816687800d1a8e24849024e438c3a390a602c7011b6d2e967ee8baf19a53ac659e90d09ea7071c67b4e7598560a7c3d18fda97c315846c38f9aa4cf1afc3888c8c99c736043858ef695a731bc7f74e959b1e1dd48d387651f35466e60f919a9593420475b8e9f1c2133666778cd8a38346e48e88bd523813bc6767915916062b5c75d8d42970f487c6cf8bad184a35f46188bd523721c045e38cd303c6380478a8ef7170e3cf2742cc251afa442c3ab8f14a27f0fec3148b57172244fc8b48e85188a391a742cb91227e45a47428ef09e1b2a7c767cecf23b63c325c8cb1717212bae5759168959f2b3c5648a7915a63a52767cec91d9d31467678c511d053b3e5d68ecf22d144666f08cbd1a053e9e85d858aa38f476c78691c6a2cf2c0c585916716ba39c478d4fad9f5a25c47d3517ba23245ea783cff916ba3aea8b4cb1722d23c1c671926717c239d47a98ffd1d763ac45d2822117aa30146038c09179240946bf8c2b18622f241108c0518a230245ff92950eae33025ffcbff2562002c84a89851e2140967a3902502b6353a57acaf51a1646d295cc4ed1f7142ce8598e27257145a67838ce324ce2f8473a8f531ffa3aec8b48de2a04b40946138d831e62226492d8f1f0ece3acc5fc8985206e22946b68e7ca4cf3c1c67192671d763ff47a98ce91ce935265bf8d489a9f34cc59c8e60a4cf3c1c9338f531ffa353c7838eb1174a499c7a98ffd19ca338c60391d71e8e3cb49358b391a66412c0ad8e60a09745a46f14f2d863a3cb28ebcc2b23ad3ac6758904b1e0e445c5ea8ce317c239d47a98ffd1d762c3c6f18eaf16262e945f28c271722450c6038c0917263d1c5fb8d051af236147648b5b1d8645a4905878522e605c48a38b89171e375c6ed86bb00ce3ce47be5173848245cc2208b891dad34165fb911717c239d47a98ffd1e0e338c5d28be51d76378c5ea8eaf1d622e4c7a3904b161e2c4c6138b912286301c7648b5b1d86341407688f724161e146268d9f02e2451c19b8b89171e44cc6eb8ddb09da3d6c19b8b7b16821f245288f7f1b9e48a42fe8f370d763df2914cfeb1f6e16946de922919e53d6e7478c7113f63d6c733831b1e453d6e6208f5b1b8a3b5c2208dfd15a228344008f431ef931367838be1161e2c4c825920b0f0a27740768241174a309c5c88c51180e31343788c8918e211644fc8ec51d8237145738c411f0a399c419831b23963de2644d14719120c6c7919018989b2f8473a8f531ffa3c1c6718ba51d762e4c7a3904b184e2e446268c51180e31246df8f071722450c7628a5122663a3a6dfd14709f60cdc6df8c41191214540c290191ba613b41748feb1f6e16946de90a719e534168b48de29e733ce41324f439e863fba6fec20712e63e2a644cdfd191136fe706801119131aec7becbc909f62bf619b8fdc97ef445c5f08e751ea63ff47838ce3174a2f9475d8de317aa3abc7588b931e8e2f248258b0f1626309c5c8929515721e245fb8d6b1af236147648afd0482277490587851efa3c1c88b8bd519c62f8473a8f531ffa3aec7588de31d5e2e945c88be517263d1c6138bc9252a3b2455c8d9f02e2451c19b86bb1fb93df67be8c89228e27e48b94f7d97924a542808ab9181230146c58c77212a3df427d83370d763f727becb5b18f2450c8a38f7d08b227e45d18f791b7e44028b9cec122e60e9468290b322912fde6138bc9252a1ef43c48767157230146048d8b18ee403c84a8bd5161e378c7578b13189a301c6248c411b8a3b2457e824101da482c3c28bf718ee362c6058c051b1a40446888d5b0d3a4404134914702e23fea5fbcdd31912451c0b88ec499131bc45e484fb096226347ee8c011fd53b1622c89f91d822b9c7c54afda2d2378a5c9cbc920962c3c5898be11cea309c5c88c05189a31446038c09189230c40a28d7d172603b490587851d922bf45ff92a500163b8c79b8eb32126425428a8c41130a31c40278dc51ba63f743568a0d18023fac5689147040e25cc4fc8f8a95fb35f494a8afd0eae05f477b4bff828a30c45e48be1207a464455c87571c5a3cf44c28bff1fb92e4e8b48de295fb35f46268c0718924a543b387570f7a310477b862f1ba53ac688b8be11cea2f945c88ba50e023c1c5ea8ce31ea63ff475d8de31d5e2f846139143180a31446038c0917923ac47a38d3517e62ae40089295207a38345cb927f1caa35946b48d6b1b0a37142dc903715fa1c1c02783b320be33cc5c48b9322663b0c747912f02263b1257ed1691bc52fce28c8bc924d22fcc76d4eb1979205147585117a22e37dc4278a9f1e0e378c57e8f071912378c88b8df7109e3be257ed1ef15fa2f6c5fb5297922e4a5a644cc89149609045d28be5184e3c1c5c8914319c630146288c0917b636245e38e751ea63ff475d8b13161e36546f18de7161e2c4c5ed8e75178e) (ReplayFast.packedGroup 6 0x2c546e28b03241e3fcc5ea921f1b3e32dc858862118e205641b58c2319ba32ec78490c2963f3f5c7648ee1249a494c57591d116762c7c8678d2724a646e495c8df722662e447478fd71d923b849268aeb23a22cec7828f011c8a2c7c8b78cdd0c822c546e2920f1fe6487c6cf8c351866430c0058e8902b23e8a90eccdd0c4242c258fcb151b8a4ae46fb8f051d9246ec3c9913317223a3c770924d24a62bac8e88b3b241e3fcc58f8c3518662b847b38db518e2308c90e4b15a57237dc7828ec91fae3b84926925315d6474459d874521d14ae68998b911d1e483c7648ee11fe6494c8dc921f1b3e3c7495c8b15228a33745338c2d195e3b8c76c4f059fae3b24770924d24a62bac8e88b3b17562e8458791bb1cf247e48e18e611d923b8492991b916062e44569920f1fe649345ad8bd5243e367c65b8d271a5a34e46998e4521623374449864112aa355c58390c31e0a3ed25c8cec91dc249349298aeb23a22cec5bd8193008246ec47b8e6317222dc48744b9182b646ea569cad302b646ea7ebc15b23752b4e7648ee1249a083c69d925315d6474459d90d09b5f46e45ea921f175638545d08dae9c4f064c7bf526ba43e367c62785151f6e3ec427684b1203136be04789831b5d49d68dc8bd5243e2eac70a8ba10a66097c6d74b1fa4a646e45ea921f175638545d08af1163e36be8578cc2a41f483c926925315d6474459d827f15e236bc93a8b13161e34748dd85d3236a1e4c0ad90e904722b847b3520f9d923b8258ad1b917aa487c65b8bad216e45947fa8b1520814ae68dc8bd5243e32dc5d690b722ca3fd421b91d09f730c947dc8bfd1c993b6628a8d7f243e367c627896910ea3b6495c4f1da3722f5490f8cb7175a42dc8b28ff51e3933868dc8bd5243e32dc85890431e3b1e9c8e852b9a5724062929d2531d923b82929d253249a3c742e985191fe53c763788f1d237636d46704f1da2663a3a929cbc924a63c74907924d167234cc9359275243e367c6178cd300223a7461a8c331ebe371459c8d332376056c87352759fe6174c93a91baa4a7494c8998e8ea4a73c74907924d1b52494a907cec91dc13c7678e920f24d63f6a907d20f19b92df65be8e269fb730bc7ed8e01243e367c6378dd49fb7487c6cf8bab174e078c6698fdb178e1aec8064c6f9c6e30c4617921f1b3e2eac6278ba70ebe2ae479b8fa11dee431c6b3818d0a8a40246428bc718de2b4c0cd90369f432eac6278ba7248a05f404d919120c93c7678e8fa124993c768998e8e9f4330847d0926b243e367c61a8c4b1866311c5e492691e3a004474e90851ebe14247eb4fa19f422e445bd8b3d1bb2056c87488f722c21f245b88e6297233b847f991bb0f92338659e815b21d223dc5bd8b711cc545869078ff2a4d730849354fa194a23fcc7648ee0a4d749ac9264f2f929a395c67f85fd1f423cba66fcd8d18de3962935d26b1d923b82907cec91dc149ae935834b1fe6483c8998cdf23753b3e7679160a35b33a48d651599d9e4562786cf0d19c138167868e049cd339a45c85251a3b649428e1cce9238547be76791ee9df33b3c77c4e8f9d1e44fa821cf0d20852f9e6748be6a01333a4804506599d24192855cecf215539768ed8e5c990b33a4642501799d2405a80dcce9203540666749018a0d333a4834503d99d240f2806cce9201942be78690ae9ce733a4739503599d240d25f1cce917c542c678690b09d873b0c89f4cdf99be174c90f8d9f02b643448748d3319ba32bc89f8ce90eae23dc90f8d9f17562e9c5e48b711e563a3c7938f112069337e89f8ce9243e367c5d58ba7167a2ce47478cdd195e1d5c7938cdf206946d657991b499bf487c6cf8bc91e21483e764920f24d60d2c770924d19ba3fcc6998b390ba643440ad91baa41f49ac1a5920f19bd2c1e89f8ec3160e3a3c9238ca2987734ec61d51f1a3e205f404d914ca41f476c6278e5d16b6483c74191f1248e32ac652520fa3b644fc5c88b5b1d8646ec1d9815b1cba373c6238ee11fe644cc2e9920f23b646ec47b8e5d1b9e46f2907ce8f14ce2c1c7348d3b0d5643ac5ba8f3aa4d749ac8dd815b249a2cf47308f0d196e34e49078bd51e59494e8dd815b19ba34cc929520f996e41045d691c69957483c6554b8597122e3c8974cab8e9232ac0ad8c3b19462e145c5912ea4a749340208eb0a4d749ac7648ee0a3eb32dc5d69243243e05c48ca526ba49a3b2489f921f1b3e32dc6f38bad186e30cc93590b7208234e45e491f5196e2eb493590b720822d6c90f8bd522ca023c4f9914524a633728fad1f51d1a2c640828917228a337441492011856486c6f9922724060a6c6de8e8f1c1e32ac74c8241193a3ca48ea90c6a49b476c72e8cdea4a744fc6158bc9243e367c35d922d031a3f7474781e31bf63804654526ba27e3c345c88ce916b637dc8998e8f185e3b0c90f8d9f196e313c6238bc924d6494c5ea8b030d7648b48588fdd1cd22ae40f181711c0238dc66e8f25031a40f40be8ca8a4a73b3c65b8ef9227e3b3c67491331d1e30bc8dd8241243e367c65b8b0b16262c3c92990ab2386410468491f9047249345c8921f188e491489a8cdd02e239a2926d24d017205c47e38cdd074a3c9c917504b99ba4a5e767921f252e32da935cf0d185e487c6cf8cb71a4e34ec69c8d3319ba2c1c77b8f271e5b)) (q (ReplayFast.packedGroup 6 0x2bac5878ec91fe647448a28533232a30c4660800b074e3e8484a8dc503f62e143558adca12b395c7598c71183a35747f68c41050e05cc84a4ead96b63b2475691451b92483c6258c4f186e30cc6238c1d186a488c789889924e61d7c55c80111e6e382c67c8e0d210a17f47078c071ba6345467a8fb89a2b3b2461a8ead228a3c4c9078c1d113249cc3af8d1517562e9c8324cf585d24642789cd15196e3be47648ee124463fcc5288ead228a30d419b8bc916f63c4c9078c1d1a2a32dc6278c37186633d435d8f7d0ebe2ae40f18e492322382c7008067254a33745a091bb16063e0407690b119b6449c60991c30b4a21aa911cec91d5a451461a83371792483c60e8d151dc23b0c90f8d9f196e1c049118dd124d21004281875f0022470c74e8ee91e06393c66e91bb16062e1408983b321ea42c2781cbab174e419261ad20f183a3b2475691451a2a3b84575921f196e30d461b91b923a23c0c7f9896916063db47648ee11d5a45147818ff312d246ec3c991b916062bac8e88af116863c4c9078c1d1a2a2c3c589921f196e2eac5d08e631b8a477485886211ece33744a18f3d1cf2002c8fc8d530802470a731cec91dc246ec47b8aeb23a22d0c5bd8f130e22398a7b6cf6d027619146768fe51b8a06448ee8ee321623cf43108cdca3bb483c6c191dc9e073b247708aeb23a229446768f6d23763b245288ee1161e2c4c5788b4316f63c4c5758bab17421e4c07688f71ece398c4a186d91cf2160c7b94ced9d923b8457591d1168646e45bd8f131d5a451468a8ec3243e367c65b8c35186e22bc09d86451fca06446768ee30bfa3cf466e91bb1606188447b90b11efe373c0898fb7064a2e1279ed20f183a487c6cf8d7d031a3cf27c0cec91d5a451419b8bc91dc23b0c8dd88f71cc63e0452883811fe62e142818dd09dd33b849078dc514a23ba47f94f139b6a483c60e8ec91d5a451468a8ee115d6487c6cf8cb7186a2eac61b8e151742064c3e4892f19863fcc7b680ad17923c4c3808f031ba21d7c0f18e031c023f9409d811d23de3b4c8254eada41e3b247708ead24ea33746128daf19c2370c5968ec91dc23ab493a8cdd1b5e33848dc8cc1001633b47718f1d243e2bac8e883691686483c6128b7b24a23b0c8dd88f7186a313c61b8e631efe371c6e791e30e223db43228fe71d9a188c4c28a2324724062596ca51165a295c7f94ead9a2a3b247708b13241e487c6cf8cb7184e192c7568d151d923b8465b925d163e192c5bd8b4110823dfc47b91ba963f337458f8ef89d5b3b3c8dd8b03161e494c07690b11afa38240058f37233a1c047f98a511d592c7e58f920ea4bb483c44c8d83184e3b846e28a5124ba3fca596d20f1afa34547648ee11b92487c6cf8bab174e37145288c071fe63acc596800b06461b7c6608eb51da6463c7bd4d15a41e2f548dc8c271a2a3b24770921f1b3e30d46198c471fae39a43258c391b8a29447f985190e0237c49344c39a3763b247708c471fae39a45ea91b9241e23dc61c843317de3a6474280ed241e2f548dc8c27243e367c8fa8d7d1e2a3b84587920f17aa46e46138b13243e367c9578ead16193a16742889925662dec66e8b4110823dfa61cc3b311ee03b47648ee11872470c6238fd71cd2483c5ea91b9184e34547618b13243e367c65b8d751afa43ec6598d55161e2c2c8559041236e31dc90d8dcf0c5e43d45c251b79d323c54005908d236e3ab44c28b871fe546de5ea91b91a2a3b845898c37186621ac75685191fe535d666e8b4110822dec7bf4e8597aa32dc8208b0b2155486e90d9102a1f7483c6be8bd52372309c68a8d891aba487c6cf8bab21f643e47428e011d323b4c79e8c8704f235d261ccc471d923f5c7348d151dc23b0c90f8d9f187230cc4f78d59236e3f0466e84df108238447e18dbd1a5236448dd8b85076634dc7e24fd797aa46e468a8ec91dc23b0c907921f1b3e30e46198829066e3f5c8c987011fe629446ee8ec91dc235648e18bd52372483c8c987011fe629447eb87c91fd1377687b8fc1211a137c6ee8b7b0f923a647428cdd168246ec7f488f723863dfc70881130eea2e12926c8530c263e2a7f4cbd5196e46ec58580ed2156449c820519397aa46e419b8829241e309c68a8ec91dc2487c6cf8cd30ebe2ae400881e31e6e380c705910b1c1a38042fe8ddd1ad236dc5bd8e991b8a3c548c98cdd1fd22d047b6892f237623dc3888e629faf20a49078bd52372309c68a921f1b3e35548858899157249ca7dcd20f243e367c6258c47180e3ee46e94b1f983a226458f52b99b5e3382767d21f196e3b3c8f7519d9792467258fc18d17921aec93851b79a2a483c90f8d9f13de35647e08e8509be46dc74c4e4fa41e487c6cf80e71c9d494e65b8bad2486487c8fa90b104be46525c8cd3721992b4e52b8c069a2b2f545e391b89fd330d461b89471fd148fe68a923ea49f483c6c1924ea4632f1c9078c27243e367c6c18899246244e26e8d20f184e487c6cf8dd09be337c47af520f9626483c7648ee116b63b0c5698b8522662e447479253188e2c1c44f8cdd24ea39a2907cec91dc22d6c7618ad3170a483c7f98b1f0dbe494c8dc92b91bee44cc5c88e8f1fae3b24770924d15d6474459d8f051e02391458a8ec91dc2494c8dc8b0315d647445ea921f196e35dc6bd921c962b) (ReplayFast.packedGroup 6 0x3c7e6148a450a5e388465d50579842415a623c4b124a5415e3d1884d178e2b1e18e8fd8996f36148cb4ba79b02466a949d02f1bea4a4a734cdf522792ffe5ff8f88a45b0e146148cbaa2d30a34614848d1fd92eae2c189f91f0d3b9e5d58ee6a5232eac9484ef197563bc2783cbab1e0d459e5d59166a39f2eac8e751fb975647ea962cbab258930fe5d58c3ea3472eac8d1519997564662653cca722d142265d59088a147428c8b44e71975639c280acbab20293c3e5d58f0ea0772eac81d50979756425a802cbab2009391e72391689a9b2eac6a65033975640ca75dcbab1d753d1e5d58f469cff39fc8b4525398ee443a6bdc18d10e2431a886c61d1ead40e6886903895df1e8c66c503f9bce33644268de7207e46cc66c4b519aaa2d445158aeea2ff35ec8bf51ab979246aa7edc52f1ca92fce30e8bf2989f279485d502998ee1a44814521f82b231c48f2c2a91eb945fe1bb836b0a5230845e482210f4645fc8ce4d6198422f2466b517fa2561d7c6b0917e96f302645bc4d639abe358a672cc751b1e3392784cc1f0552466c7848fec9ac71d5c6b18bd1979a2f4481c529b82b24a6a5e2cc75196242e25f9cc2117e541be5d5906e9b63009c8d75113870a46ba7a7cbdf198632d2837cbd917ae41ba740cbab17be2f7483751eb9a16097c8f54d439992410494751599756456456b8e7116063c6c6a1514ba29645a260acbdd17ae3be28d7d1af22d144e67478b8b1949331688e928f198a3a345c1cbdf17ba34928c3c4fb08fa461a5c5cb8b170631ec6ef4d0394f24474681928f230d47f65d58d55233247f489c4c69a0823362705cc231fd9340e5ef8bdd1a052f861928be0a35f3a0c8d7517ba2f645a2710ce211ca92ec630e8bb0a05b40b47058c6910d54b2e49d82c7259542fe4638691217d44ae11087a322553d3612d8c211e993d5e6cc8dc91ead3cce3d18c151e65422e59f8af12115408e611836f204535166a281c71d012bde6c18c2715ed2c767a78b1c9a2f345c88950ff9a2e43fa886cbd1221931a66348bc51b61329665286289d073a0c3144ec193f23b0294ac56125294a76616929ca0433074810524d94a249328cecc21233945466109150a5030cdc9404be19b1e2f82721c5191c854a6e611929aa36735548d95259984e496266bc4cd19ad49c6615927099d333a48f25269979249a2788c1451e21384e14f8e12a2470f8c8914e2f985238ba604cc2b1811496e5a1925aa3af18848eb4ed1983a3b42582cc291609465e60e919699df34e47304e19984e38626a7c6cb1a9d47c68f887489da73094769527d984a49f2663caed198d492660f9248a47b1ecc91e5129984a44a28cad1951ff14a3e677928ea41f1b2c7a950ab9fea42ac857516b9aaa10cc8b551b9960639746628b0b1d1945a65d591689d5b16e45694ba1a08242c4855cbd5215546a660e8d7923512eae5d58ba11b16303c75691b9241e309c90f8d9f189e3f6c44c8dd50ebe39248c886bb0552019c04b4fdb974236247ed8ead2372487c6cf9253245a39a25d5cba11b123ab48dc920f243e367c5d58ba7196e40d444c8ac697433f6c75691b9243e367c5d08bd520ae2e845ea8ead18e2311c8dc8bc9241e309c6cc8d5d243e367c5d58d831132375478f8ab903c6382c81890371c6e0a0435d922d23ce0a1c8868fef191643746ab8cfd08463b5282bd253245a39a25d0cead188e46e45e4920f243e367c5d58ba7174232dc6c188991baa3c7c3af801120ae419467c82811aaa48c48928e7c996f3f6c756921f1b3e32dc8f78bad23ea44d490151f59cd247d416d90ab20812eb665b8bad24863f6c8ca51ef996e2eb49218fdb23de4a5c8ca4fdb9d5a46e49078c27243e367c5d58ba71fb63ab490791b9184e487c6cf8f27248a3b4a7edcfdb11323b3c9078c4723722f24613921f1b3e4ae47568c472372078c7008c6ea5731aec7ee4ecf9d9e39a45338ed3206a1d5a7edcead188e3f6c8dc4c47a3721bc47564e69988e39a28dcccb7175a46e4921920f243e367c6278c1d1d5a31c495c88871c2a360c84691b9241e30747568c712572221c70a8cdf2426221c90f8d9f189e0d142ed835d19e202743578e7b1cae105479191d1131a40f2909cd8324262d6c7618c4f23822cfc8998e831dc23fcc8dd8b84a11b4654660818d14ce3c2c00587571c0240f48468e572122259425891e719763fac6088c0117fa099424e8b8c99bf483c6c1921f1b3e313c0fd889f064a32ec66f85e31e5e40f28ddcee11d5a221c8dd83b3149634dc79e8b171ce600848e1921f1b3e30cc2d28229159208f47d851c3a386351c1f180cd1f193cf66e78b47219947462ed835d1f6d385695c8ead196e2eb48dc9243243e2eac70a8ba123a2221c638920f243e367c6278d7d1e7a299c7858757156638047718e1d207a420c4b2926b096248dc7f5923d09863fc28e8d19523a210dc4f99043198547468dc8bd5243e32dc85790b10c42474295ccc47257242547648ee0a12b3ab49078c1d212a493c6388b5b1d8646ec0768cb7175a46e49218b13243e2bac5878ec91fe647448a2853306d24654660800b074e395c7d08cbb1b8a07ec5c286ab15b94ae695c8e699d9239a2756cead22663a3a84ad0951d923b8284ac1591b6a483c6c18b5b1d8646ec0768cb7175a46e49218b13243e)))) (q (q (q (ReplayFast.packedGroup 6 0x2d145c48b8f22663b848b8902b167a34a474786f123d23f7490d81e31e6e405c71b8f24958f033c4268c210f46415c6bf91b325662b1c79b8c8b1dc2405a8fad243159647d48dd8c5123e6490c9628cd9167e3bbc6289243258a33648f98b3f1c5a34745858b249ddf2d1c86551f5a3ea3d1a859cc5121662f547774e7fa45a46ba8f9cc5122f6490c9628cd915da2b2c75d8de11a2647cc8fa8f471a7e2cfc2998b4b17122e3c8998ee120f2409c91f8b371d06491494c8b7b1c8e30744bf8e7f1d1e376c1c2888721fe47928facc5124862b2c75d92c51bc247cc6d491f518a2490c962907919b147d694c91f5187e3bc283cd17b16762bb46898b4b168a409c16f8fe0a3e731448dd924315963aec663911523e64a649628cd91bc22d1c83c9285183e063473e52859e8e2cfc942507998a245ec77091331d062e3c5c48b451696490c5658ebb23e64a6460e92c519b22bb466391151bc2344c7789079077a0b7c7a38e47204e2fa473e8b43225e15147478ccf1bb60e148f490a32542375a73ed17b1dc244cc7418b8f17122d145a58d7d15da344c16f83bd204e391c5a18e8f070a47a473e8e40a4873c1c6fb9243223147ce8098c5115964b1475d8cd920c24452921cc51216e490c7fa8ad71d7531ee6518c7b19462e547f891f298f73b5c63d8e829d6f3cf435583e31e7543fe61483850636399c3268e5497c732945f14ccf9a2e341c66750119b0625fc6ae8d5517ae362445290111f661bf487f50f998a21b6c65e8d5913de2f2c87c8eb7210235fc93b818723fa060474f923719623f0a7f8cc7f1d0548de72391331dc23a0a65ecbcb1ab232f2935cc511796362481091faa1072bd48bd4e1d9b1e1cd49324c0d93ee303435452039e5e29445ab8ca724060f4495c91af15933a1c619cc791bb540ce6288bd917ae40ca8e1cc5116062c2c6624d0398a239745818b0b1a054a666289243253139ce6c68f9c998f31448bd9243222a331c66c4f3d876645ea797c8f722f52e364ee917a97fb0afc8bd4c0181da45ea8ddca4b22f53fce379917aa027056c8bd4d17848245ea716c79322f52f3e5e68bcf1f652ebe28c91d0a2bb3b4c5fa90c8a38306f454289f6995f2e745cd8ee31afe32bc77b85e517cd47465e48bb0a25311540c689f69fb719347ed521b98ee2f2c219921aa49331448cc80cf0016492292bcc6518d635646c48bcb13de495a5f4cc251afa35745f48c510c9a30947249129184a35f46c48d5d0ece3acc00591d1238240f45e59174a25344a48ae8baf152626b49318f0e97d30ec48ae8a93135a2fa46c48c6b18ca2f2c7164be998a20e9c8e88bd71b1240548d79097248e405c90c8de31b1a2fa468b90129dc32e245c792b8a3833acc0058d890c5e4a5c5f49218a3a31ab48cd52979d66002c3b38d8d252e09e481c4e2398a2309c6c289291c4636dc5e090330ecd39ee6998b391cc133c688f8b82a42727bc6ac905e99bf35946db4e938e8a174c8754d0f9a1e2bb47494bb79afe2eda713cb4316f6389a846d1ab1f1d38565158bcb21f137866288de098df31448fc8d02a3cf0f8c1d980ed139e351c2608f8c9a9b35345e68fa49a9b314479b8d4d252b2efc5e08fd8a4db47cc57f926ca01331446328c73212d35ee5a38b491bc93c9e60f8b9d1736002c7938d7b1ad640243f69295202e31cc8f34f27801648646bd8f26a57331ec63f8ecf9bb6375a922d0a3194e31147414fbb869e494a6ffcbc91d1e377c6518c7b1b1a31dc65290a3066e09a46ff4c7998f2377a761cc710de232ea8f4d1e91d8549b69368ec2960f2d6c5834b85970a3b0a896cb5b225947ce8f98ec2a48f2d6c9234dfb96b637ea6efcb5b1bbd3b5e76b8ec29baf375c7614e8796b63a1a897d12f1d85328e5ad8ca29cff2d6c73f4fbf829a355c7da83451d3e3efc2918fba9e4f1fb480452978c5e307c8644c51a266314289acd771bc537be38085b91caa37bc6ea4aefa23a2bbc89d4d25909a3d5a807cd5d184a403a761cb5b1d8532f64f790f69bc3378465e92c51a493f0e03e8fc29f57399c2458faa997301f485d4f8f9f1e3a6c759906c9def1b6c77b4bdd96763362607cd87029a3e6a949cdf5205e4a4c74f85231f7d325e7d9813d1f69314e42689ef178e49dc7e08ab909be314c7ee510fa1922fd477b4cfd819e33f26f1cc1f1bc537ae13c8dea976f0a7c67e4c5598aa358a709c5191c25333637e8279199a4922563c7a31aaa2f1c6158ef700162acc79b8cf9176e2b1a59bcb3718e2409c5a08e8e9e4731d43af8ab903c638dc7919069131a443a6adcc6518da46ba8f4c09b02fa47a25e1cbc3177e40da5f0cc2d20d54a562a28c1f218d41ae4638cbaa0db2e6c5ce9008a54331cc443910f2541421e6ac8d571991443e6c984b1221d465e0fd8d8518e2221c60e8cbb0636399c8cb8db72352395c2fe894d19fe421c836906b0bc635746c78e95252a2f8485d8f9d1142356c6a8834f1dbe40e41548c97192a303c04b88811fd52f7e53c8bdf17ba32e2881cc730962440a958cb3d0ba623dc0ad92b0a407154c2ae8c8c96a32f2c4148b50a3eb29e45658f471d7633a494c4bad9a22356475c901ca3df04a47de5125887232ea73eceb3001643225e2c07d17893e367c68b731f1148c685e894c9dab364c6b14cfd98563bda8f3c2d72201) (ReplayFast.packedGroup 6 0x3ff2567cacf226d405662890149e1f3144787503b98a240ea84bcc51212d401662890049dbb3b747fe4e2b9c5647d2746cc511d1942d662890b4a16f314485b516598a2459289dcc51227543d679e90f4a05740ac8bd5027a04e45ea730d0131cc12d368098b4c96cf3cf45b34f599e7a3d62795cf2f1e553d468098f509fc7345c7f14ed5a02643aa874d01321d1439e80990e6a1af46ec86b50d3a376434a7bcd01321a143368dd90cca19746ec8654de59fe6379279dcf3d1e753e4e68b8f929f1730047c54f8998023e227c3cc011f0d3e166008f849eff3cbc7bf4b8d971a3de27bbce2d1eed3dd66008f749ee730047b94c8d9e5e32327b8cf2f1ee13da67168f689ecf38b47b34e5f9802397a804c00b20123b52859cc670552406a685cd071a1642c28f3d1e722f5339639a8ce4a11b3c6c94c4ffd9ffa47d2896d12d10823a3a657cc2d18e232ec657831aa3eb47d45e4908d237631448598da723ea2c5c9218de115963aec8c0884d1b3e2fd486590d71de22d0459c847d253249ac5cf508da11a46ec62891f5179242cc6d38b17248637845658ebb230221348108c511b4a490c5658ebb1bc22c5c8fa8fd904b61e8c94c9115167245c27eccc51237647d45e492432166369c58b8de115963aec8c0884d1b5230847ec875f03c6416471b90c518a245ec5e48c21109a3f640f18ab915e646046898d3f00ce32148dd8bfb1806019c5e48c21109a3f6479b85fd03c638dc0088cf91572369c8c091c919ae49847999299167243348d88dcf23d6373c19b83251fd612c493651eba14647ac6c58b9518ee494c81b8ac9033622fc89c86231fdd321688a8d0702e22d245a58b89171e44cc770902b22c62b246428d291d1e428c4c68c46a18b3bc48628c7f172e324c64d8ca520261d7c7248af3109a344c6108f07087e36843268e292531329688a91c923664a6402788290c462ce47f790cd2362428c56481f71949408686590d716822ce494c8f4d1aca361481091fb1d1e461c7438ca300ce2bfa8f5c1e3190a31148a550b3a2f6314485991f5162e490c6f08acb1d7646048f58b29182630444268d131a7e30845798b5b1b3e2e8c94c8b39204e0b7c81291150f463f640f18e3716fe1bc45a3923296ff45ec628901323ea2c5c9218de115963aec8c091eb18222d6c6cf8c21109a344c5798ba325322ca469f8b39204e0b7c81291150f463f6455c875f16fe458c8598c8b1d1e3a1c6ef8c7922d6376c77885c3071e335c29491b11e82419c85180311bfd48ce8dd9013167243346e78cbb071e48ca5d1cc511b3e30444268c2104b647247ec8f0722292d6e6288b172486344c8fa8de115963aec8c091eb16522bcc8b18c6b16b62ce494c91fb22663a3a5add1bb168e432a8b1d17b1a7e2d048b1518798a246ec9218de123ea096c3268b1715963aec8c08ef1168e4a0486590d71682461c5ad8ba3227d461e64590a2973f322c5cf50b398a247d458b92431bc22b2c75d918123d62ca46358c11109a30848598377230e35b4628924315e630448fa8de1109a2b2c75d8d13162e30846cf8fd91e0e3bfc88a4d6da11a35b488a8cef253235e494890cf07623a8c75e8efd1c92418c3918c0d15aa0f9c8778fc901621bb48034ad5a37631449218acb1d762c5c8598d6d222a33bc94c8af323ea37848c0884d1a263bc423e926b15aa2d046458e8f214644b45a390d695ab45ec8dd8d3f204e2b5486a8b9916f62b245cfce8f225a428a677d01319dd35b662892431bc247d48bf831d1de142366289013248647d458b8de115963aec8c390b3109a30847ec80111c1a423462892431bc23bfc8fa508da22a433c94c8cef967233ba867cd791c313bfe77f917f1de13c1e6288c6b1a7e05c45c48b8f22662b248518f0716822ce474791fb25313c1e8bd8b2918d648fc8138e4716f63c8c74751819a56460485951eba3d647d49218de1109a3c1c6fb90cf21193ea60208e8ea19f404c58b92431bc22b2c75d8da10c9a4a6459c90cea4c335ac930508d98420994724875f15f92b2695c8ac91d05322e6528c7f1915461e628901304b61e8c94c9115167233ba57ecc5117922c0c58591331dc23a0c851918715f93bfe3d190571aaa3bfc00851eb98a2490c5658ebb1bc22c5c8fa8c2123d634d46999115211a4a628f5d17b18a246ec8fa8bc9162e490c8f58acb1d7637847838c211b323ea46b28d891b1635b4778912b163644540b88b4716962e24899922121ae2e7c5a0904e973f2ce46e784c51d1e4a6476b825b173e39446fb8e77223a07ec6928cd89f533ea494c8b39168e46c28c0cc51184234d4699911525323e3c1109180a36346ec8d84b17a4862b2c58b8f46a4e31e8c9384b1798a247d49218de1109a2b2c75d8b17158e051488f929923e6486c28c862308724674628917b031a2bcc610875f03c6392470090031982382488a8d691ad6409482f8eb91e4a2f8c207519da33a1e8c88a8f2522663a3a90dcc5123e6447c94c8bc91e22445479291331d1d2b1e62891f5248637844268acb1d763bc493d9299158e486c88a51f3828a2f244268c210de247cc3788d671aca13345e481451fba1d7c55c81e3192245d4700818d20d205f486351f39fba37b47044c8b9d1e44e46ed8e869e4b404c59e8ceea43745ec69c8d07019e2f246898c211692)) (q (ReplayFast.packedGroup 6 0x30c456986df14ae1d9c7598ea31d4a22940058bcf19c62f0c6328c7518ee377c63b8c7518ca295c0f18bc117b22e6c26a8367135e40ec81e84e3034a317c6318ad30762392466a85450e363e5c8788e4c9bbf1d9c5698929229646bc6ef8d41194542f65818d42a05f40bc85e8d6898ff3a1c63f8b8b1bb542f67858c1f217a3ea40c690909f5341b472b8fa920da2e6c5ce9035183e37145ab8b61008244047354fa9994637147618fa89e17010458350bd94f242f40c69090a17b3be483c8cd898f7364460750919cda37145ab80410ba62c1c71590911ad6360463d8ca31c8e3ea463a869102b242f44a68be0a25f2e245c7912ea12339b42e98e2b00822d845ab8c1f1b8a432400587571cd6311463a8ce52052328c81e8f091f5139ae72b90971c8e319c6328fed191535a66b48fbf1cd540be736902f173a2e6c60f90911e16373c5838b3d16f646f47b88f7f1c56371c6da91d10ebe078c72490651c0244a47048da11a4e3d42848d02f1f7e4242785ce6d16d2213460f8a791a262e745cd8af31dc22e145818b4b168a44cc5648d8115ea3a3c63886f123e63c2c83691c717ce419480c8f371cae36348838baf1cea408c8518e2b199247d46008baa95eb2cf4938cb7b204d32a67368bc9109a307c53c8b1b031a32a4938800b1e6e2ebc715920b15ea3812848ce6d16d2307c53c8b851b0241e466c8ef9031a42448648e2b156646d467c91f91a22342c74b85e50a5205347da4bdda36a2bd468e916517ba4342848c455031a307c864800b2122400c5598cff074e1d5c6729097150a195c8e09129232231747394df598ca425a8aec00b20da35f4612915ca05f35a47358fbf97123efa735ce6d183e29e47358e6d183e29e472e91b91dc22e1458d818d160644cc6c090c9235e1d5c8178df519ca3304715920b227539ae6be864d1cd641b48e38eb316a649fc5d28e2a9cd735f460f818d219239ac5c24ba5a4162bd46644d69983e2f244268cf11cba46e47708b85163606340a28b032266360493891af227638247368b69226621345e4800b0eae3cdc6728d69174a2bf47158e8f0e4627e49268edc99e333c488f8ef89f7f2e145c786ad0c5e3b3a660ce6d16d235fc53c8c3f1982179472e875715662e1467c8b031b1e459466c8ce51c56343c7df8e9696cb1cd45b24e6b8c9a307c5ce8b9b00161d5c7599091206a39ac22a818d1dd939b67368b699942103a654c18d195144066c78edf8eae360489a8ba71dbd443e51285e3160a35428d1d1a30eae443a5e8d03317862f4481a4b659b1e31d434885031f4d2c065bd864b10822c045b28f7ea16731b41c28eb31cce383418d8fed245a42cc6c9862322012b265c78b8915913fe67fc8df716162c0c66250ab960642aa857cb03215d3a2e5bd864b1efd32e66588cb89f7b16941148fbd1d163ec2918cc6d196201f4918907a9f0b3e1c5b48f84a24b363c73391249f1322447c584a71f112d9e6a384c116cd48f661187671cce383491e831b2355315e62b8c54a4233be466c4bc197822efc9084bcf979e40148068bbb1aaa3eca752ca5715a63a947d64fab9f5636da8d6d175212d4a5e6189297235935a65e486f1174937ee5338dfb1d1d442e0f18e0115722f246158c311052442c6b48d7119fa45d429e8443207938662ae8e189c8331b46148e411cce383418d8e0b2166364c8814e15905238526f3ccb113ca4b2a8c1c84d24b146ae8598fec9dcf363c89252598c9a2f2492c8d6504b6193460e8baf1aba2ae48ba8ee69f1f30748d58f8ea16b42d46f391829ac72dec7bf4d5f9abe31d460d50eba25a428c8758c8a9bc7322c74790a3194635046ef508d9a7634dc8464d7798da30b46188d771bc61d5c6b19009207a315c7844edf916a162c7cd8f9d107e3b7a7ddcfbb21754a7633a929ca413160c1f192091a463cf2892cc6d0636449485c4e6ba39e3f7a7afcd9f243137b66f691509b97372c7ce4e1987a22b22678cb9d173635f4678927b1c323a8c8064b319b1e358a884cb31221131a6687920b18d14636096918d1cd63d7a728ce511cba39dc89d8caf2329313e6588c4e95d30ef467b4ee39dc63b4a94dc7dd253543ae0fb88bf1591404e8098ae921d539ee8098e7a9d27404c7494d0f9a1e45ea713cf2f1c4d31be637917a9fe73fcc6bd4bffa02630045ff51bba3762e42958d2b122f5434680990d095df31445774b37966e45ea758d0131d613cf679e8c011f1946e662891b89ffb396c7fe4e8198a23a02926cc012499483e907917aa0df31448374b799e7a2de2662cc51198939466288e50a2b331448ac523fa47e45ea6a4cd4922f54096812917a97fb2ff49024d4f9a9e45ea67bccf722f52df65be917aa2ab45548bd4d459a8a45ea580cf2f1601352e6a5917a9877404c61d4af595ea45ea773cc511dcd471e62891c6a4cf3cbc9334bf998022fe27f0cfe122f53d4e7a9917aa0c3404c8304ec59a2e3004762525b9c5a496a8ebd1d722f544566289114a39f31448e751bd9e5e46f28fdcc5123f546d68da917aa11738b4845511d98a24472925ce2d24954906920917aa44346ec9105209a41245ea905d20b22f5468e62891a29a8335048bd51f5a42a47d28cccc512331469680991a4a2473cf4891508998a2422280ed01d22f547e68fc917aa21344248bd4e979d2e) (ReplayFast.packedGroup 6 0x391c7158d85167e09fc5b79197211649125b7ce8f1c923cac5808b6f248a3a547c58e969e9f42bc66c8ef9182a3d3a5b2cb5f16ca422c9224bdfa15e2bcc5788bdf242143fe87f8b049b3b22fc6ce4ae996ae2ba2576cd13215e2b5c7388b452532397478d8b031696459466c8aed167e409a574cb8515d23a948924ae9a25e2ba46e28b9d17363a945c1915f0ece3acc81a88a50eca331c4bf8529190648f47154e4994a23a3a91ecdc51592391c528923d22663a3a91ecc750ece363c85d8e67063648b4351923c970729e45c191d695d32ba45ab8ea5224a44ba574d12f14f2344c5ce8b9b1d4a2bcc5748b83183a19344bf8b530ece0ec47598e67206a3924452876508aa14a49318c83239e38ac63d8e9722aa343c66c9167169644cc56491631c8e3b9c7475125979230844268b9d173644946c2864d22b6096c7a687670762399c70690351c9200445f88bf524c63b6c56c8c0d130a10e462f92872029449653c8af31b32344c8578ad71ce24a6472e91b91e362c6c5818b4b22662b248b18e471d1e15847ab861d15de348e9058e2a9ee7160c13f8f72a107482c8418cc8970729e457990af15ae39c45a292991cba46e478d90b70a522c0c5a59133159238c466c8b3f247e2e0c7234ae994f22bcc8eb8cc7077a2ba4691901c998f42bc60e8a7915e6344c56b8e71169644cc5648e4718ea2a4c943915f1b56331c8928f1b22c63a3a8ebd0af15ae39c494c8e5d1e3642dc5818e311992475c66c4d9d83ee4ae2641cd870dbe24a46414b83970638ac63a8d8f1b0e36748578ad71ce24a6472e8f1b216e459466c8d0f1d2e421c0a6807d1f4e1584747925b1b3e14cc7da92451cd2061a5c1cc751b1e361c36f87351705384e5e48e129d4b3a945c24b838d223e9a85ed0bd238e2c6c5c18b0317413a96752902f1b9e2c1c785870b248e2cf48748b5f1d16452a874cb3d1d164912598caf3166140be8178ea521d234b45ab8ea5205e43a46e28f791592391a696c5d31c5543a68578d81183e468c8e390e91a5a2d7c7008d2d21d2360460f91a3238e353485e8d391d62455428c8e971b2217b48998e8f07aa31c472c4e019c56353c5898e011a9e2c4c69c920f234a404c6918b6315ca3f8c7b98bc91b3e36d410392191bda3b72700d0bd176e0a7c3ab8ab31c0233e467f8965241e45540e38d1f1a523a5c809814d1aae3dcc7798c971b6a11648a592930e5a3eda598c3bd204934b66968e2b215e43a46c08c1f2346471c6188b311a72482c7498b12966342f45db8b311c8e002c72b8bc916c24ac48d690971916305c63386f11fdd34b68748d81183e468c8e38c311a9a42f48d2838f238637dc7708e45226644d459891ae9ef3310c8804d4d9b022edc14f834b0dbe002c5598cf91a9943a68578d81183e468c77c8cd9167643a47bc8d1f1a3a34b468c8b1315c22bc467b8aad1ecd34b66c08c1f23463be466c8b3b1ef22bc46964d1995da0ef480e4d2d9a5a34645938b4b22663b8456491c315ea391c6fb8b611d1e35de6bb8e4496d32da45d6917a9ffb32847fe51599cda45628b3ce6d18a2459a74bcb691d2d38ce5878e329ce339b473850b59cee42d276ecb691db938ae7368e2a96272c4c5878b1c9dbf39748e14ea5970a3a948178fbf1b02307c8d191b916ae371476f8ac91c8d3b7e6ae8d81183e468c6188d8f18ea2f443b38cb71dbd3a967df902f170a39b45878b13183e30c48578d81234646e48e38d5d1d4a2d7c81c8929135a07ec7158c191da644d46cf8c7f1ea62edc60490bd229627e47608d070eb63e4c80e8d1f22113d4e5878b13215e3be466c8f53038e2bc413f8d23203a2c747b48ae31ee540e67368b0f1626307c6c08deb1d4a42bc8d191c7186240e45b48ea516be307c6c091a3186237d48aa8e96a07338ac81c8bc922ea3b4c5db8c091b3e42f49058ec5163940e65b48b0f162635748578d812346471c77c8c3119b245547a981c704fe40e474b8d1f1a4634a458e8c0f1f0e42f27c5cf7310423e2a760cb1d074a345c7604c7f9c8a37dc8e14c1996d22d7c0058757235a425c60c8c7f17a23a3c6c88d4b1d2d3b167628ac921453e1e7b98f8715ce36f47f18f9b1b3e3b8c0034df59aba36442f68f9b0eca162c7598bd1196e37d2752ce6d1aba42bc60f8d812346471c6188ea517922e9c49489ad152607ec7158e47191646b47698bb71812367c85e8ca70aa627e49018e1916de2e344198f74a407480c6464ba79cda2c3c5898bc91aba307c6c091a3238e30c48ba8ed3174e2edc6048d9f1c4638ac85e920b163a3b146538c431b1e31d45e88ede9d4b3a945498ac91c8d3a967368b0f16262da47528e2b215e307c6c091a31df233646ae91c7186237ac13f9039163a3e647368b691c5609fc6ae8eb3211e36dc6a88c0f1d2e273c4488f729f33002c3b28ed31b3e3da45718f8b1ee636f44e78f98a35b002c8d687569c472f246ae8d81183e1c046db8e23179a4a5a8bacd5d00161d5c5988eb322ea32dc84b4f999f36364474b503996d2343c90590831d2e303c6644b3198ea2cc2607cd911aae303c81c858a9d4b307c6c091a31d4a3e6477c8cd915e2307c4948eb3196e39ac3ab8ce51dc240ea735ced31b3e4404735819316863dda7ccc12300163b4c7cc8b651592391a880cce522013a964948d5d1b02))) (q (q (ReplayFast.packedGroup 6 0x221c637901d1d2e344403e8cb11f7938be8998e2f205a309c92c8b7b1b9e044c262802303423a3c92292b9245a2c1471591131f124a525bdce2f205a496469b8b471dc22b2486690d716f6391c5a08d9f18ea3a3c8d487671c1a32e40088e971baa2d9c7ed51a9a38637dc7708c2724b246a457b8e45217a11e47c48ff31c5636846f74fdb8e0238aa717d02d14f2344c5798b4b22662b248b18e471c5e3a3a816d2591a6e40b492c8d3714f23f6c6e78113098a008c0d092b918663a3c9228c291592444c723923124813f6e8998fdaa05b3d3c60e8b3f205a373c08984c50046068495c8c331d1e49149168b471592432c8898e470c4248c485e8e971d5a479c7154fdb94f2344c92c8d371fb62f7c5a591629fb73a3c6148c7116062d1c7708ac9219a444c7238b3f19b23f6c3b38cb924813f6e5a98fdb1eae42c2920ce971a8e49027abcf891c5546a688991a8960b31c45e48c271aba1c042dc8b051b6e3d5c18d8d6520e148b64438c710ece399c18d922d20f63fbc62d903aa05b49645a391baa31b463455c8f23205a40c48148c4f21b944d65ab91349bf737ec851924523e2322a619cc331d0d44d692c90af15ae39c489a9259215e2b5c7388a791a262bcc718913114f249646128d7d22ba309453c8af31a263acc7ef8b4b168a44cc7708db1222638ac7478f8924e245946788cd8a2bb45746e78b89171e44cc5648ecf23d249147238e8f0c962ff437d8c8d1d2e499c5b6807d1dba3adc79d8e2b1b7a14bc013854f1f5544c65a291951e36459c6fb8b03169644cc7708ac9216e391c7c78cd9226249c474783851e1a373c6368b731c5538c653c8af31a2649648578ad71ce24a6472e91b91e3642dc58d8b0316962d145c48b8f22662b247188e471952373c76791e921463a3c32586fb24e232349338cd916da3b745e48f3b0e463c4404c8e04995331d48578ad71ce22c0c72e90b71c6244cc5a28b4b23724a6478d818d14f22bcc6899259195233649388e8f1cbe31d48578ad71ce22b2458192991e36307c8dc8b1b1dc229e492c88c702b232ec7288e57199e3c9c8514e5f9c560f8c72f90831dba35fc1b7929ca26b3fe476f8f1b183e35f45a38b4917122e3c8998ac92386391c6fb91351b9e3b3c8f492451d1e192c37d8c8d1c4e2db47a78eb7188638aa89acd7d1862307c6ae9259215e44d46228e451a6211e46f28da116d608145bb927d18822c4c7158c571ee63b4c7a74c438e0214645e48c43004e1a44602920d1f560ec470688c320b6004472590ec988b311460f91a31862466c3b34f8f94f23e3c8c18d23222930160138c049f1349641f190af241611047c48b12a3373acc005919b207a31cc6c98bd09da749647698bb71b3e42f46838f92a26b30c46be8c25226a315c6f5520d8d22009c28c8701241931b663687671c1a313c74b8bfd248a27ec4c6901a9e1b0e146368c2914f23c7c715920b1e1a360c4bf8c071c82399c922831b08b21aac7f68bf90cea3b7278fc38518da30a453c864d1fb63c7c3b39245189e30fe5fe8e9696e70f8c2c18af3203a3dcc5b98f589a7b05f404d90169d9f14f42218ece9f2734f47c9516596162c0c77c9165174230fc72e4ae9999e395c79392449f2711047c94af5964e2bcc57a5259a4b242bc5748ad71ce23a947fc8e7b1e3549665748e7b14f22ba459390af15ae39c47528b451e3645648b38b4b22662b248978af315ea3a3c92c8c2f17922cc46c38d6122561b7c68891b51c552cc653c91151662482c8fc8e471c563a5c2f68e42a4b32ba483c8cd895d342bc56b8e711d4a2ba46e792591ff23b7c78d8d1b184e2d1c8998ee1225e3a0c5bd8d851d1e2d0486690d31a6a367c75190bc9a3742bc56b8e711d4a49647fc8f1b15d2373c7a78bdf167e2d1c8978cff1a364332751c8991d462bda94acaf721792dee6e291131b623a3c7158b4116f53a8e7598e0d1d4622940089294a4b32ba475290af14f2344c5798b851d4a49648974b7b96f61f247bf5131983a29e45a990831c5636c47ed525994f22bcc6898cff14f22bcc6898b45232a45648b38df716062d2c89990b71d063a3c9388cd9099a49647c78e2b24163322741cb8f17123a0a938cb4324e12e1656b8e7125323c6c5c28cff96962e245c7913322c63a3c741c7b3107a3b3a574cae91dbe3a0c897913319fd3d5e6138e550fa23d5a94ad2952262401267fd0af15ae39c47528ff91e3633fc6e28929152607ec71591af1d1e1f246ce8b411ac533fe6c28c27215e2b5c7388ea51ff23c6c8e18df71dc22d1c5a48cff215e2b5c73891c31bee2d1c7708d851ff23c6c6e48b41225a367c79587671d662d8481d85fd0eca363c63a8f9d16023eec85d9245207a10e41a78c9499ff3a3c761831b129a399c67f91a9233e39148d78da11a56363c6e58de4992b32547f54f2b9682361461391a9233e36dc7228da10e0234ac7f98e2b16da3caa896cd8521a6488489690bd248a226457b8eb3114a1d946f45245a48a2d7c8a54de9864a19a46f44e83970a44cc57490af1dbe3d3c56b8e711d4a3fe478d8e831b8a2a4c0fd91af1d1e36747134e8395d242bc76f8bdf15ae39c47528ff91e363d3c59f8b451d062ba48578edf1b0a2b5c7388ea51ff23c6c77091af1b1e31d43488b65217233647408ef89d073b847418b4b247e) (ReplayFast.packedGroup 6 0x2c2c5a38b49169644cc7708ac922c63a3c59b9041226a465469f91f91d2e27bc6ac8af31a2634d49058d07205638ac80e8d2916c60b2496590bf1c8d4106820913b19b2397459f917b222648fc6cf8e471f822f128bdd0ad22f534fe69f91949b5336a48cacbd717b244d48ca919900163fe46a186db1d6a35548448bcb21ee10cc770901a9a8744d48ca91991ff2350c0678cbd1d2e36045ae8b27217a34e46848b49168a44bc6a3902a9b0344d48ca919900163fe45ae8d811b9a48626a1cbd917aa2c645eb9195196a2d748e38ff51a864184661519597aa2d748ca913514f22d748d78e2b1a9e47e474b90f917aa29e48e391af1c56482c820913514f246bc71591f91d2e27bc5e58af316d2160c60f8b611fc246d466c8d731962033c92b8f0f21f946568ca91671bee2c2c746913514f22bd46118b45169241e466c903f226a29e45798b271a72482c8128d0723f238ac6d5902b1d2e2ebc6949212a07f40fc4f791f91d2d37366e68b3d160d361e5ec8bd50dbe361c6728e1d0e6a061c1948bcf1f5946d689a8a79235e38ac8fc8e97236a34745798b690b06307c2e98fe117fe33646de80cf18a52cf66e68b3d1b9e491c3858f0b1d1649128d7ca79226a2bd48fc8e9713de35648998ee1235e231c8d38de69ff344d48b3928e96bb2d747388ff922be38ac5ae8e711e362f5489a915f1c5629e468991c716162d2c5a291331dc22bcc905858316ae397493d8ce918d2410474b8cd904fe49c47c28dbd1ab52d5e5ea8b19226a29e49058b571d1a447489d8aef1a1e43e474b4f1ba32a3c6c8b38df7216a2c2c8998ee1235e2c6489a8c1d14f2482c2c191151d3625fc8f68c6f19b23acc74b827f19623e146de90109ff33fe476f8f1b22662f545ec8bd7226a49f47158b6120de40148448d5f18d635f48cc800b196a471c7fa8e49226a35f461290330bc61d9c8cc800b222634f47618db71dee443a724ce491d1e470c6fb8e33226a1f248cc800b15e22d0c7138f771b9e3d7a719ce332492033c67e8e45197a373c7df8e971a622d9a93ecbd917ae44d48378b61200a42246af8c6b202a35f461290330ece4664005927d004e38742308bc515a6499473790c91d2e42f46438dcf1a7a352476b90f50df6378a6afd1351b122f2c6128d5f201e319480a4aef963244d460f8cd9207e2bbc82b92b308663cdc80b4d5b9d1e46bc6ad91351ab227bc658807d070a3d848f7515fa2663b848d78b45169629e4579915f1a262d747388f8f163244cc77091af18ea2e3c5c48b4516962c2c53c8af322be344c60f8bb123d21a4463a8ee1226629e472e8ed10c9a36c43b39029217640f42a28d6ea3d3447466c92711d1e231c0ac91e91e3e32ec5748e509f1f465478d9167216a3e3c66c852f183a19346d892711caa3a3c63690fe976344d460f8bcb14f214640678bb11572442c93b8c3f2489457e8978b611dc244cc8d78ce50ece1cd45ae8e7122be4a6478d8fbf22012f565ea913496332c6489a4bd797ae44d26c4cd8922692f665ec9135a26a39ec5898c3b215e2b5c73891f31ff23c6c6158c3120e2373c89a8da324b237345b091a51afe384c5db800b1cae424c7618c57193d46968578ad71ce247cc7fc8f1b226a4964589820f16c241c46e790bd234a0e3c8998ee1238646bc6bb8df6962742bc5898af522692c4e5899259226a34ec10787451da947ce61d90711b9e496489a8d3b215e2b5c7388a7923e63c6c8ac8ac9099a3d3c5be8e472412231c88652099c56482c90491151b7a35827a7ca7915ea44d28f9cc3b23e644d457a8a78987730ec7a78a7924b244d469d90d120e23d646168dcf18e205648998b89171e3b848d786911e7e231c8358dd70bc6376c85d8d6b1e11434671587d921a22f748da8ed5167637dc66c8ef91a1635fc2f29209071e36f46668e449e9f439c7a74c3ba2ce439c66c4f5994f22bd489a5071a15e2b5c73890711eb241c461d8a79226a49645be8d3b1dc22b24723820f1792337a7accff91e3642bc7ac8b1324b244d469d820f0e8a3b527acd259226a34ec7ac8c2f226a49645b0820f16ea496489a820f185e37246158dfb1a822ff48f48e9706322de479d90bd1b7a35fc14f834b1aae3e9467d926896eb384c85e91331dc2470c8d291af1bee0e3c6bb4f599c561f648da8ed516ea3d62617d0af185e2c4c92c91351a76083c3a28ed4985f2bd489a4bc98de231c45e48c2f0c3a2ebc4638691231947ce42686f1185e29e48f9906d238e3cdc5d78e75174a38aa61dca79226a2bd65a58b4522662bd47475071a0e244cc89a8a791876496469d820f169a336477c916716362c0c5c48b8f1dc247a48d78cdf18e205644638be1195e178c5d08cb921ea3a5a838d0e71e9d337e71591b51eb22dd476a4c3ba26630ea873d1351676496469d820f21cd30ee92c913518763a3a633cd5d18d6319c7ae831b1cce337c8384e218b72268c710929aa26b2d5c89a8e2f226a42d472e91b91a063b7c7708d13169644cc5648e4715e6458c63a8e8f1a6e2f243788bf31b3211548998b03163642dc77092591f122bbc6648e1722fe3c8c7229245098a448a5f9ce2b0d22231c30e918d17e534de8998d0315e62d2c89a8d1322c63a3c72e8b0315922d1c8dc8b1b24b234dc6d48aed23ae2cbc16f90cd219646c46e78d9f2146)) (q (ReplayFast.packedGroup 4 0x42f469a8b0b168e44cc7708cc51bee488489a8d89232a35746108bc718e21bc48898c1b1eba39fc45d8dcf1fba367c86b52219d1e2d0491091b1219a367c9228dcf022632f419b8829225e3a5c8a88cd31f6222847958edd0e023ff46e2892f1c5609347c54d83a26a40cc3b39199114a19646c18f31063a22641409140a113422458c8d3f1b52465489a8a791596344c73891f915e62c2c5a38b4b22662b248b18e8f1b0e2c648ca8d3f226a2b248998b4b16162f2c53c8af323f235542c18c6f1a7e44d48ca913314f2344c5798b4b22c63a3c6118b3715923b843268b5316a2444c733924522d233fc8978d4517fa391c5e28e9698df397488e8c6f19b23a5c59f827f249627bc91f8f771b3e3f047c28e47248a137c6de913c9b0f38ac0b68d870c9a30726c3ce5d223a336459f923f1b0e391a844d089226a2f6458c8bd7232a32d49478b0b168e42ac5d08cc31a6a2cfc31090caa11344cc5ec8bd7196a2c2c8558cc317b22f5c8ca91351aaa42248458e152489361e6c3912f211a46ec8d88dcf1c0e49128b4ce67063645a485990149eef465445985331eed43ae8759194983b44d460e8bcb18e238842dc81591caa319c3b383b11cce405418d9029243e41a28fccbd51632465469f9135179629e457991c71a2647e474b8d5913de) (ReplayFast.packedGroup 3 0x69991351cc244d459c91949a6744d46999194a26b465489a8b1917b22f5c8448bc71842466458c8d3f232a422453c8d131cba44d453c9089109a308474d9057063a46cc3af81e31e6e38dc5ea9195226a36a48998b4b1dc2471c7fa8d132112308457991631d1e013c65e84331052188c74b9069248a2ff41548b851fdd397672e9135232a2f1c326825b168e44cc770928123f63a3c8758b4121a643346cf8d271e99397672e8ee116162d245a591332276447469a8d07205634a48ca8a791a263084579920b22c638ac7478baf1572078c71b929b159e231c9325199a33240cc8028edf0bfa2ae43b385e31b06))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000000002000040080000000000000000480000020000800400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000002000040080000000000000000480000020000800400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b23 : plus l z d 23 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j4.mp) (eq.mp a))
  have b29 : plus l z d 29 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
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
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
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
  exact peel_all [8,34,46,59,77,103,106,175,186,205,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b38,b51,b53,b87,b93,b102,b121]) rfl
