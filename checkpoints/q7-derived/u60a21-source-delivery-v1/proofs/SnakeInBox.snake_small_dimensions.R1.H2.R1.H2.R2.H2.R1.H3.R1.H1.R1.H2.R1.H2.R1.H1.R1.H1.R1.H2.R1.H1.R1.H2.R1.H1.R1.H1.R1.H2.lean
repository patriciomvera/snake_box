import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 432904823479)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 18144022454287)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 4489629) (leaf 1143928535577249675704961974350)) (leaf 120407194820635)) (.fork (leaf 127007083520135) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 54368727)) (leaf 129208120270947)) (.fork (.fork (leaf 58203051) (leaf 55531042086981)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 457335431929)) (leaf 841863303177095435342177665044)) (.fork (leaf 53959077) (leaf 53328528777233))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 1138976170883411369896697168012)) (leaf 54303183)) (.fork (.fork (leaf 72022507954179) (leaf 87421711769627)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 43435608825863)) (leaf 985462536780692576485103419406)) (.fork (leaf 437334549187) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 451026428647)) (leaf 45501833335)) (.fork (leaf 58384725) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 62125695688749)) (leaf 1084509830362490931463398277174)) (.fork (leaf 85214231748619) (leaf 29140078338053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(monoC true 9 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 679)) (leaf 114912724033613)) (.fork (.fork (leaf 57465681) (leaf 118207768879239)) (leaf 5218911))) (.fork (.fork (.fork (leaf 4424189) (leaf 1138976170440675999679115264076)) (leaf 629)) (.fork (leaf 120406926319643) (leaf 4440565)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 441898509007)) (leaf 139103322218701)) (.fork (leaf 575) (leaf 55777923))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 1247920940039705221737177874552)) (leaf 85218258313243)) (.fork (leaf 130) (leaf 4456911))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 48930482233367)) (leaf 29140078370853)) (.fork (.fork (leaf 469013799703) (leaf 458677773053)) (leaf 4276563))) (.fork (.fork (.fork (leaf 4588005) (leaf 16084304263614980227)) (leaf 134705544077493)) (.fork (leaf 132505178595533) (leaf 132506252353743)))) (.fork (.fork (.fork (.fork (leaf 137997098901563) (leaf 109411541508227)) (leaf 43432789811215)) (.fork (leaf 4571549) (leaf 713101823203226734181224775696))) (.fork (.fork (.fork (leaf 4506083) (leaf 4555261)) (leaf 87421577486363)) (.fork (leaf 713101822022495500225963294736) (leaf 132506252353681))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 26941189365801)) (leaf 4210967)) (.fork (.fork (leaf 55614063) (leaf 54843921)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 460020114175) (leaf 66528037642341)) (leaf 72022507970563)) (.fork (leaf 128106594902153) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 85214097530899)) (leaf 98)) (.fork (leaf 457201197817) (leaf 54172095))) (.fork (.fork (.fork (leaf 4587983) (leaf 56875785)) (leaf 123709890928845)) (.fork (leaf 4424129) (leaf 16512123694669062235))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4211043)) (leaf 136905372803303)) (.fork (.fork (leaf 42334217707533) (leaf 127005338427527)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 54696447) (leaf 53328528744465)) (leaf 136905372803301)) (.fork (leaf 123709622509721) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 119311441764563)) (leaf 4555181)) (.fork (leaf 99516339658901) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 4571561) (leaf 4366867)) (leaf 470758843163)) (.fork (leaf 139105067245805) (leaf 4505987))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(monoC true 8 6 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 122610110881991)) (leaf 102814739554331)) (.fork (.fork (leaf 120407060602907) (leaf 1228113899115955198962762645616)) (leaf 4325657))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 1218209169838954549289179250796)) (leaf 4456879)) (.fork (leaf 130303739076653) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4506059)) (leaf 66526426865737)) (.fork (leaf 48051224604) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 5021876)) (leaf 473980461859)) (.fork (leaf 101716973494325) (leaf 66527500509225))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018271867) (leaf 648721082183211673325238550535)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 461496689413) (leaf 473711993635)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 58219437)) (leaf 64328209031237)) (.fork (leaf 85214097530891) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 1163730740281207899548793618518)) (leaf 4530727)) (.fork (leaf 15940171481205268579) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 53762445)) (leaf 72018749874179)) (.fork (leaf 80823433846787) (leaf 4473299))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 4342021)) (leaf 103915460059181)) (.fork (.fork (leaf 44535523156041) (leaf 464584073995)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 76424849481731)) (leaf 46843117578)) (.fork (leaf 55761537) (leaf 135804653068439)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 127004935774343)) (leaf 48934106603603)) (.fork (.fork (leaf 4276505) (leaf 140204577906811)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 4456857) (leaf 577)) (leaf 4555235)) (.fork (leaf 101716972740661) (leaf 57252663))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 16476112489837125755)) (leaf 58186665)) (.fork (.fork (leaf 51407077454) (leaf 1105924)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 625)) (leaf 4407799)) (.fork (leaf 4407711) (leaf 89619526868995)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 58384753)) (leaf 53331750412361)) (.fork (leaf 95115071037453) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 4342099) (leaf 1208304440598833875863278780520)) (leaf 970605442699177659059233914888)) (.fork (leaf 101716973658265) (leaf 4440499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 136905775440055)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 110512261243017)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 119311307448473)) (leaf 67627683438675)) (.fork (leaf 129207986053219) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 39058595863)) (leaf 4522397)) (.fork (leaf 4440475) (leaf 53746059))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 138005018534011)) (leaf 671)) (.fork (leaf 55530505150469) (leaf 476665144109))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 92919001391241)) (leaf 57645927)) (.fork (.fork (leaf 16516610251866202171) (leaf 53975463)) (leaf 140204578398331))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4538831)) (leaf 4571547)) (.fork (leaf 58399683) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 139105066770555) (leaf 57072417)) (leaf 140202833862815)) (.fork (leaf 141304358969569) (leaf 470356140827))) (.fork (.fork (.fork (leaf 40132468775) (leaf 43433863536647)) (leaf 54680061)) (.fork (leaf 4538783) (leaf 58384719))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 62129722662957)) (leaf 615)) (.fork (.fork (leaf 53565813) (leaf 130304812884013)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 5218508)) (leaf 51944013910)) (.fork (leaf 136904298930329) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 101717107974297)) (leaf 44535388905541)) (.fork (leaf 4587981) (leaf 4522493))) (.fork (.fork (.fork (leaf 476933612333) (leaf 990414902064898750246649167888)) (leaf 467402990357)) (.fork (leaf 55073325) (leaf 56335047))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 137997233135739)) (leaf 645)) (.fork (.fork (leaf 92918464454791) (leaf 70926889590881)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 4489723) (leaf 105014032031887)) (leaf 653)) (.fork (leaf 138004481728715) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 85222151577731)) (leaf 127008023060679)) (.fork (leaf 139103322218653) (leaf 42414448713))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 443777786579)) (leaf 1129071441495734758279361364040)) (.fork (leaf 635) (leaf 4407707))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(monoC true 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 455858856691)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 7194383321030331514884) (leaf 119311441666201)) (leaf 55827081))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4538849)) (leaf 461765157637)) (.fork (leaf 118208171548823) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 881482221023039860632889884708)) (leaf 85216110796811)) (.fork (leaf 54909465) (leaf 4473289))) (.fork (.fork (.fork (leaf 4440523) (leaf 57219891)) (leaf 4473301)) (.fork (leaf 37934560485379) (leaf 4473271))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 138004750229731)) (leaf 132507192058031)) (.fork (.fork (leaf 113811198697607) (leaf 112705378295877)) (leaf 53002939))) (.fork (.fork (.fork (leaf 57285435) (leaf 70927023808609)) (leaf 137996964552795)) (.fork (leaf 458543538941) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 136904835670185)) (leaf 955748349207967563039883952259)) (.fork (leaf 443643552467) (leaf 133))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 57629541)) (leaf 4506085)) (.fork (leaf 56531679) (leaf 134702322327605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4538781)) (leaf 58384647)) (.fork (.fork (leaf 442301211343) (leaf 140203907735783)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 4276485) (leaf 140204444672215)) (leaf 45631544647683)) (.fork (leaf 53823291506) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 53331750363153)) (leaf 132505178546321)) (.fork (.fork (leaf 141304358985951) (leaf 4456849)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 85221748859011)) (leaf 95115071070253)) (.fork (leaf 99517816021045) (leaf 822053845287203942044074016780))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 123709622395033)) (leaf 53331750395977)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4260113)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4292893) (leaf 454113813233)) (leaf 114912858317001)) (.fork (leaf 68727597867061) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4473337)) (leaf 443509318355)) (.fork (leaf 4276565) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 86322064891931)) (leaf 31339772813337)) (.fork (leaf 16079778123998781467) (leaf 139104933028021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(incC true 7 14 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16084282273381965851) (leaf 54155709)) (leaf 132507192074449)) (.fork (.fork (leaf 123709622493337) (leaf 633)) (leaf 54335955))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 57482067)) (leaf 436126442177)) (.fork (leaf 29138736029701) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 1238016210762704572061983604852)) (leaf 52822711)) (.fork (leaf 1134023806189555049689116655690) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4571543) (leaf 58384737)) (leaf 56138415)) (.fork (leaf 140204713140347) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 42280214599)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 141304224751841) (leaf 657)) (leaf 172))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 2163392811492445440261135065858036871672676356)) (leaf 99513654485013)) (.fork (leaf 4473335) (leaf 1044890913106860332580175134758)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 35736342749209)) (leaf 639)) (.fork (leaf 131403384741935) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 55220799) (leaf 66528037642313)) (leaf 46440415236)) (.fork (leaf 68727329169461) (leaf 4211027))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(monoC true 26 10 (by decide))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 70926084087873)) (leaf 24740152582149)) (.fork (.fork (leaf 42682916941) (leaf 836910939368709853920291733522)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 673) (leaf 55630449)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4588017) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 132506789388489)) (leaf 4440531)) (.fork (leaf 53795217) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 46734412161093)) (leaf 18144022437905)) (.fork (leaf 46734143692805) (leaf 4456937))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 54712833)) (leaf 457066963705)) (.fork (.fork (leaf 623) (leaf 105015105872015)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 67627817787491)) (leaf 4210959)) (.fork (leaf 16516663028424859803) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 124807791796355)) (leaf 4587989)) (.fork (leaf 1079557465668652625655670014100) (leaf 4440517))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 141302345474265)) (leaf 136903762026697)) (.fork (leaf 52883652708) (leaf 1134023806189564056888371396682))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 66527500738633)) (leaf 16516627844052246619)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 141303419248833)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 53598585) (leaf 14844950634499)) (leaf 138004616012003)) (.fork (leaf 1158785629363652716749034520660) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 466060649233)) (leaf 123710025179351)) (.fork (leaf 127008828317795) (leaf 4440451))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 53025075)) (leaf 4440493)) (.fork (leaf 1223161534459014884902752075886) (leaf 132506789404873))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 136904298930391)) (leaf 52229017165851)) (.fork (.fork (leaf 124802288099427) (leaf 585)) (leaf 5021748))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 53332287348821)) (leaf 129207851311203)) (.fork (leaf 132506789388457) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 85216110796819)) (leaf 4456961)) (.fork (leaf 138001260109979) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 69827109511223)) (leaf 4268551)) (.fork (leaf 132507057627309) (leaf 50467438656))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 48933972287513)) (leaf 134705007239381)) (.fork (.fork (leaf 4440533) (leaf 47380054034)) (leaf 57269049))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 1257824460501553204927940493436)) (leaf 114912724066449)) (.fork (leaf 641) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 131403384971407)) (leaf 128104447402121)) (.fork (.fork (leaf 132506789404841) (leaf 4473257)) (leaf 681))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 4563499)) (leaf 103915996749877)) (.fork (leaf 56908557) (leaf 141304224751857))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 56695539)) (leaf 135804250415255)) (.fork (.fork (leaf 4473237) (leaf 4407695)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 92919001325703)) (leaf 105015105904687)) (.fork (leaf 4506031) (leaf 16512158879041937563)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 841863304062557166928214507588)) (leaf 58006419)) (.fork (leaf 117111747322053) (leaf 58384695))) (.fork (.fork (.fork (leaf 58384741) (leaf 56302275)) (leaf 1138976170883411369896696709196)) (.fork (leaf 473846227747) (leaf 38521659407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 123, 75] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(monoC true 20 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4571565)) (leaf 141304358772929)) (.fork (.fork (leaf 16480603444543774819) (leaf 66528305913909)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 4243741)) (leaf 469282267927)) (.fork (leaf 137997098901619) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 4473305)) (leaf 4309253)) (.fork (leaf 99515801968661) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 117110136348821)) (leaf 53331750412365)) (.fork (leaf 4506001) (leaf 141304358985967))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 1025081454921766890906921844766)) (leaf 68725718556749)) (.fork (.fork (leaf 4473321) (leaf 926053502972490749277473914966)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 1242968575382764907675556167798)) (leaf 30238650343447)) (.fork (leaf 140204578824383) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 131403384938543)) (leaf 1138976170883411369896697167948)) (.fork (leaf 4407767) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 66524279119897)) (leaf 4301323)) (.fork (leaf 1267728283084202655529647472768) (leaf 4243797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 460154348287)) (leaf 434515632827)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1158785629363652716749034913876)) (leaf 56351433))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 970595771292620742025836265480)) (leaf 131407277777123)) (.fork (leaf 4456905) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 67623924949019)) (leaf 55253571)) (.fork (leaf 57662313) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 137996964618331)) (leaf 96218475782191)) (.fork (leaf 4424105) (leaf 5014111))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4555259)) (leaf 4505993)) (.fork (.fork (leaf 53330676293661) (leaf 16079760531812474907)) (leaf 55024167))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 141304224686305)) (leaf 111610833232003)) (.fork (leaf 105015642808479) (leaf 4505999)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 40266702889)) (leaf 4407783)) (.fork (leaf 53330676293663) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 49796268086) (leaf 124806046703747)) (leaf 44535523156043)) (.fork (leaf 970605443289509498214958530568) (leaf 133606166782051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 42951385169)) (leaf 5014110)) (.fork (.fork (leaf 123709085573265) (leaf 1129071441495734758279226654792)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 470893077275) (leaf 72019286745091)) (leaf 140200686117039)) (.fork (leaf 631) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 133605898084451)) (leaf 138001394393243)) (.fork (leaf 1247920940039705221736103870584) (leaf 102814740209691))) (.fork (.fork (.fork (leaf 4538779) (leaf 53332287234073)) (leaf 135805190037671)) (.fork (leaf 48934106505241) (leaf 1183547452611514839356069363806))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 2698708711537573147103288501221146424141955106)) (leaf 464718308107)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 47832447000599)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4407727) (leaf 15971647750865510403)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4522463) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 45099130993)) (leaf 4292939)) (.fork (leaf 58022805) (leaf 54483429))) (.fork (.fork (.fork (leaf 56122029) (leaf 1168690358751333829216279134296)) (leaf 41877512257)) (.fork (leaf 80814775779332) (leaf 123709890863261))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 19 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 112706183602245)) (leaf 114912858284177)) (.fork (.fork (leaf 44964896879) (leaf 4506057)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 467537224469) (leaf 62127843434573)) (leaf 464315605771)) (.fork (leaf 66527500738601) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 931005867666333557035696324664)) (leaf 54876693)) (.fork (.fork (leaf 131403384971431) (leaf 4407779)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 649)) (leaf 139105067163771)) (.fork (leaf 473577759523) (leaf 4334095))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4555249)) (leaf 4407759)) (.fork (.fork (leaf 130303739125805) (leaf 56515293)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 4555237)) (leaf 445254361817)) (.fork (leaf 121509793800269) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 137996964552763)) (leaf 87420906365063)) (.fork (leaf 44) (leaf 47245819920))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 4473303)) (leaf 5218380)) (.fork (leaf 4506055) (leaf 4538829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 96216999387271)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 67626206978075) (leaf 455321920243)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4489713)) (leaf 110512261111943)) (.fork (leaf 464449839883) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 30239321546759)) (leaf 965653078595662189055595044870)) (.fork (leaf 4530727) (leaf 43085619283))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 1049843277800703140339202981928)) (leaf 132506789159081)) (.fork (leaf 4555177) (leaf 62127843418185))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 135805324288227)) (leaf 4506061)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 106115288703129)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 55450203) (leaf 461630923525)) (leaf 861672762837928402911926845468)) (.fork (leaf 62127843385361) (leaf 136905775554793)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 52642485)) (leaf 1084509830362490931464203714614)) (.fork (leaf 57105189) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 4538769) (leaf 693292363247137775041065943048)) (leaf 125909315919971)) (.fork (leaf 121509793341517) (leaf 137997233119339))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 136905775325399)) (leaf 55401045)) (.fork (.fork (leaf 17043571204103) (leaf 137997098901595)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 26940249612303) (leaf 53286355050)) (leaf 4522491)) (.fork (leaf 439213826761) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 16084238292916330507)) (leaf 140204578857083)) (.fork (leaf 647) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 1109271653573455062323789299776)) (leaf 91819355463811)) (.fork (leaf 48856629288) (leaf 812149115899473287231209766920))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 127008962797667)) (leaf 4407703)) (.fork (.fork (leaf 4571573) (leaf 7129)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 4260137) (leaf 130306155323469)) (leaf 55958169)) (.fork (leaf 76425118900227) (leaf 102814874558491)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 688339999733990172990103502854)) (leaf 4440573)) (.fork (leaf 55269957) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 46173003905)) (leaf 67626341195803)) (.fork (leaf 69827243729007) (leaf 17044242358287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 693292364427837482149534138376)) (leaf 68726792233005)) (.fork (.fork (leaf 56548065) (leaf 57432909)) (leaf 1124119076506712518494186946630))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 87421577420827)) (leaf 141304224555201)) (.fork (leaf 4588027) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 119311441649815) (leaf 140203773255855)) (leaf 4588031)) (.fork (leaf 54430859288579) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 53926305) (leaf 121510330736797)) (leaf 74225826193411)) (.fork (leaf 138003407855771) (leaf 54628696190))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 141303956250849)) (leaf 4497955)) (.fork (.fork (leaf 106115691372719) (leaf 103916265447477)) (leaf 4424117))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 105015105904783)) (leaf 42336097181701)) (.fork (leaf 16079734143533146123) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 70926621089889)) (leaf 53332555767885)) (.fork (leaf 56187573) (leaf 56498907))) (.fork (.fork (.fork (leaf 57056031) (leaf 4440525)) (leaf 4407803)) (.fork (leaf 16516663028425121947) (leaf 124808731320451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(monoC true 26 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 131404458745903)) (leaf 138004481663099)) (.fork (.fork (leaf 4424109) (leaf 29139004465157)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 4489645)) (leaf 4588001)) (.fork (leaf 53332690018337) (leaf 85216110813211)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 478275953455)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 841863304062557166928214392852)) (leaf 138001260044443))) (.fork (.fork (.fork (leaf 56367819) (leaf 141303956119769)) (leaf 4571537)) (.fork (leaf 83022322917507) (leaf 1064700371882249584611865968686))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 102814740275227)) (leaf 105015105904807)) (.fork (.fork (leaf 47834058006599) (leaf 1188490447982663666200514658400)) (leaf 4538755))) (.fork (.fork (.fork (leaf 56679153) (leaf 1178586625400023222798062420060)) (leaf 58383297)) (.fork (leaf 57416523) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 26)) (leaf 136905775440087)) (.fork (leaf 4522451) (leaf 137997098901611))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1010224360840251973481320742936)) (leaf 53582199)) (.fork (leaf 665) (leaf 51132995575837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(monoC true 26 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 475188568873)) (leaf 66526426767385)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 437468783299)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 455724622579) (leaf 107212249784323)) (leaf 822024830477183337389646970892)) (.fork (leaf 123709085556881) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 762606125262424593148619816980)) (leaf 57088803)) (.fork (leaf 464852542219) (leaf 4424141))) (.fork (.fork (.fork (leaf 43756789853) (leaf 125908377215173)) (leaf 54122937)) (.fork (leaf 4473315) (leaf 96218744414351))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 53385567)) (leaf 4407731)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 30239724199943)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 53331750395921)) (leaf 56892171)) (.fork (leaf 96218744217647) (leaf 138004481400955)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4243717)) (leaf 439079592649)) (.fork (leaf 35737416622125) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 643)) (leaf 132505178595473)) (.fork (leaf 57449295) (leaf 226))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(monoC true 4 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 1208304440340565946931072008296)) (leaf 139103053652125)) (.fork (.fork (leaf 4227361) (leaf 141304224768237)) (leaf 4506089))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 140202833862863)) (leaf 47833655336967)) (.fork (leaf 4432411) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 43891023967)) (leaf 98416693764227)) (.fork (leaf 136905641205941) (leaf 4235779))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 55040553)) (leaf 4227333)) (.fork (leaf 4497955) (leaf 124801751228515))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 72019286777859)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 53205321) (leaf 85218258296859)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 469148033815)) (leaf 67624193450011)) (.fork (leaf 56482521) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 55237185)) (leaf 62129454227497)) (.fork (leaf 53008689) (leaf 4522461))) (.fork (.fork (.fork (leaf 4571585) (leaf 53331750412305)) (leaf 16476099295160590435)) (.fork (leaf 35737953558581) (leaf 47782756376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 1084492905179650891422031331382)) (leaf 139100905971885)) (.fork (.fork (leaf 54663675) (leaf 89619258433539)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 4506097) (leaf 123709085556937)) (leaf 673482905652376172523805573128)) (.fork (leaf 95117218521101) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 55531042054213)) (leaf 56171187)) (.fork (leaf 137997233119323) (leaf 4588013))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 1064700371882249584611597336622)) (leaf 48932092911641)) (.fork (leaf 105015105871919) (leaf 43354087511))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4522393)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 44535388905489) (leaf 56924943)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 1124114240803434059977488121926)) (leaf 4456953)) (.fork (leaf 655) (leaf 1178595087880760525202285363292)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 56154801)) (leaf 16480616639220310139)) (.fork (leaf 124805644050563) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 119307280507017) (leaf 53332555702301)) (leaf 55433817)) (.fork (leaf 124802288083011) (leaf 4972590))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(monoC true 19 6 (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [57, 33, 113] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 467671458581)) (leaf 72019286728707)) (.fork (.fork (leaf 4358519) (leaf 120406926254107)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 57990033)) (leaf 4407743)) (.fork (leaf 1005271995260933923337441165334) (leaf 140204578693311)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4456951)) (leaf 137997233119347)) (.fork (.fork (leaf 96214716899367) (leaf 55089711)) (leaf 15935667331822084195))) (.fork (.fork (.fork (leaf 4588009) (leaf 139104664461493)) (leaf 4596271)) (.fork (leaf 583) (leaf 87421577519247))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4407683)) (leaf 99517413531813)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 124801751212099)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 42334217674757)) (leaf 931005867666333555936184696888)) (.fork (leaf 1228113899115946189564484649072) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 1049828770395719859609753681960)) (leaf 1143928535060736335292688089166)) (.fork (leaf 140204578660475) (leaf 54729219))) (.fork (.fork (.fork (leaf 137996964618299) (leaf 812149115899509319876720754696)) (leaf 123710025162911)) (.fork (leaf 136905372803273) (leaf 472235418401))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 33, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(monoC true 11 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 1143923699357457876775989264462)) (leaf 468879565591)) (.fork (.fork (leaf 107211712913411) (leaf 4358455)) (leaf 4506063))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 67626072694811)) (leaf 53330676293649)) (.fork (leaf 4522431) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 443912020691) (leaf 57809787)) (leaf 121509793849421)) (.fork (leaf 140203907735727) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 55941783) (leaf 72018481422339)) (leaf 136901614280857)) (.fork (leaf 4555201) (leaf 125906229502117))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 4440541)) (leaf 138005018599603)) (.fork (.fork (leaf 62125695672361) (leaf 33538661785629)) (leaf 4325717))) (.fork (.fork (.fork (leaf 42145980485) (leaf 445120127705)) (leaf 4596271)) (.fork (leaf 100617059360903) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4440477)) (leaf 35737953542169)) (.fork (leaf 66526426865689) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 119311441272983)) (leaf 4522465)) (.fork (leaf 1228113899115955198964373258352) (leaf 1247918824308831417896466317432))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(incC true 25 50 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 8 16 7 (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 85218258280459)) (leaf 4522421)) (.fork (.fork (leaf 140202833862871) (leaf 58384705)) (leaf 16512106102483017787))) (.fork (.fork (.fork (leaf 54139323) (leaf 43431850270727)) (leaf 121510330736837)) (.fork (leaf 57613155) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 55974555)) (leaf 124808194449539)) (.fork (leaf 55528894341157) (leaf 475322802985))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 133606435217507)) (leaf 4424093)) (.fork (leaf 133605897822307) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 132506252353741)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 1262776220732490710621275799678)) (leaf 54431396159491))) (.fork (.fork (.fork (leaf 58384681) (leaf 141303419347177)) (leaf 101717107974313)) (.fork (leaf 4260169) (leaf 734096635537178628)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4588003)) (leaf 693292364427837485998026178568)) (.fork (leaf 53332689936415) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 113810124972175)) (leaf 89620063739907)) (.fork (leaf 455456154355) (leaf 140203907735759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 53689057392)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 99517815234611)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 4325665) (leaf 46574649350)) (leaf 4473241)) (.fork (leaf 52212482138) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 1109252612881106658073752371264)) (leaf 70926620958785)) (.fork (leaf 990414902064898750246514917392) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 4571523) (leaf 35736342732825)) (leaf 139105067180253)) (.fork (leaf 57039645) (leaf 55810695))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4227401)) (leaf 4587977)) (.fork (.fork (leaf 42686259806) (leaf 138003542139035)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 140204578889967)) (leaf 55056939)) (.fork (leaf 119307280507029) (leaf 4555189)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 67627415068771)) (leaf 136904298930377)) (.fork (leaf 45636067449) (leaf 124802288148579))) (.fork (.fork (.fork (leaf 85216110829595) (leaf 138005287166179)) (leaf 1119161876109595754168954421316)) (.fork (leaf 86322065793051) (leaf 116008879808643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(monoC true 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 141304358969585)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 53017886822) (leaf 125909316690019)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 4522453)) (leaf 4407719)) (.fork (leaf 31339638497305) (leaf 16084264681195659291)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 140204578824415)) (leaf 58384717)) (.fork (leaf 4473239) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 54352341) (leaf 4522395)) (leaf 599)) (.fork (leaf 30238247673863) (leaf 26941055115281))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 29139004497941)) (leaf 54494462076)) (.fork (.fork (leaf 453979579121) (leaf 54499815)) (leaf 56859399))) (.fork (.fork (.fork (leaf 4563499) (leaf 53221707)) (leaf 85214231765019)) (.fork (leaf 141303956250817) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 139105067032699)) (leaf 107211175518211)) (.fork (leaf 50601672770) (leaf 72022508003331))) (.fork (.fork (.fork (leaf 122) (leaf 106115557138605)) (leaf 4456945)) (.fork (leaf 1059748007188411278803332268172) (leaf 99513654517813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4465183)) (leaf 35737416605737)) (.fork (.fork (leaf 130307497500845) (leaf 4292941)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4211019)) (leaf 39035280089091)) (.fork (leaf 58384693) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 78624276406403)) (leaf 105015105675311)) (.fork (leaf 64328477483107) (leaf 471966950177))) (.fork (.fork (.fork (leaf 4407775) (leaf 4440501)) (leaf 140204444672231)) (.fork (leaf 55204413) (leaf 4260121))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 469416502039)) (leaf 99509627953173)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4473333)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 435992208065) (leaf 127005338443943)) (leaf 1109271653573455062324326301760)) (.fork (leaf 122609976533143) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 66526963769429)) (leaf 43435743043599)) (.fork (leaf 85218258542619) (leaf 16512158879041675419))) (.fork (.fork (.fork (leaf 4407791) (leaf 4456841)) (leaf 58384669)) (.fork (leaf 123709622493385) (leaf 140204578791547))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(incC true 27 55 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(incC true 25 50 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 138001528610971)) (leaf 35736342732817)) (.fork (.fork (leaf 4424177) (leaf 135805726941411)) (leaf 124801348558915))) (.fork (.fork (.fork (leaf 4506029) (leaf 438945358537)) (leaf 87421443301511)) (.fork (leaf 4506093) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 95118293082253)) (leaf 40669405231)) (.fork (leaf 4473267) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4325715)) (leaf 53332287332425)) (.fork (leaf 58384761) (leaf 54319569))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 1158785629216065251710269030484)) (leaf 53778831)) (.fork (.fork (leaf 105014032031895) (leaf 136904835899561)) (leaf 137997233119291))) (.fork (.fork (.fork (leaf 51809779796) (leaf 62126769446957)) (leaf 53942691)) (.fork (leaf 1188499817268455153417153937504) (leaf 54548973)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 139103322218709)) (leaf 1005271996146377638875499642902)) (.fork (leaf 911196409186092210184164016208) (leaf 53401953))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 58039191)) (leaf 139104127393965)) (.fork (leaf 437603017411) (leaf 54893079))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(monoC true 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 66524816023605)) (leaf 96217938911367)) (.fork (.fork (leaf 58384665) (leaf 132507057823917)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4440571)) (leaf 1188499817268446144018875940960)) (.fork (leaf 110511187435657) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 990405230067978467210733617168)) (leaf 4260193)) (.fork (leaf 1049843277800734667185862017064) (leaf 56711925))) (.fork (.fork (.fork (leaf 48453926946) (leaf 141304358904033)) (leaf 455590388467)) (.fork (leaf 4432411) (leaf 440556167885))))) (.fork (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 1188499817268455151218130681952)) (leaf 46732801122309)) (.fork (.fork (leaf 100617059377319) (leaf 4489665)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 136904835915945)) (leaf 250)) (.fork (leaf 112711552868493) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 443375084243)) (leaf 4440557)) (.fork (leaf 135804653084887) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 4465183)) (leaf 767577834835439091427274276886)) (.fork (leaf 54532587) (leaf 4407687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa040cc8c930e0a04f4642829d0b620c12650ca9515361d5c0df4c9f8d7e15ac64d8035053a04f42e88c9308d20e341e6847d193b0c146288336993723a4306895b100e324264cc65515820ac264bca951536292463a893700c6238c4008c95883a1422649c179095619f42968c9187aa2fec1074c8f8caa321c5d58a2b0a12096c0444c8d93623222645c67519131e7421e4c87990e2b0456582b117422832643c655173e2ea41588ac3141932166208c491907113c5a387b299032d245a88c7f889e30fc3d94c7d98fa303462089131696113a63ec305164a2d244898c43089d31ee4ef8c7992e231de529836898eb1be42f24c738e0e15fa638c36d0afd31be447857e98db067c2bf4c6b92ee15fa634c62f0afd319e142857e98cb1eb42bf4c638b6e15fa630c3d10afd317e01d857e98bb286c2bf4c5b8da215fa62cc2450afd315e2bf876b039d31562bf840b039d314e2bf8071039d31462bf89a9039d313e2bf8669039d31362bf82c7039d312e2bf87ef039d31262bf8493039d311e2bf80e9039d31162bf88cf039d310e2bf8583039d31062bf81d5039d30fe2bf83a5039d30f62bf84670fd530ee2bf80c70fd530e62bf89f70fd530de2bf86ad0fd530d62ef8664986708bc3324c318ea21992617c3f50cc930b602c8664985728fc3324c298fd61bc42bf4c278fd60d642bf4c258fd621e42bf4c238fd614d42bf4c218b7a1faa60fca1f0fd5307643187ea983714743f54c1981de1faa60bc7330fd530563f583970921304e3f588bd092130463f585750921303e3f581c3092130363f589970921302e3f58659092130263f582b50921301e3f587dd092130163f584810921300e3f580d9092130063f58a0f09212ffe3f586c509212ff63f5832909212fee3f5885309212fe62bf81eb01cd2fde2bf83b301cd2fd62bf801701cd2fce2bf8a7701cd2fc63f587f307412fbe3f5849707412fb63f580ed07412fae3f588d507412fa64e7866497cf039c345857e97cb039c17a857e97c7039c40f857e97c3039c25e857e97bf0f3c3324bdd8cca00e41614bdb8cca28641614bd98cca0cc41614bd78cca090c1614bd58cca1da41614bd38cca10241614bd18cca01bc1614bcf874202b43f54bcd874227743f54bcb87421a543f54bc987420bec3f54bc782ee039a5e2c95901cd2f0e30580e69783097c0734bbf8f0e039a5dec01b01cd2eee23d80e69773039c06888ca976f039c50388ca976b039c35e88ca9767039c19088ca9763039c42588ca975f039c28088ca975b039c0a488ca9757039c49988ca9753039c2f088ca974f039c11888ca974b039c3a988ca9747039c1fb88ca9743039c02d88ca973f039c52088ca973b039c3fb83a09737039c24d83a09733039c07883a0972f039c46c83a0972b1c743324b9386fe19925c8c89f0cc92e3e1d0855d01cd2e361d081b101cd2e2e1d0898501cd2e261d0863f01cd2e1e07c83a0970b23841d04b838b260e825c0c01907412dfe39583a096fb0e2c1d04b7b915e0e825bcc3a1028600025bbc3a1125600025bac3a10bae00025b9c3a1044e00025b8c3a10e9200025b7c3a107e200025b6c3a100a600025b5c3a1147600025b4c3a10dda00025b3c3a106a600025b2c3d3039d2d8e0e78a890afd2d860e787390afd2d7e0e788c30afd2d760e785790afd2d6e0e781c70afd2d660e7899d0afd2d5e0e7865f0afd2d560e782bb0afd2d4e0e787e30afd2d460e784870afd2d3e0e780e10afd2d360e78a130afd2d2e0e786cb0afd2d260e7832d0afd2d1e0e788590afd2d160e7852909212d0e0e7817509212d060e7895509212cfe21982c2967b02641614b3b8d0a0b0a59cc81905852cde248810f039d2cd624888f7039d2cce2b884909663194c2484b2f855e1242596c4910bc61faa595c23709212ca624883fb0fd52c9e2488a470fd52c9624886f70fd52c8e248861f0fd52c8624882750fd52c7e248879b0fd52c760e7813f11952c6e0e7892711952c660e785d311952c5e0e7822311952c56248865700012c4e24882b300012c4653382c2961f232c44e81ce961b232c2ad81ce9617232c0d681ce961306041614b0792be0b0a582c61305852c0e13382c296031e3c1614aff885e0b0a57ec9c105852bee34182c295f30bac1614af790220b0a57ac2c300e61992579c2c305921992578c2c30b0a1992577c2c303ae1992576c2c300121992575c46105852ba63e988ca95cf11d44654ae59402232a571c6b711952b86465843101cd2b7e465809701cd2b7646589c501cd2b6e46582ef01cd2b66465881701cd2b5e46584b901cd2b56465810d01cd2b4e46588f501cd2b4646585a101cd2b3e46581f701cd2b3646583c101cd2b2e465802301cd2b264658a5b01cd2b1e465870b01cd2b16465837101cd2b0e465889101cd2b06465854f01cd2afe465850500012af6465893500012aee161833b0cc92ae60b282c2956f251c1614ab584a20b0a559c77505852ac620a82c2955f000433888ca955b14bc0004aab82f60002554c3b900012a9e00084cf07412a96000890907412a8e00085b307412a86000803707412a7e00086cf07412a76000885b07412a6e000851107412a66000893d07412a5e00085f107412a56000824107412a4e000840707412a46000806d07412a3e00089a70741) (q (ReplayFast.packedGroup 6 0x19540df8acb16d6283465a8caf9456096a66ac5ab19aa23fc0d98cae99ab33540df825b19bf2dac5b88cb4993b327466f87eb045a124266fccdf0afe13ec0e74cdf89221a1c0e74c9d993a337c24882f1039d337e2bf8849039d32763f585db0921334e6698c9d1b7611a41108cd319be36ac10880bb112e23ec3cc8a43109a26446df891317fa30146078c55066e2d346d88ccb0ad61afc1fc861d09761c4c3db812b059e2c8c63e4c9d993a303462a830516b20cda64ec913164a2d7464e4dbf842202ec44b88fb0f32290c4268991163e2c9c5a58b5d066e3114227862d099a29c44fc83eb193615ac35f83f90c3a12ec38987b702560b3c6decc01181231f61ea820f12b6040a66fccdf189631543d98b55066d337e4898b5316ba1ecc62683369b7736ec39184cd164a2d4c66f82fd079a31f4182862d189236d26ddc913181a310c6258dbb1b561ecc5a38b511b7136ee39184cd050218b417e83cd18f936e6227830518ee36de17e83cc9b6b36ac3d94cd3842202ec44b88fb0f32290c504856b19a6244c58f8b2719260e3423e83f90c3a12ec38987b702560b3c6d9cc011812328a669c2110176225c47d8799148628242b58c05181e334c6028bfd1646328a669c2cf02561edc38984bb0c3a0fe423e838d19a612aa6d8c28105fa0f3423483eb0ba227e44898a71188636be266862d089d36b610880bb112e23ec3cc8a43141215ac3068cc909560e3423e83f90c3a12ec38987b702560b3c5918c9a9b57294c3824c7798ee066263ccc79015d36a64508cae995303146544cad923e32b26d3c6f912c9322613b8c889b4b028c4e94da38d1a0bda6d0c8210981367e08a88fc9b3b16a41014d9b879600b26ccca650e31365e1bd889a9b2b15640d54d93930618ea6c8c2930f75363e22c80be9b1b27ac3514d8b861a20f26c4c4e5025d361e1ec80429b0b289436c4d83867a21926c0c52102cd35fe4a485fc9afb09543bc4d7b8832020a6bcc0f511b935de2c781e89aeb29d43934d73870e22a26b8c9890c8d35be15087cc991b15846464d6d836a32326b5c987191935a63218c8c9acf0a6c6464d658f8a32326b1c6f90bed358637c82469abf1be43b64d5d991a10ec3324d5b991a02843324be997d232326acc5a71919355e0ff8c8c9aab0f246464d53805632326a8ca631919353e38a8c8c9a9b22646464d4b8aae32326a4c1a91919351e16a8c8c991732343fc8c8a9a8b32340798c8a9a8732342c68c8a9a8332340f38c8a9a7f32341d88c8a9a7b32340098c8a9a7732345398c8a9a7332343928c8a9a6f32341c28c8a9a6b32343d386649a67323422386649a631be403e4d2f935a3232696c66f191934ae1688c8c9a531be448e4d278df21722692c6f907b9348e37c84f9074134863a18c8a9a3f0f946454d1d8096322a68dca2d191534663728c8a9a2f0d146454d15991600bc1614b119622322a689cc8b0e360b0a688c9ed1915343e3528c8a9a1b0c3c6454d0b907e322a684c4e71915341e0988c8a9a0b17146454d0387b6322a680cc8d0e52322a67fcc8d0712322a67ec8ab191533ee6458565191933e664587cf191933de646846f191533d66458a37191933ce6458297058533c664587c105852bae5758c8a99df322c1568c8c99db11fc6454ceb81aa322a674ca0b1915339e3608c8a99cb0c946454ce3909e322a670c6f903e9327e48a88390f6e0b3c3898b230976327c1fc861c99bf31dc52982810e0a06645a58b5318fd33766468869079222fc3448cdb802233661cd853698f731ec63b8a53006a16c417e8305050206643828c8099ab32bc654855f114227c406285cb1456321a66bcc7b1826303c6048c0119ae1afc2b58cc91826302460085d108d2335463b8a5318f6304c604828103322b243828337190211f4182838d0b6212ac14e813d19a5335617e8035079a0a74182813d19a9335e4898b1f164a2d741ea820f060a0cdc2d8847d053a0e34492886f0cf933565908ca387aa328c1074cd38a5a083a664c8e918123322668c2930f762fb45f888f0999f31dc529819905fa0f3423485d1199a15ac4268a0913220cdc6678c4d0e8a1ecc4fc870514e218b42664ccf83e6302c130820e999b302c665c8e91993256c1074cc7952a2a6c54f8aa10ead331659e81c111712b2663b8a5316aa2d3414081990e0a31fa568cca915aa2b445648cc515a22b2465e82b1173e2e8c6618654998b28345d08ba90562195438f80c4998732d438f825b198327c465fc5cb145532f66548381018a1efc38f85cb0caa28ac5d58cbb84b632d265cc60d0ba211a45908035079a0a74182813d180e14b41074cb79312191c15b4cb5936a32d45478a91126e142404484a4996b31d447180fb1002022449b8a970a11323e63b8a53050206643828c84996732bc6548cb30abe27c42e588a1018a321c515825b0112323c2848ac117460ac2647c6a90abe27c42e580c51142323a659cca9195e22842af80c5158a2b34658c2b1173e1952657c6a919530864656c86b04b626d46558cad15222a5c6544cad995a0b6c3bf886b0682096c506808916de1422656c0fb094a238c63a8a8f126e2d9c5b48509141a19e41a0877e99572a4c54c8ca9949231d449b8ca79002238a652c2fd079a11a2651c52d100d327e63b8a5318f6327c23e82fd071a) (ReplayFast.packedGroup 6 0x53c1d14e719b1a2e72737c49f0c420852736c39b0d71395e5a88b25188a313462a844f0f66395c4894e6b8f5227e448388a69903152c224862d11163202734c4cd1ccf1124316888b18fd39965198261041d380669a8e009cc7361c3a74e558736270a6d8cdb1060a310466785d11caa113a730c7c7106d397e17c871e9cbb057c03c8539052212ec3894bf798a22fdc1824e5b8a7212ea71bc7131c6d39661518a029caf36ac2e88e558c5a11a426687229ca71d143c44e5188d21742727c47d1c7939366ae890c995734cc6554e4b877e0bb2724c15100ca259a723ca091485391653d8e4385c6323e0bc8dbb9b760a7463dc03518f6323c17e4e418c3a04ac25d8e3f8e261eda71ec71307f238ee30e84ba9c73332c45a803e9c6f0a4403c4c79879a31e405b4e15931a210a712ca1d19161b4a6b0c7df10a93836241815100c9380e1df817c97ef311462a844f194b244c63b8ca50ba12e765ce8bf117ee30ec0ec4e2f82062642716c79f01ba17a45274e31900e15aa6ddc221027a36ec2344e0b82fa0efc1c84cc584162f7a700c07b147a38043b84e11984a0ed266ac07f075e1974508823b0dfa110466a4dff949224da667cc0d193a244a70cc15f00f2258c22a88fb112d389e56786551c4e17ec24e83990fbe21541ff818f16be2d6c5ab8b4f15b62b5c5638ba7176e2fcc5fb8bf9188a31346288c550562142422787b3060a244c65486410cf236ac70c871f026a18b41fc83df099a18744a78a710976325c4fc87130e8a1e244748ccf16f237c412d8a2b0b961efc01989d9037d333e1678ccf00661efc2e58cad1456096c3028cb516d606fc17c86250a8601940a884830aee236c3b989450b7e02ec148889714c223ec3cc8963148621344c888b503e6040c0478261009e0c5c0648383120e20ac3d4888b00d6123c0e68dff17f6083a715c56703a13806417831c9bff292467883d5041e37fc7008afb16122c043fd88370726322423c8d331a9e38ac2e189191c2230bc546847312460f9c026834f02aa02dc03c8d19106a3312700cb050fe937fe3618dff1c02382c4118e31149229447168af7072634cc4638e2b0e7a2a344ff84730daa08340088a7f12462bf46bf8be919e220dc23c8e2f15762adc0e286c90edd38be6fa876f1c5e362c24287e100f200fc70187db1c1a2cc42118d6109e620d40af80b71ad234b40a0885e9c1b331468c8651069e02da700ca4919e21fec6448a511046170c48c8ab7167a0ea47008e0d0e6a00440f1831b08e626340be8a8d1086389460d8479106e2c0c71483929c4b10a45e88bd71c4a366c45c8cfb19c138967128b03106e1b2470a4dff8fea29444118dff04b22bfc1c94dff9bfe1fd271ac39b124538ce278813a9bff2be45838aff0ff620dc1c98c89051a34cc48c8dff1c4938c612c8af7072538be0268bdd038937d65c98df49c5b2bd459e8b390ede20dc5c986c90b9a37640e24e2b9b3633c40d1828d12fe01e441b80b70e622ce468c88b89c5334cc0e54e2583960e4a667cb5715b620944ec862500ca0544241857711b61dcc2df80bb112e23ec3cc8a43199e06fa713cadb15a6334c6d683371c4e084405d889711f61e64521884d13222d7c56d8cd31b5a0cdc62a891316b631441828b4f188a113c5ab8c4d0f6636ac31684cd14e227e43a281f304c238641fc861d09761c4c3db812b158e2e9c1588641026a2b5c1ef894f192e38941674e2797662832712cc09041d334e7108469044217446694e2196b62d5c5a78723099a38845af8b57169e38946d84e21860a31046248e209c4b36ac1e687b305fa30fc63b844e9c47311c6278e21889e1ecc6d5862c9c3f236c2bb848302a2019431282f9197b2b4c5678ac7197938765b0840e9c331afc2b588e90f121d144fc8a71099a38643d98dab1b6218b4306844f095631141c6847d066d386e57882de9c3330fc626844f066e31dc23e82fd071a0f3425584690ba2183270bcd35180630041c8872f063627fc42385b51a462e245c68bde9987127439b81dc997b32f41588b9f17422e8c32a8cc3141932f66548cbd0e3e28345d486549c2b013441b4e138afa2dfc15f4e11872618ac2be4e0f995e2832706cb93117d382e6a78af7072538265b385089c0f172c3df82b09c0b208c12c862b172634d41ba86c91bfa072a6e4cdc91519380e6728ab719e215cc6704e01956e33c4301877d00f21f6c2b98ce519c137fe5c986c91bfb0e8c6f781c49bf737a44914df9874e053c49c4cab9aaa231a64aca9d192a32aa643c3810dbe0f7c2e589f10f7e1c7c6434de39afe378a6fbc62b118d37d636481c49be724646444df196da2dcc65a4def931a078a6f6cb93065637ac6ec89989bd72e4c61a84a106562102576cce915f61fec644891915da2ae45888add0bde01ac0898229100633826f4c39b1519379e5c98bef17d626646ec89209bcb20bc4f94de3831a22da6f0c13b09e2179a6efc1f111ce27fc3ad853e9bbb0efc2214ddb931a0e9a6ecc9f3105e2a126ebc5670b15375636488409ba71fec6444dd1905e08326e7c20d105e15ea6e6c75b127227fc4c688e7074e07c469f86509b971ae46e4c39b0021371e1d684f1001537165468dc3873629fa660cac115861954506871f198137064f885ca9b7f045c1c08ca90f7e157c38f85cb098a))) (q (ReplayFast.packedGroup 6 0x3bf4000863507413bf6465837301cd325e073818507412a8654f8aa11dfa325a650ca9f1542328277dcd9b0632211440d4c879b460af264acdf104b62ddc5b986df1456253c64a8a0c99672db46428cb316f213140df4c999a360b9c2a34dab9b3627226decd7f0ca1389e5bc8cc10ee6010435085530b4a027c3798ba715b60cdc19189911c4e2d7c6de84cd1b5618b45a7844e9c4f2d5c3d94dd597de2fac6ea4cb99b1e2fc45f581411ad2217a644cb91174e2e8c5d08d331ae22f8c7698c890896295445f8735150a0c6c4ff88470be616d46918bdf181e304c62e8c58991335e46998edd118e3bbc39e8973095e27fc3fd85b519122f7c2e1895312313b4e411862b1ddd39ee2558c8f1cf63b4c7458c911972244a5d9cbb315a6389c5064eef9af234cc6b88eef117d36a66b880111246196c172804c96b32d745ac8b55169a3292654cca9056136fe5c58b8d0c1d327e19b8e450466062c17980290c72327c41c8913181e0b3a65dcd7504dd2ede08b838108be04d45db8cbb16d606fc5db8bb3175e2e9c2628dbf1b52326265dcc871975389e5d78acf1c4e081432a4eab96f2331c1678eab02562d345aa87b71df633346658ca29df73bec3894e6796d607944cd8cbd01ba399c08b4f0997962f240fc8d570af92e766c688d11739393e72787b69e0f2e4c61786c9038a0d1c782ce1503c53c0e56e822898a72d2c5a48b4718a5326e3cb8d3f1395332648a8cc90f6e2c8c3898c9b1df52cee58e8b17167615cc2954f019456181277fcd7b0bfd3bf677e894e98fb1e6447d4e2196f2331c1678b6b15b632f47108337022e31f43cf8991149e0c8c2f486f301ba027c4cd85a503ca154c20986a107ad31e663c830499ef135c67b869c9ddb35e47764dd5985e375277ec3df1419332630684ab071a034c119818b05e600a431c891510721edc167871319923bee25d856b0c3a1afc1fc4c8581f612944718937151e31d275ecda310e6132c7744ccb96422c7c652cdb1194a36d2755cb791816331c75582cf071a04ac3db8713097618741fc86bf08fa15ac19b8ccb1d7a3152640cc8119093be62df824e9ccf17a4527879e9593133458b8b1b169a2d545648e670d2e0b0405b8d1b03a5383670686249cd7113c3d9888b1cd532c61c089f10f7e1c7c6584ef78abe36a46548cb0997f2fa46bf88b69b6f2d645648db7060933065b68e1f037d31fe5f48d7f132531de5ab8b4f050231dc6d58c7e9c4317447108468990f2edc5d98baf174e0e046438cc1129e0ac464a87bf197e283277ac06919f2220a641cc4d188a0a0463b8dab19053bce70187349de313c41d64eef9b92231a776c86919553bae03088b30c1d3ba62458d4113413b9e6bc88691db93b96419866b02453b8e00582a302763b866cf8c2f054e02545184edf9b3e30bc15389bf14613b7669988c71b9232da76dcecf1b9632da6f7c3a71bde32da6f9c7fb1be5324658f8c909db325143fa4ed785021a5a76ac1a31112268a769c4ab1d1630141074ed197d219440a688b69d9f2fac5f6822a9d9b0c6c5418c169d97063c4ec4c9f866e3914119818b05e600a431c8c9e9c7b35fc5f488b69b670e6c4624c9f9072327c6d982ce993f0cdc722823303160bcc0148639122a327c3db8cd71c79329661f8c491896113c65283049bf32a545488e629c6b38d44624ead831a3ab274ecd7f17d228d46fc8e9c9d9335fc5f4853d012a0a9c2b78a311d8f38cc0054ec5898a36a432a4ec3804e19b451e4e7b9642324a65cccb91cf53a6e6bf8be90a66128474d4ccf999e2d1c6d84e5797522eac0c68ead072229fc18d8473108e2a34691862b195531462f682c49d27068c7494c5598aa244c62885d11cae11a2724c4831c920e4a760c3bf0179395e6268e569d7f34b449486889caf395c5a38b490f660c146d58bf7879a0a0417e4e579cae2fda75ecb1f19453aee68f8a8a9d731334224862d1116320a6decc0f1226304c60481f30e4611a42e88dbc98d731ac3074dbd9b7a0c14538820f13f23ac63a2826098a7313c7588c529d6f1e640884eb5854e183a759c8e90ad5388e71184cc9ba7170c6e94eb185fa1ecc6d582809d2f311c74b8c529d5b2fa47564eaf984a30a43074ead9afe22da747cbeb17da1d2a744c0671d11333e642846907d617444fc8ccf12263a3c1824e018cda3802755cc0b09563a2c1074ea99b1e2a2a753ca7101913a962b381da9d1334cc32685a31d120132751ccc90ad5390672082ce9d4336843d24e9f8c3a20741244e519ca2244a74eca350a7d3a6e29f8df99bf2194274cc0b7089e31dc34b4e97889e31dc17e4e019ace1c447004e958eee351a749c30100a93a46666856a9d1f29c46258e8d899a1ecc4458448990b152c14082fd0e460f342668305089218b44458c849cf712ac647860d07aa2ff45ff8e7a9b7713b45ee81389683363c5a04e439c86007263dcc7b0c89324e6dd8c929c8b39141554c8f991e19f2745cdbb0a593a266fd82be98fb300c6058c7c9ccf152c7334e779cee241a6decb211b7936ce6dd8b211b653a1e4fc8a7106093a161678e838b7e1dca629cc5318ae39ea740c39b0b7139fe43d8e7d89e2000a73dc30512260f347284e4187f23902651cdbb1806302c6514e79912e115273bc7b311161ea25a0cb41168a001273ac0cf1ce7) (q (ReplayFast.packedGroup 6 0x40361df8548a0170efc0f75009877e06ba803c3bf01d540161df870ca0070efc2835001877e143a7ffc3bf08a53ff61df8a4c9ff71a6c4288b2a9ff31a6c4974ff78d3610427fac69b0aa93fce34d87e49e0717d44968f029fe317d44758ce09fdf17d43f64fed8fb60a541894feb8fb6117c2754fe98fb627c46564c85941a1b0c1ef816e9e0328343618f0119093f9e417893f18b13f96417800f182d3f8e41789af1a8d3f8641785b517bd3f7e41782a917753f7641786b51a453f6e41788669fb320bc24a4fd7905e06e27eac82f0da9387639f8e1c99fb0cbc67e4fd3828a3c0a7e8c5ef1e053cbe2028f2e9f9f20246704fcd8b3633827e5c06b19c13f262598f229f8f056462c4fc5866631627e1c51318b13f0646b8c169f7f19cc6a34fbd882e351a7ddc90b17bd3ee61f48f7e9f6f06f45dd4fb5931e2eea7d9c08715453ec63258d229f5f229c4fc4fad94661e227d5c1f313213ea644b80ba9f4f12741cc4fa591b615da7d1c11707013e8622f813498eb149463a4f9f929e31d620e8c74994b2d5c5af8b5b169e32926c7cb5f10f936a66cf8da89db7361476d4e899af23a2274dcd991d3537b66b88dec9d8736147614de79ae2379a785cd1b1e1538066c28b2d18663802772cd751dc932666d18c989d7f35d475f4ebb9b1e3aea7cecd8f00093e6e6c984709f33367c5184f979b3e1b9a7cacd9f07cd3e4e6cc835e9b1336242634f919b12209a7c7cd8912013e366ba89e29f17364c4fe4f899ae226627c3cd710cb53e166b888be9f072bd44984f819af604b27bfcadf10d936466c880209efb35ec2e04f7b9aea20ca7bccda30a8d3dde6c785149eeb356c0f84f739b461f9a7b8cd8f10bd3dbe6c7815a9edb363c19a4f6b9b321bea7b4cd9910fd3d9e6ba84389ecb35d404e4f639b3214fa7b0cd9914953d7e6c881089ebb361451e4f5b9b0a08aa7accd8500a93d5e6ba86889eab36142ec4aa39546128a7a9cbcf01953d466bd81689e9f368c3314f4d9b46038a7a5cd930c913d266ba81229e8f36641004f459b0a026a7a1cd85086d3d066c289c69e7f36141354f3d9a02229279dcd8908c93ce66d283ec9e6f366438b4f359b0a1862799cd850f253cc659688b89e5f2a8c4384f2d9ae214ea795cd3500f53ca66c2874a9e4f367c0264f259ae20712791cb6314ad3c865f98d95129536f65f48dbc96232fd46cb87bc9e072c447814ac99b1e2b22747cd851d1d3b3e6c28ece9da335fc7684cab9af232aa712cd8f1c493ba66d18ee89a2b35d464d4d31972e34c2670ccf119c1387668a8e1c9deb368c77a4cf79aea33da78fcd8f119a33ec2c04e1b9b3e386a6f1cbe91bc53ab66a88eac9d2f314c74b4c97992e0ff278ecf1d1e3e039c1aa857e9e3f3c7c0e784350afd3c7e46583c501cd3c7678e8f1f119600940734f1f839e1e442bf4f1d81ce1bbc2bf4f1b9e363c742bf83f301cd3c7678e81cf04d215fa78ec8cb14ba039a78dcf1b1e3a232c38780e69e3b073c30b857e9e3715fc3a680e69e33361422281c1138d3c5e5f48d511b793c566cf83469e2735c45f78beb0d1e37b2788c15f12c623ea787c4f10c4d3c361e38d249e17363c4ca84b1151537666ec8dba9997366c40d4cb99a5a32e2658cc950b962de465882f9037d32f65bc8b6d197a0be40df4aa59af620ea64fc6c9172632da648cd7b09c53a0e6b8842505ca196a6d6ca7f17d20d3c6de4df79a6635e412c8df699a730bc4904dc39b86231277bc39b0f7133563fe8dba9907146447d87550f31382669183bf108d37fe6c48118952f2adc6e94c858cf20b6c2528c85152e2a446ff4c859c123212765c7df10aa0ffc7654e7b80520bcc0c58e4584663914069838d1cf60bf464184ab19aa1832733ce67037e07944cd80dd0bd2293c3cf84c51ded329e6538cd31b5931de6538c7705fa39ec5d9c38d08f9329e6538bb315b60cda568cca717653aae7558c0506962b44213820e9d570d2c755808f1d061664568842719213aae75586e912253aae4dc8ad0994f329c0538691031e0ffc42a87df073212742fd8eab037d33263798e4f813e324e2d28c558aa6387e3508a9b9536104c7338e1e994f22043af86c705722a1c1698163194e3154649838d1c9e245262acc5519922d6448a87b70e2612ec30e83f90d7e15ac5af8c9e994f31546648cd596b20cda62accc916be3152568c3b71d07193c741814b0de6027c2d285530d42387c5b58a9b082607944cd80dd0bd2293c3cf811715a13a0e0a586f3013e16942a986a11536104c0f2899b01ba17a4527879f176e0cdc0a586f3013e16942a986a100821dcc7418cd50612069c0fe89cd0a060d6a66aca2319a9387e0df8a9b082607944cd80dd0bd2293c3cf84c51ded2a6e020877307ae3a0a650cca10ee616fc5bb8a9b059d32866508b691c3d32865ba81be9d073a0c6508a951492387a741ccc1059d32063918c8109993bde5678ac71ded32be6578e83194d32be5b98caf059d329e6538b671c3d329e5b881be98eb329c63a4a9f954204d422f838105f23282550caa115372a5454d8a9f07f932be54a8a9b00c5324e5918c929947328c6578aa515223332651ca9d192e2832666ca4919693bf66088b5f122533065bc8cc0992f325c77e80e712c20e8277ecefd1196224c0734efd800225f41d04c97992e) (ReplayFast.packedGroup 6 0x2fcc86d90dd21e2437c87b8c1517e6436c86e90f11d0e354c6088c63174a2bd46de872f1fce14f45e78bbd17b62f247f18d69001640dc73e90d721f2039487d87010d26438c66f8cc716ea2de45e58bcd18fa3adc7d488b31d0a183c87080a51f4243aa87dce9115b62e7c8628dc1198e2de47238c7d19263ea47428fa5159e416487d8bcb20ea41c41888d9b1cf2167c7a088bb1df943ee57b8e48a1f3318c2a58b4f1b5d43de7308b4f1b7143d68278e2ea1e702947c450eb95a632127dfcbcf179604746484af59aa62ef45d28c6317b62bd45f990db21ba365460a8bcf179230446d2834f0d02404c7df8d0121d6398457e90d69d73152c75c50f19816300c877cb2121db413c71750eb8e46320470e8db921d336bc5a88db49e1b32dc7868f96a1cf3a2c82650e59f3a3aec2448b14a1c72b6c6528e911c8d43867d28e0d104a2e7c5679056a18b2dac65190c515262a6471050dfa096302c82750dd9f562d7c6058c111d61436e56d8cc8a1b3004466c87351ffe34ac5cf8cbb2182434286bcdf30092374a86acbff181a394c71750d39fd232b45cf8e5ea1a334ac7ab50cf992a43147f250c997ee43246dc50cd972e2e6465d50cb9dae3a64864cc3f1b692dbe25b881518f23982862cb752189369e6d38e5e9e033c045b786c30dbe05ba5b7cb6916de32d2863c4c30a3e3e1466d8cba9dcf34ac5ca8cab1dce1cf430490b2a18b383c66f50c39a9e41d2860c9e7213942fe6a7827f04e63b7683a8dc5197d369e8328ad5973e381a56ccad915aa325c3ab82391b4d39a62a58e689bbf2b746ad8dde9b9b35fc5f48dcc9b4f29240318da699bb35d466e4d799af23b72744cd9f1d113a766cc8e9c9caf35e46a78e569c0b35c46bc8e049f3f018c2848937141a0f7c7cf4c7580c6142449b86c3008e31d2773cd551dcd3b266cf8ec89d27148c6c28e929c9b2d840a789e11c993e0e61184f1063e3e0a79ecc37073629bc79e4f7595ba161c1708f74a17b30f41df846b1ea542ee5b0882f09a6393285ccc37105e1c8479e50b7984620bc27f8f82a16b30f441787c91ea542ce56e882f11ce3dd2798ccf3039a3cc2858cb6102423932857cb6101623932856cb610d323932855cc230d763e0a854cadd0b2e3dd2853cadd100a3dd2852cadd02023dd2851cadd09523dd264dcd750efa147c64d50a19a22326276fc8571dbd3af622888751d792cee3d18ab7167537f66bc8d57172634cc6b886dd0a1a23e46fe82be9dab34cc6bc85231da9427e5cc8d73060d42765cc8d730251368661c8da104f93a8661c8ea0a13730e46d08194a133360c5f6828aa12f2fb46c1897aa12b2bac6bc8400a127365c5fa80c0a1232abc6b784569cc72c74731508f962e36542b14b4396863684536508d9b2a2fcc3004abd9ae62af4469508b9a2635fc3ac5089987236844b65087973235cc26f5085979635dc3b2508397da360c31950819afe2fa42b7507f9afe2fa44c9507d9afa2f8c11a4e119b3a384283dcd9717ea18f283ccd9717ea116a83bcd6f1716150283acd331af2231a714cd791c51384e6bc8d331c2541ce6bc8d33057d41c66bc8d330af937d66b88df4a0df36545f98256a0db36545f9816a97f32fcc6ca877a9b0f2fbc6c38bf90fa936365f78d8717f20a9258acb151b1a2afc50a4d3199de0e6c1268d309c43018c28489370dbe3e7a784cd791e11357e6c08beb1abd358e6c08beb1ac53bf678d8e211df937e659b8b1d1bf13cae596814f12863caa835cb2d09e217e47955069965a20bc3b88f2aa0cf2cb40b08f2a9ac30e4c6b083ff0a85397e0df8e5f0ca93b1676281be9d973b2c0df5065837e0be41c05063837e13142af506183ba236c460505f85621f6c32084ea995b0ac43ed87bf19594176158864102693a9e1828ea7106d3aae18288371d560e0c3574bf797ee0c1282dc30507060c5a647c3d5007e201c45a4bb387aa0cdc6478bb29df30f5401f8c8f0e5938c671883d49c5f38bc1ea4e4f866e14647278a0900b9390e19b803f1c8611f262ac33709562eca723ce47066d33266648323066d324e649827102bd396e0af8e451cb53ade1248eb718a939ee16780791cf626040954e67859e1fd477c8e669c7f0b3c71f812aa0b3195408b871ea0af00cc32a4e779cee113a76bced7016d41563b780791536298422a50538ede298405d4e1f9c3e0de43b74e7980f239e454d4eb192263ac41074c7b922620dc63d85d09ca7394c48950519226013c047504f92b6083a745ce8b041d413601f84ab0e59412e01f88e9116933863c184ad19c141262f6810519c1411e2f68660a08b17b41444c59829e217462c4c17829e162460b4e95829e3a525efc14f09a22f7a821c4f103c2305a820c4f1023e2f7a691c4f10fa2348a81fc4f101fd40f6278861aa07713c4458503989e20f0a81bc4f1069940d6278875ca06713c422e503189e2118a817c39b0756305a6a3c39b0102351a816c39b019a348a815c39b06c940a61cd826ca04f0e6c456502587361fc2811c39b051d40861cd80c29657274406b8b2aa03f2744103501d93a2289a80dc58704a6351a80cc587105a2f7a5ddc5870ad22eea80bc587036e348a80ac58703493c8e1df801f1e45404e1df85f318b140461df84dd024d3dfe1df83491efd403e1df87d917752a8e1df87ff1545)))) (q (q (ReplayFast.packedGroup 6 0x2e54617912f05321f0c7ba8e1519163b7c7268e26a30b205473051838a1a3c928c0cad1187145fe04a817f069e45028b8c4851a9e1b748b8517da0ca3faa61ccc391d6d455e5f68bef014a455a669cb9317de2fac3648cd2a2f705fc7f35165a2ca25a2893cc2f224d45162798ea896332c6458b8f469983330476c82111f52451463e5179a2be29a47d0905d173e2b3c82b51779d3e132471b5175a10245ce6e28f5aa2e3168c73ace751d1d45be672916d956e41ea8b5cf971bf63d6a8b4cce722193f466ca85911fa233ac6495167a2be45628b2ce151f31458e6f2875aa2c32f845f38bef17d624845ef87c29ecb3d946458f4ca2bf2de48998ecaa2bb3ea48adce4718f945665348ac720b9455e3268d88a2ab2bbc7965153989e311c8a4515199c62ae47e8514f967e38728a6cce50471452e5638acf220545265fb913fa27e36e28a3cc951b822de48a1514595b63c6c72351439cbe2b0488251419d323b5c89fcb471b6944f6534905f1fd644ee5609056a2732ae44fd8fd0a26f36d46d7513597de2fac61788409ceb39d483951339f4e44c665385faa25f2fbc5f58c2f10ae210263acb771be22db4642cc8515262a6454e8c74a25b0034836512b956a2b3456587671e5a084c11c8f5f99ca41ea694cacf20ad3b3e7458e309cb339648198bed17d62db47678f55062234a27a5cc9318732b6c72350efa13a302460090eea16f4274604904f209537fe84e8c4518262d6c7348e86a13b2b6c6644d9197e22fac6b68f76a1132d3c5ab8b5b219141ee2b98fca98c342cc5428f8497b734cc6ad8b9310d242cc8518ee7150a41043d58f84988b3eac5af8c09181e3ac27adc27f20e13686619807720d53f2668690949c972eac5d48fdca22318347598b2322213af65fd8e30a12f339c7bd4b5996b21832802cd5712de40341ce8e2b200a40440038ebd212d3d465358f5095ab1a3c7c24c638a7a4202855cba31742348a806c96f20e130ee6038e8aa05318345ac8b1f1d162fec5d94c69994e3b62639cc7318d23e4a60ccbdd1aaa21a465b801119b243346aa886917ba32dc0088de920e630646eb850b20522a147ed8ed31af209fc86c8ef10e6a37cc47683bb12de16745e58c2318762fbc5b98c13201a42ac60c8c6318ba30b47b18319108a36aa855d0ab12ae168c56a8d7117f234b401e8cdc95ab3e4c5fa8ad5189e13a48074ad5a0123774802908315a940365b98d551bd241cc60c902719b240347258c4d189e30fc80790ab12ae07e42d18fc91a2a0ce46d04e4b97de37745f68d8918262fc45b98beb1aaa37a48398c191b6640a48138e6d19b240348048e4b200a3ffc7ad8c45183240a48048bdb17b2308c5d78bad202631846168f531a8e0ddc7bf907b00a228e46d54c45a18232ec62290ab03f242245f88bef03f2168c6c84f5b9bba362460c900d2012392c8028fff1aaa308c68a8f571eb6322c84e8baf175a0ce48098ea118ba30b46438daaa13b306483c909d1bfe42240fc8c45216d30ee6aa8de920e63064285902719b23f6c8048e4b1bba40147ff8bdb17b2308c7ee8ecd171e2eac61d8c37187231046248c3d1a8e42ac696895703f2168c5fc8ad51b22345484e8dff20f20dbc6c45083975e2eb48094fc9a01a3f24696837721063d2a7e4ccbb13ce36865e18da11f91420e3538f7e9ea733d461e839b053e3d4a622cc45188e3ed26ffcdff21063d7a6c8cd2d06ee3d2c6c888311b1241e26c8cdff2106364256acf631f260d4484990991b1138d67a68e351e2944a67d19129218a37047f59059136e2b52894d0631d8a3fa45cf89b71951449e3268f98a24b39e463e8ad11c8d448e71d8e36a2432e945d6911f9cbe32a270cd0c5159e2b1c72ed0631d8a2e7c6544e459c8a077c3988e5c95372a6c00685731c31446e36b8197129a355488c835d223544761ae8aa4a23732ac69b839d1d822a9288cc62b1aaa253483a8e7f1975434e83290d2a0b72b6c6648b5b16ae2d3c5fe8c43189638bc73b905b1f59445e73b905aa22b32945af8b5b1d66413c6029113980e43967438e529a3f347c87251119c622fec827510f9e2239e2886cd091e91442e5e58b6b13de1cf483a90710622349a884cac7159e2d6c56d8e69220e332460a8e8721b9441e6e08fa51c1a44145cf8e5ea20b41947034e6996ae2d3c7344c53989e311c62990e91d2d440e82b8e06a203313c6238eb89f0741947c150ff9aae384a87ecbad174a337e7629063158232a27c1ccad1f063fa2871cd571bed43ee5d68ba515423b2c87ccfa114d2415c560905ca1ef2a4c54c8a491c413c367d28e0d20ca2eb45d28dc11c0e3e0e5608e5e99932b44664503592223cc286dcd211e6141b655b8ced1f953efe63e8eb71c3e082473c4af5977a2e7c5d28c6317b62fcc60a8bcf179230445b58c031aa62bd46de872f14fe3a947ed8fe71fc6408c66c8ef71ad214f47df906d194a436a836d0b720da0a9c81a83191ece427410b89051f9140d66a98c63177a2e7c5d28d5b174e30545e78bc918222f2c5e68b6b18061bac3fe90351aa6318c5ee8ba5174e30546088b6b18061bac3fe8dbd00161cbc7788e7d1c6640cc7c18fe71e120a9c3f08f0ca06b36f4005872f1d4a38cc81a90371f063f9c7f182a70a7a183c83b876112363e5c3b18fc8a1b71ff46178c63182a) (q (ReplayFast.packedGroup 6 0x42247308ca71d3546b665290b6a16312848584ca7985e304c607800b0e5e3a94719850b1f323e4c3eb84a11fcd3a6e741818d20fd44ae6c58baf1d06476c5af8bed181e2fbc8ad818d0326046c83f8c390016188c7878d891f2219340998c7b216d47965cf916718ea42746228c1323ca476c5cf916718ea03947418c2f197a44ac6178e8322662ebc8ed8c13181e2c046b0818d1a9e41fc764800b07223a948418e331d363c546c991b51b36468c7a5512ba38a478a8f2d089161239828e2d133160235840c685a320fe3b1e7638f149fa33f4442b8ca5216d3f465cf916718ea42746228c1321122c247304aed8ece31d45618ac522aa2bb448b8238a34f3a0c5ca8bef17d6469a559cd8b23b644ec63a8e8322be32545679057194a42dc56c8adb1c0e2acc7e891c503da09ec8a891e31fd635444228e9ca38b30bc7418bef17d6374c8e28dbaa38f3a0c8e38dd2a3cf304c84e8c4523ce44ec63a9089161239828f3cdff23b62b6456d9133228e30bc42b8e83227631d48af8c9523ce374c55a91e523b644ec63a885715b2479c6e99133228e30bc741912b23c6329c0058dbd1a9e2c046b051e5a0ae381c7e88b011ac2353c6de8ec900160e447528e332012142c7cc8f631f2619348ee4ca7985e215c7198f150b462c046b0512b95821d9c8ed8e83227631d48af8a69192a44ac82f91551e2e13840058e331f3219345688c38a3cf44ec57d8c7495b33a0c897cb950ffa465c14c912ea3672b1c8bc8c7515f637ca89dd15f1f4244ec8bc4e1d9be638748bc8afb18e938768af8ac11c3a46ca6eac8691ddd2fd65f98bf51f25456e568915a9d072d6c6ff91db19822c1c5638e831be642746228c13211239846ea913315b2457c534905d142e479c609909d188a3a1c65391db160a3302653cc7517261b243478f8903c638543648b93185e325456c8b79220a476c660915f14d22c345a78b57194e17ec57f8d6123ca422c68491ad20bd375664a8ad922be452a8f2cda5096e3c540fc90ca9d07476c57c8cc0a2cb4664326915717ba45926d4c6dd23c530664348c191b523a0c83a51e7a3ce476c5838cc0a3cf479c8f28dd52356329485b4dd5a3b62b648b38cc1160a31d28d5cdf3213a311460990891cc237b61958b931826303c5f78beb0d1e37b47c4873503c646ac84151e5a3b62be466051e19b9241d28f3cad922be452c64a5163972644bc6f2875b0d56402442b91631ec6477625a9092a35b383467f8d031a0e46b46614fd197e6391c7e84e8391da16747cc8f051f0d36a67158de9062a00446d48e831f312b668ed8cc115b22be46e951dfa13a31145af8c0f1ca239848c390b6a2b7387c56d915a95b3476c6608b0715b2477c8ed8add22f225ac63a8ba70b5a477461c51df9bfe476c66091df15b2479c8f08b91213a31146cc8da5174e2d7c60789a523ca39447308dd50d9247a48f58f371e96364c2cf8edaa3bb2e446c5909d188a47748cc8e609db73b6c8f151e5982642228f0caf91be52b668ed8cc123be2c1c56c8ca5216d2b6684e8c451826462c8448e60a3bf476c6608b0723bd3b9e4348ee69bbf34ac0728b95174e476c5538bef17d61ff419590b32146377c3ad90311b26211411283511f2637ac8f18f4b1c4e265448d8c391e7e41b4125894115b2393a73fce7f1955477e84e8c45174e476c5af8c0f23be394473091e1172a479485b91e70d9247b42d69199187147b684e8c4523be39848f091e516be303c72890b723ce476c66091ed196237fa8f6cdff23d72e9c8ed91e91e9642dc5cf8cc122be325411f8acf20ae3fac6848ce7020e3d228f4cd2f136646426eacba723b6365427991911a5e3d2a658cadd196226945d391db1a5646444d98f4b0836389c6ca86c9185e2e548cc82a718723e6416b83151e8e375c2cf8c9f067e478a658ccb11a56464420d8e270d9230bc89982a71f320c546eb8c9f10d22bfc6b05191972a46446ea51e7a3b62b748bc8cc1160a31d28f2d09d188a477c730918723c1478e56d9124a3c3476c6608af91be5477e6099088a3bb304c84451db994a3a8a8eccd3d17bd44fe5fb817f012a44fa8ebcd3f216547561398cbea3a72fdc3408611227d47460bf80951c4d473e6f98b931ba6182428690b31a563fac4de8107221d3b8e005903117263b8a8e6c6771b21472e82e8c74a39322cc6c451a19e2a3e5c5ee91a0a38f2fbc5f58c2f1242471614c87c31d4a385483f880b1f3145de71d91771f51470e7788f84a38317ac8ab51bf985a46f66b290baa3773dfc1c84ee38d92375477191b8a08f411c27e4e4d9c9a429a8dcc41b1c4d387682b8fa0967f1ac459f8a591a2e38728dbc68f09d23e247b48dd70a15458e5c988571baa458c7c951b1a3622fda8dac03d1ada42ba8d9cafb18e946c64ae89bf227d46be66d8cb6a35b3584434827f1af146ae70a8edea353332c78a51a78ffa33548cb8298a34b36ac83851a3932a3d028d0c2e51f11467e7a98d46a04337347b14dad96da354c6de8dad001640846f48ef1196e3e24692859d03f241c28cecd2f01ee377a8cdc7e1108a3b6e19f8edaa333455c05281911bae3e228cad19517ed465e7528f751a7e36f28cac42d0a6644fa8c9cb950ffa44bc8c8d0312145463e4ca8f3ea31b10b42998e26a31725744df8e26a313353c6de51878ffa) (ReplayFast.packedGroup 6 0x2e9c160823f0d7e0fe464a91b91cde1824286895323c6396439790b319de34bc69591cf1e963fac27989951d5233e47a451b9a13a311460990891cc22bf46f94f8195fa37cc7c0800b14fe3bc48188e7d1dee3e2465b80a523022f6c71391b9134a476c64a88690dba3fac8f189bd16322b5c8f251b9960635827c0d1331f023a0c5f491db16f2353c6de8cbf1da2322471386dd18ba317c72c91e29f032c0c6b04bdb97de2fac20d8c35108139367418dbd20fe34fc6a0853d1c4e106c61a8e4c9cb32b4c7418c951cb244cc6958bdb1f0139667f589bd15ae453472ad13123ab35248ea4aed9c1a32f28c8ce8323a244cc6c491a7192a37045bc8acf1cbe46445bc8c951b82469c6c48aed159e397c89986c90bd612146f98adb15ae395457b8d60a32346445c8919915da3a0c8e891711a9e39646f98adb15ae39528c8cd6123223b8c72c907f1a7e14f48dc519195ee37ca8dcd1b9232139568ed91e32302457c567905715a63a0c8e88b911b3208fc64a8c091a9e36f4005872f14fe0e447788e7d1dee3954813902b201246b47f589bd19ee45348f28d732262389c83c827f1eb609cc7be8c2d154a07e484d8d3919a242ec0428f8aa3cb3a0c29e8d4f23b62b4c5d380e5047e33dc6b9914d226209fc7ad8f7d1b3602ac8f28f44a29b33dc682838f229a3d22576ce0d197936266c48c9522be452a8eecf6323ba3e4a8e2c8691f032c0c6b04ddf95fa37ca8cdcdbd1a9e2bdc6b04c399f0e3c147cb4d89a34e42746228c13197a38346529089216e362474191db197a329485b918d22be2b3c82b8ad32266469c5c88ba701ca08fc609909d188a3a1c64a91870fc237cc8cc8c392392002c7788e331f120b947cc8f97185a366c56d8ad7169e466c7f58af71ac245c40fc91e31c9e3a626c4ce611b123a0c8c6915f159e415c5c88add047e32545f78beb16da0cac3fe8ddf2042465c6e68f931fd6364c14c84b51bd6389c6398c6d20fe1cbc53f90b320463bdc69f8cef1a6e427c7c08f489b132bf46f94f819f023414898d1311985393e688842b1e8a3d244a0914ca3371f848e4800b1c663a0c8c691871be62e447788f8905ca3e646168e271f2e366c752850b207a39f45d391db181230048d6919b1df6478c8ce8f691e96085c4ca8e4f033a3d028e4ce83231a461c6f987e1172241fc6de853d095e35047138f89185a0b6477890aca35b21a4776859d1f09469e8ed913b1d0642746228c13234e46b46c58c7512d61c044ed915b230247245d78bad031a188c6c490891cc147268af8c952296469c8d691db227631d44b5888523c61c0484e8c45182647248448e609b133a0c6098bed181e2fbc3268d8903221e844b48ea51c2a41fc770917aa2772b1c8bc51ada35a44ec5cf916718ea2bec6e94edb81263d228f5cead23d63fac67f8ce3137a3d228d6d1ad0ece37fa8d6cdff22762e7c8b38c75234e304c84e8c451d0e46b48448cbd15a62b5c76d91db173e459c63a91331d06304c6078c2f238a30bc74191db175e2e7c8b38c75156a44cc6098c0f22aa06345808d611a9e32fc576800b0e5e0e447198dd1236626940728ab523b6457c5348c9517e22fac30483611872245c11c85731f9641b46728f4b20be38946c9818316322aba8d9cec9210646cc2b98fcb20da33bc8e68f4aa36705fc11c8f99122e46ca8e2d1e302aa063458091c51ac205fc04a8d4f21062aca76dcb091cc147ae6de8ed1194f05fc75c4ab3872232fa8d9c64d23012abe79f91e58496393a8d6d1ad227744ec63a91e51bfe2abc8d9913b18ea3a0c84e8c4518262acc8e8908916123982557cc9522be452a8f2cafb1ba547268ed915b172a3a0c8e88155238d44ae859873c9d8f353c2d18ec71b792bb64fd8e83134a1d9c63a91db17da2fbc57691551ade460432683611b1206447528dbd1b4a45fc33f8f369d3705542d18f149567304c84e8c451566422474d913323b644ac8e491331d0647945ca8ba723b618241b08c3915a644cc3b38ab51d0645545808aaf122e358411c8d4f0ae636f470e8fcaa3cb39646a78b011ac147268e48e589d372c247304ab3992a37045bc8acf1cbd47260aa91e2a2573a0c6a78b011ac139666178e83172a36f4764800b1c4e40c420d91349c3b1cbc67790b2a36744ec63a8afb1be5469e8d391db23662ebc5cf916718ea2eb470e8d8b1d0642746228c13181e2fbc5f58e591d0642746228c130326479c8954e59a2b6063472c91db22b6362c5f78beb00161cbc8188e331e1e47246dd4e59a0fe3ab48ca8a35085a14cc73090831f860d8c35591e31b76275472c51a7994a42da8d9d1b3194a42da8d9cdff236638748d38ab3227631d470e909d188a304c0c990891cc13f466a78af71ac1469e6c591a7192a457c8a551a79d0646348d34ab3a36638747418a351565479e8ca8a351cc1387670e91e71ba62e7c8b38afb18e9479e6ff91e71c3a3f4474d8b9f22ce31d4741909d188a304c8f29195146a2c247304e9b994a42da8f3ce1d235b2e7c8b38c7515f637ca70ece1d235a44ec63a8e83213a311460991e7232a28d45848e60a35b329485b51c99b162eb45d78e8323b642746228c13181e12847f38ee1239230e405490891cc147265f68bef0c464722895d12b1b162ebc8ed8193023630e48d68133175a2ebc84e8c451826))) (q (q (ReplayFast.packedGroup 6 0x313c42b8c2f1c663e645808d610c9a34cc8ee83e32081464e695919299a7329475151a78fd237cc4a08f2f050e3cea8e4cdf322762bec63a4e758b4628a473a51db959e415a8c8c9950b3e3d028d6c83521b32cf47984dad9aa22e444348dad217e32fc86c800b1cfa46b2741cb5b1d0646448998cbd23b62c0c6b08d4f2392469c3478de300163bc47c48b9315fa37ca8edd1c923223a0c8d38c13213a311460790891cc2476c5c9818d0d1e3e2439a81e31bb6385463f8ee102fe420a6c4c68f1d5a371c7c451dba3b64644563909d188a304c8448e61197a44cc5cf91a71d06457c5348c951be636248c891a70d1e37cc65e91c922663a0c756800b1de23e1c4348af71ac1362682f8af71b12334c8008df3196637fc072823f23222b5c5698cbd194a44cc7418af7137a47146b0914d1b36353c8b95001a39246445d68baf1d06469c8ed8c131812303c5b6915b031a1a3c5c98de71f122f5c61a8735150a078c7788fe72002380c6ed8dd918fe353c6a48c65210a183a659d1912392469c609909d188a3a1c7418cb322a232047308b93031a1a3c7c481e31bb6385463f8ee1194d32ce7068cd3234e3a0c8ed909d188a32cc6f99151190239848d48c9523222e7c5bc910513f62ae48328fd31fd6338c78187af097e469c3478e83031a304c84e8c451d0e11144de91eb1e8e33dc1c88d971ae546a68f1917115ee39227e9c54b2322469c34791c91d06304c84e8c451d0e476c6048c011aa23ab40058ef11c6640f47c48f8717ba21a419f8ec923c63ae47e9817f1b4646a28a8ccd3192a46445cf8b791c1a44144fd90652392469c7418cb322a2377c7f54cd3a322469c609909d188a334c6529089216e39848d58ded1d06476c65e9133234e3bec607919118263a0c8d3909d188a3a1c6ff91332392476c65e8a3523360e440058e330d1e3bc47c48bdd1f320a9c8418b611e2a366c787915723023e1c81980e5047e2b5c5698b9f22be29a464a8b6d1b0a08248158d2503f22b1c5ab905f1c9e432a77dd1e322e22bdc6b04cd3a392464474191a723b642746228b5f1826303c8ad8cd3031a1a3c5c98e6118f63e2485b81e3232a376c83f502b9be647247418a35234e46440c6907f001638cc3478ef11f122f747cc88ed054e3c54752850b14fe36cc8158ef719b240f46048c011aa2306477d8ccb1ed235942e38bc3190e3d9c7508d371549377e3478ead00163bc47c48f87172621a46f98af71c9147268e48ddf15fa374a6efd1c9234e476c6ef91e30a1a2bf46f94ddfa39246445cf91a722be29a464a8ca51bfe46e40728ddf216e31448e28ac720bd47164de90b898a3469c8e49191197a44cc7418c5117261a3c756800b1de247147c24c51a3922bf46f94ddf8656377a6b9cd731efd471e4349072a393469c8ed909d188a304c8e491a723b642746228c13238e46448998b9f1d06469c609909d188a457c5348c9518a22bb46528dff211232f45698ad7047e03947308bf30d9237cc563905f15ee26f485c8fd11ac245346cd9172a38f456c36490891cc147268f18485211239828b9cde322e644c2628d1a7213a31146098c51239244cc8d38c13213a311465291c701b6422465e8e61169e2d5c8ec8c13213a31147438dff01ca46447418ead001639f46a890731b3607e4865867f2171476657b8d6098a337cc36490891cc13aee59e90da9fa727ec7419191234e2e4c756872f1fb6374455d8d99173e2ebc609909d188a3a1c8ed917f1dae32e47a58f21132a167c67591bf1fa636bc6288ebaa38f46448998e83234e32f4756800b1de239f48d68af71ac143b684e8c0918021a7c87651c9a34e304c8448bf3a13a31145af8c0f1ca239843f090b6a323469c609909d188a46445f9908919a647247304cd3a3b6456c5c98dd31d062fa466991c7185e1f0c818817f1bce37641b591d897e7476c8d3919122b61b246e9909d188a2fcc57e8e6097e7304c8444dd98016476c8ad8b931ba63a0c6098c0f17de2fac7688cbf17c612bc7e18f8917e637628e4cafd1ba546468c88c9522be452a8c8d191239218a484e8c45182646648448e60a333476c8c891c90b5a46048d38b911b1646628e4d1a7172246446c58e8323b642746228c13197a329484490b7231a47247268e83231a44cc8b88ad91ac22bdc6f94e4d9cc2240c8c08e4d00163bc40528f889c9b2bf47268df2a3932e946c591db213a31148f182090f4646047308d4723913d4e78b833f1bdd351e741918d17223c5c0058ef121e546468c88dfea17342746048c011e32413c71751b9a13a30246008f7d824a43b26d6cd51172212bc13990d91f092f6616c91dca39347240058e331d06463456c8df317223bc47c482e51f3230b47138bd9095e167465b8ea50a1629fc813903307221cbc5f48b7716da30046d68d251a9e3df48dc8bbd01ee00c485c8f9b1e46351c0558f529efb389c77b90231d0646345f48b7716da30047b1919d1ed22ef485c821718da351c84f8f7ca3733e4c8598f81842e34bc7cd4f7d9efa3d4a8c8d15f192a46448a54d89a3c645c46b0506f9b32364c2cf8ad11fb637445bb8bf116e62fac7a58fdf1c4a311c8375191a32244cc8d38b911b1208fc8ed915f213a311464a8dc116f2304c5769089159e398482b8e5f1f0242746228c1323b6422473091a71722) (ReplayFast.packedGroup 6 0x37028ddd1bb1c792df66068d24a1f72b6c78d8e46a39308442fd8fa7239229a44128e0d1f4a3a146638eca9e1b08442fd8fa71e1a43ec7424fb994fe32fa8e4cae12391430e6a78be3197e353c3158be517c6002c53f8e7d1dee430c5be8fb8a3932b1c8e451e19726143436e91e11e493e36682838f1f19336e53f8cbe9cb32f2c5b58e7d2066349c8614e4d9a9e3932551ca5115452d0e3d78f489b6332042a583eb1ca236c47d78c4318962d4473b4a9f94be384c7159066999f152c66751c9a3923a145508cd323b547268e48dd31f4a2b6c7068a9f168639645cf8cd31f462bdc7248cdb1a8e2be47334cdb95f643aa72cce59168643146e08b6b1f4a383454f8ad719b635d46508dd323b62b4c7cf8acf161a2c3c88490590d9a38b47a8906115da2be47334f519a0a0e3c7a851d78ffa475a726ce4d2185396656d8b431f4a383454f91c91ba639645cf8fa31dfa2bdc7248d4715f2399a77eccd321d62bec6e94e59968643147d28e0d153e336c56891c91ba63c0c72c90c51b822b3c82c8e2d22122c2c5878ce519e22b6c7238fa51aea2bb48308d0515ee33f47248d4f1e7a3bf46494e5995f2399a88ecbcf179644726a3cbe9172630548448cc921ba2f245e68dd31a9e378c0059041185e2bf47304ad9a0ea39361889070a3af32dc6bc91d7150946666c9880d233a324a77ecd211df93f462868fd09e7b2e546ad8c15179230445e68d2f13663cf47ba8c3d1da23f127e8cd4f0dba35e2576cbcf17962dac1398d4923aa29fc8118ef7213f324455280b9213d2d0e7d28e0d15ae328465791c916862e7c654910520c643dc65a8aed1e022e4c7e84b4395ae374c8d48b43195e328456b91a921ee32d47d28e0d153e374c8cc8af91ba54666733919904b22bdc8b951999e8e32bc6508ad7235243dc65a882323922e547c280111bd2466457b8dd2a33345cc31590c296872bec7804eff90c20ef42158b431dfd476612c8d4f1da53f4621f8e0d153e374c57c8af71cce3924315825917e7353c7774aed95f6374a704ce6b1c113146682856d1f1934de5ca8d2f136642ca727cb4f16ae39da692cc9d180e3ac47d54cdb958e336c8d591db1a4a2b845508e8515a247246e9901b15f2399a692caa11d0a47246928ae115ae2b446508caf1ba63d1c8d490f7196a33d457b91729a4b2a847338af91ba540ae7c28ef11aa236160058cbea33737047d28e49159e416277dc50d196d470e8e1800a9e5730cc3368f2aa3573fb47f48aa11d0a3e94706882521c22b0456e8e5f227a4312870cddf218a3fac870905e9bbf3e947068acf21a52bd65be8f66a037431460a8bcf179230445e68c031aa22fa47818d2b172a3cf47688c3d1f8a3f1c7ba901915ea406a61ecb95083630d45ef90a69e7b2e545e78bc9179a300c5f4800b0e5e29fc82090b31fc630d457acaf513663cf2800cced200133d65ca8d2b1aa22fa4699862b194e1cf46f48e7d210a42cc53f8c3708363b447e151db842217ec7d38fa120ba43847428cc71d96476a8c2d0dd182a3294844918521bd42d667a90b4986f30dc61e8fbc9d3730bc74d4d739cd232047d58b5f20a22d6c7308ea7180e3ac27a3cfa51c1a32a45678e5ea3d738b482c4f039f4a3834412914a9fa73f842e751a9959e441a655c94d0c5632aa653c94d195545ce7d28e4922e545461ca8fcaa10b30a46118fe09bb341847169173959e3b1266dccdb15f6374a8a6ca491f3d32ce33b90aea0030e547f85193963e323a7dcc3671549395e5b5894d1cad38267d58fc7180e3ac268ac94d1a2939fe5858b0f19e233b467e4de19bc23e6268ac51f0c5639fc68a4b4199da2d0266dcac719a62a847428fa51c1a2b7c5cf912f19a647248758b930d1e2a846508caf19b6382457c8dd29c13399c756818d1b12002c1c88ddb0d921bfc7789037207e3e143be81fb1c123ee45e68bcb1816183c6378e10991f412c306904f17f6323a551c30115452fd60d08db496832a841ca8ce11f9a199c5a08bf51d51472e6178f1497eb34847fd512fa0be43148694fa399523e8c8318e07218937566aa8dd4a2f31df46aa8ed2a2bf412c6529113a22630148275113994a2d7c5ad9113209d43567348c8116be2d6c7d58e6121aa416c753905099b747245c9868f19a62a847428adb19922b5c56f8ca1195e374c66d86c9193632d487b9107182a43748448afd1cc1336e6e98d8915f2399a87bd0f71c1d326e3be8c9b19b63e12669cb9f158e4172875cac715423a1456b8f0115be3284657910716d643ac65a4f01a1ee3c028e4ce1f18fa2b4456d8e469e4301146458d2d1e4242ba84ed09d227631d457d8dd2a13b3a0c84e8c4518264724669915f15ba45e46528ea2a2f345e4652908918ea254430390b7198246348978b091cc1457e741915f192a2fd4741915f14d22b042ca91ca97eb415c7d08e070cf631d28d1c80d2345334e8e48e8322be42746228c951826334c89d8c7517ea334c89d8c75239242746228c13232642245848e6097eb2b3c82b8feb194a422485b85270f0233047038d511a562fd45ca91d11b7a002c3978e332166182420d8ee11c4d2fd65848e60a0db003483651939d06457c64a8dc116f22ddc5b98857159e415c72f8feb2326381c899841f19822fa451a8f1700161cbc1c88ea52012142c5fa8fdf17ce)) (q (ReplayFast.packedGroup 6 0x327461b8b4117a244942148f29011a38427e7cc29184a10a2800cae10d7e0fe471d8a951c7e17ec7d38ecb14d246ac6ef8e931be632bc65090fd21ee32d47428ad1194a47248008b5b172647648b988231e8e356c56d8e4719922c0c7e78b9323b245cc686882319ca332455b8b43016a39dc3648f89150a078c69b8ddb1926475400684f31d56376467087af133e199c7bd8f1f14fa2c525a1cb9323b245cc686882319ca332473b86c91f122a1469b8c93020e3aac5a14fcf9f9e42f419587fd1f122a1469c90849f9f32047e7904b17262c7c5a98c9d222e3eb47468c3508364394753504b972632048c9904b1d72394c61a841b21ca3982800ce6716b6377c6578ca121fa43dc65a8a951d0a3a4c4118f471ab633946f98b9315a22b6c7238cc923922adc6408ca515fe45cc12c862b20923b4c7c28d3f0e6a2a140088c611a6e37a43fe841b192638a475c9013232634940b88107160e39842d191252002407280fc8231be62e4c69982590c56098c2988e031fc21cd44a98f24a03b1ebc8864fcf97260cac3fe8f89150a078c8598ddb1a7e36f42998a351fce398469250e582fe1b248cb8f89215e2a1464590b2a09330946148d330c56421429884289cd731047358d249c0b18ac12c882317261b247028df520921cd4714828d1d99464e8c9904b1f9e4392547cd4f151d41266f480111f9b208c7924fcf980e38e285ecc051c7143565c891d8a187208c7c34e93952a3a146578ca121fa43dc65a8ddf1e8e2e4457c8e6715ee47648b94ddf958e377c7d48e0f18f9473e8e78a689bbf2b846578ca121fa43dc6668a911e02377c7498caf194243f487b8ccd15222bec7804e93a1fa32bc65090f7199a2a547428cb515a23a4c6f98f4719ea2c048b94e93960a399a7acc4771eb23a4c890c0271f813b5673e8ed51c26009c8214a8f997e002c53f8e7d1daa384c013902ea22f2d2c5a98b25222d3aae55b800d19da3fc273bcb5b16ae2d3c6b98c43181a39dc75550fd842217ec7d38ecb235229a474291db1541377e6508caf15222a547428fa51bbe383456d91ed21ee3c0465a90fd152247b457d8f00a1fb2c0487e8e2d1c922a3c890859521862c147334a8f952a3a147d290fd23922c047248d331be632bc65091ed21ee32d45688adb1c8e33246728ab7151e3d1c6ad8b95161a2c3c5ab8e6921aa2bc45828b091cce353c85e8fcf1f9a41246708ff1203a407c7fa8ff7145e005431883571c12449413d915512a2457c8e6873d1bd2421453f8ab31ae547367098d9b1e8216ec4068c931a6e1cbc77f91cca1872f8c3158ce523922adc6a790c31f7241846f48c5115b218c489290918ae633828aac27b1a9e2d3c5678df322aa424455e89bd101a423c649852b1a6e13bc39e8f331b36384a55eccf71e7e3d241258d05157938265af8b57169e34cc732873d1c5637a484283151ae63a6c0bf8e08a1ab2e546ad8d3315a2391c66491c9156e2a546578a451fe22c145848d810ae600341d48e67224a324c86a8d4f0a4639944d98c2f02aa1cf47448fd71bca42146c38840a1fb472454a8e85160237cc6578ca123da43dc65a8adb19923eac5688e4719ca2adc64090fd1d8a3e8c8b985950c563fe46998b951ab6391c6728ab7148a017c7f890451b0215cc0068c51224a324c6ec8523136634bc6a590750e7a39f47ec8dd1210a30dc7f38d6d19613fe65788b051612399c6a78ff91a9e34cc5ca8d5b1c8e2a4c6c08a790ae600348aa91251926138473289b31a5e3adc39e8e2b1bd239f461b85451fb2374484284771f8e3b0c6b6905a9ff33f348248ce11ff228bc00a863118a237641398ae90a4642fa574d12504f645546b784e115d23adc6fc8cf70a5626f4406908f16c22d245a58eb923de40dc75789bb20a219345be51ef801638f25bece6116fa3a9a658cf6f20b73ddc30a8e70a17b353c5878d5b1a662b447238ca10ae600341d491251926148c7328d2f217e1cf41ce8de91cfa30dc85e905b1f8e35b47f151ed952a3a148d44ab3946a36f2637c51f00c210fc6aa91790c5637dc5ea839d1c063dfc637860ea39b47546ec4d4d9a56314c5574ccf9a9a333a557cd511da1314e5ca800b0e5e3bc48598609196d43a65a490e897032e0465d4fd3985e3f4c74d4ccf8dae32ea6d8cdb11692333a7b0cb831375315e62b8c4719a23d846295007950a374439a9007173b3ddc5ce8f6ea367353c7684cd187d61c8c6688e509f17353c7094cd1964a32747434d399a8a42ca8e4d1c91f5243ec63e509b985e45fc7f090798b9e3c52775c6231dd547966178b1988f23c9a8e7d1331d95445e88b8fac9ec32d2c5a991369d832ee456d8e46a13f3ffc760909ea15303f4045910298d7415c4db8e0699232f245e68d5d234b30d47f04c3d8ffa356c5e48c0b17962f346018c35187a3f84132895d0e7a1e548d24c3d9ab62f245e68c35187a410464590aca12f203484b511d979e2f2c5e68e031d8244746488bbf18d546762c88d5b1a5e34dc8ce90a9187a1d6c8098c671ec139665e58e7d1c9a3962647cb21191d3db67388f6c9c1f2b6c78d8e46a1ef43dc54e8e0e9dfb3c6c56d8e469f3f2e8c5d090f7196939963158e4c9f5b3eac7d68e6517f638ba761c5231d863a4c8674d479a9e2eac5d4818d21ee32fc65a800b0c5639f47264da79b4e) (ReplayFast.packedGroup 6 0x32948e48e771f4e31f47d490fd23da2a446ef8f01152a3a146578ca121ee32d45638f47239e472478591c921fa31f46268a8f1cf215cc7d38fa923da2a446ef8f01152a3a146578ca121ee32d45638f47156e329467290911fe218c409b835715fe343463e8fa915b633247338b7f192620347728f490dc239a422291910d3e3eaa785d1ab0efa353457f8e669cef45cc73b8c7d17223ea46578ca123da43dc65a8a95104609643158e931cf24764733854b15b6332467290910c62199c7698f851a7e355c54290b31a6e36543fe8c931e16203476b8c8f221939de8bc91aa991f05c464751d9972247625bfc53d10462e4469789b31a6e3184298872f16fe26ec632907e951f3e9c63e8fa921fa47b45488ddf1e022a547428caf194243dc65a8ac71e8e473c8e48603151e3e9c63e8fa921fa47b45488ddf1e022a547428caf194243dc65a8ac71e8e47246868e770c06208c5c8850d1e4a078c6ed80111cda1cd47018a850a7a3b4469b907f1a7e324c63290b31d5626ec1a181531aee2e1c89690949cef2bfc7334a8fa356353457f8e66989b39bc8e44ddf9bbe2bec6f94ddfa1fa3e9c63e8fa9158e2a5474291cf1bbe46ac6578ca123da43dc65a8c4d160a399a626cc4f1e8e313467a8b0122e5377e8e490fd18fa377c73c85731f5232bc6508fa723da43dc65a8a951d0a2adc5638ce51fe20d5c5809173151e18ac13d8f470a7a353c65f800b0e5e39f469b90711926366c4068f40951f2c147334ddf98fa3ea487e8fa7152a3a146578ca123da43dc65a8b0122e6377c6248c4b0a7a2a3a6efcb051ccd383e315853d1cca353c1ce8de91c0629fc4dd8c6521013e9e7d38fa91c1e31f27d3cfa717522eac6ef8ccd21ee44cc7658a6919a62a8474291a9958e46a25f9cc351aa214cc2508f170e5e29fc85d8cd9191632ea6efcfa71bbe3ea463e8baf15b6391a875cd6b20d142f642b8f149bbf2b1c6ef4c8fa17a323a76ec18d1db9377e7d38bab175247b487b8cb51bbe130c54a8e8515b633247d291331d9629a45cf8ca523923e8c5a78b571b6a43ac6f98b9317e637cc5c98a951d0a130c56d8cc923922bfc5818e67031a39dc6a38df317262d5c6da8b4f16162c3c56d8cc921f62adc6788ce51a1a45bc67e906d1f9644946808c931b020ea43018efb03c6376c65f8d3f200e19dc6d78faa9a8f351c8704e77831a37cc5c98bad175e39dc3648f890e6a2a140f18e031bb62e0c63f8e6b22f52fce724862b04b245e45f990e11cce2c1c6fa916f224a14348f08f251a7600448248de91c52168c0d180271a4a40ba6fac2590c5637cc73b8df50e6a380c7e78e6b1c0934966208d249a8f1df48154d259b5e34943918e60a1d73e9c5cf8fa31f4e2a547428ddf17562ea48f690f7196a43ac7d2818d1dba2bdc72450eb95f2399a6efcac71bbe3e9c5d58ba923da43dc65a8a951d0a44cc7658a6919a643ac56d8fa523922a445cf8fa316022c147248e671cae43848b78d472249377e5638dde991f323c8c94ddf9f4e2a547428b9f1f462eac5d491ed21ee32d46ef843f22663b2c5348cd321d62b6c6648fa516022c145848e491cce39dc3158d4f031a32fc0058a7f1cfa40dc8388fcf06ea0a34735902ea3db2b1c8f64fab96be2d6c7d591131c5e2fec5fe8bff1d0e3ac2805cce51f95377e7d391331d9629a46698afb21d539ae5ab8b4f1cd53e9e87e8ae11f4d43f67078c7d1f5232bc6508ac7199a43f487b512d9b363ca27d3d0fb1f4d3a4e2868e929f5f297c4bf8fe49eb311dc30184850b463d640ae8f289f4f31f47d48ac7152a3a1456d8caf194247b487b8cb51e8e1afc1fc8e3b1c7e17ec7d38ecb14d2476c56891c9156e3ebc8d58d2b225a2e443be8ddf18fa3ea454a8e85158e3d1c6578ca123da43dc65a86bf07f238ec71f85fb1f4e3b2c5348faf235644b45c8917915ee45ca6efcdf3104645e46298f8518c245cc39a80111de2365430487fd068626cc253841b19b239b46ef8d2b1ab6402a6efcaff1ccd44b663e8fa9158e2a5474286bf07f238ec71f85fb1f4e3b2c5348faf235632bc65091ed21ee32d45488f01225a31f47d48ac723da2a4457d8f00a25b44b46f98f4715a233d45809172a25b2c147334faf98fa3ea45638a951d0a2b6c6578ca123da43dc65a8f4723922a447d7916f224a44b47808b910c06377c6f9850d10463c945428d3720da324a6efcc7d1f522b1c8f68a9515b647247d7916f224a2a448968f011bbe2b1c54a8e85195e32848f690f7196a3d1c86a8af722e5377e57c8e66a25b31f47d48caf19422b1c8f690f7196a2a547428f47225a324c57d8df3160234dc8b9873d1cca2c147334faf9f5e2b1c6ef4faf9c1e31f47d48ac7195e328487e8ccfa1ee333276ec2590c56353c76e4ddf9bbe3ea487d8c7c9ac7358c8345001a1ee32d2749cf25224300446eb8de91c52068c890509199ca2adc8484ddf95c247246ef8caf194243f487b8cb51d2640043be8df317262a547428adb19921afc1fc8e3b1c7e17ec7d38ecb14d2476c5688ab71e8e356c695882318c2314c7c28d950c121ff41a189b3094e106c39a80111de2380c8018cd91cda333c805907d1706404c6928e4f1f5d2e0e6148c250121402e80590091bba380c7238c931aa23c5c7ab8cbb1b262e0c5108b8516223e447e79013180e))))) (q (q (q (ReplayFast.packedGroup 6 0x2e9c7238c7d1f523a148d58b9d218a37045698ad71722356c6648b5f1792302c6088bcd18063e340ab916f16061d5c57b8df315da47ac4518fc91b361a7c3d88e2f209e334463d86c921353e3688490c4973b2bfc7334bb79e063ea487d8c7ca0b3431482c8dc0a3373d7c87e90c5198e39248cd8bb722ba3a12781ccc71d0a3c0a560cda51e293e8e7d18fa921f631f27d1cf5f1c1a20945348cc921fa43146638ad11d0a46ac723919b1f4634345ba90fd198e3a147818b91218a37045698ad7158e2b4486e8c1523922b0411f8af71be614345ce8aed1926339c8368757194a43c48f5838f1f1a3dec05a90df0ffa34341c78b031ef6364c8f39020958343f46638e85221243127d1ce67218a2bfc8cd51eba0c22b3c8f54b9d9a5e26cc79e82cd214a35048128e811739416682c8ac11f452dd656d90fd16e22dac65a8cc716ea3d7c706882514d2476c5d78e4718fa3ea46698c851cb231348e790fd198e476c5d78e4718fa3ea47428ad7173e2b4c3ab91c916e22dac65a8b751ebe38344128a6919a6321455a91db21fa2ebc7238c7d1f52331c74290c50ece442255acafb16022c248ac8df31aa22fa455a8baf1c8e332486e90c5182a2f245e58bcd031a3ab465291092112002c75280e50fd2398473e90370a1630bc56c90710f16098c82091251b3602342128d9d0c9a35bc5e383e304f63adc7c98f2d1282437c79d830b1e8939665828e66989b43f466391db175e391c63e8fa916e22dac65a8b751ebe38344128a6919a6321462690fd23b62e7c6638baf1c8e31f47d48e8516e22dac65a8b751ebe38344128a6919a6321466490dd16022c248ac8e591a9e442c0058bad175e3054608818d211242048bd8e60989b2c14733517b812a45ea749ce2d1f453c0e78190c4a3b743f47af8e0d104a476c8a590c4a3b73d7c706882514d243f45b88b6b196a331c5ba8ba715ba391c63e8fa91d0a476c6428e93189a2e945d38afb1ae531365828e669d2743f45b88b6b196a2dd47af8e0d104a29a456e8ba71c8e31f47d491db190a331c7498b051ccd35ce80d8df29ebf43f46638fa51d0a3ea463e8f1b1c8d3a4e5f490fd199243748628cc7182a2f245e68ba71c8e31f47d48e8515f637cc5ca8b011612466c6a7910b1fc230bc8448e609e1735a47de51cfa39e3ea487d8c7ca39f473c8e490fd19922dc45b58cb5218a331c5ba8ad11d0a391c7d28e0d104a29a47858b9f19a632146c28e9321fa331c7428f0b16e22dac65a8b751f4a38344128a6919a62bec6424e939d262eb486e8c15179e2f246088bcb179a2fa46a88f5f20da324c6969089031a3ab4005872f206e3f8c3c58d6d1fce0a9c5848e609ebf44248624e93960a399a6c2cfa51c1a20945348ac720bd3c2e87e8cc71d0a3e94706882514d2473c5b88b6b196a2dd478590fd198e3a147d28e0d104a29a48d58afb15c237cc56890fd198e3a1480d8b051ccd382e705860ea39f473c7d48c7d1e36391a8e7d1cf1be643f45b88b6b196a331c5ba8e851f4a38344128a691b0a334c57d8c849b0b43f46638e851f4a38344128a6916e22dac65a8b751e16473c57d8df2a39f473c7d490fb18f9473e87e8b7116d632d46638b751d0a3e94706882514d2473c6698c85160a399c5cf8d75031a2c048ac8d4f1cb236128e7d0fd198e3a147d28e0d104a29a45b88b6b196a2dd478590fd198e2c147338ae121fa331c7428ad11aea43147818b95239e2c048cd51cf982a30446a7910b192239647e1800b1da145667d28e491ec32b1c7d14f0b990a2b1c8ed50fda1f643f27d3ca85193d383e4de910ca1fb44cc63e8fa9195e328487e8b9f15be383c7d38c7d1f5247b454a8e8515223c2c7808f611cce43f46578ca121ee32d48ac8fa718fa3ea48f68a951d0a473c5488f0b1e0237cc5c98f611cce43f46578ca121ee32d421f8adb1992472455b8c4918962bfc6ef82590c563a4c73c8f5f1c0a2c1c6b95159a1c231bc57f8dde9c1f333487b8e0f1d0a2a8476591589c1f2b1c8834f0b98fa3ea454a8f61160a399a7b0cfa718fa3ea48f68a951d0a473c6578ca121ee32d487e843f1be62b6c66491c9156e2a446258f611f4e31f47d491ed152a3a148e790fd195e328487b8cb51e163ea454a8e8500c232bc65090f7196a10fc56d8cc923922adc6258b011bbe353c3158e0f1cf23d7c5848ed11ae6002c153903713753c2e8708e571602377a7b0cf0117263b746ef8c671f0a3e243be86030d92438473c8f5f160635ca633c061087e1cd40f18e031bb631fc6338c651ec23dfa8b9cdfb1e4d473e63e8fa9152a473c57c8e669cef037c7c351cf98fa3ea48f68a9115f63c0487e8fa9195e32848f690f7196a2a547428af71dba377e7d28e491c3143868998ecb14d22b1c87050fd98fa3ea487e8a951d0a47b45488ddf1e02473c73b91731be631f47d48a95158e3a147a38caf194247b487b8cb523b22be47334a8f972245e273bd1cf15ee37ca68fc46d1a3d473e87e8fa718fa3ea45638a951d0a3d1c8f68a911bbe3c045c88caf194243dc65a8adb23922adc8e78c49189639dc8368c931a5e26cc5478e6f23912a3e4118c6123563d7c8928603151e45cc3158e9298c32e443be8c609cef43f47d38c7d1f522b1c54a8e851e8e47b45488ddf1e022e446578ca121ee32d48e78c491896) (q (ReplayFast.packedGroup 6 0x44347334eb7a1be408c57c8e669dd7371483850238d1e2eb45d78c15181630445e58bcd16d6300c0c68de300161cbc53f83911cfa40dc81e8fe7204636cc8388eeb0c1e44742748d9b1d6e0a9c8dd8e931b56421c6c9880d178a324a7c8d0fd19922edc7af90c5173e331c5d78e4718fa3ea47428d851b6243748848ca515a62b5c8e4912522de1d5c3f480e516ea37cc7c88d5d0d1e37cc60a8bc9181630445b88bcb179a300c0c68de300161cbc7528e7d206e40e481d8f0f207e142c83a90710c1e36346cd8d9d21ea31927c8caf91ccd43d64de8f1921e9319686f853318ca3f8406d8f911d6e3efc4a089e91d263cec6c98d971ed144267af90fd218a331c5d78e4718fa3ea474291089f23302c5b581331f2246ec7b480b32131319661f8bdd185a319411e8e10a1bb36c489290fd1ebe2e7c6638baf1c8e31f47d48e8515a643146c28ad715be2dd45db8cc921ba30545e58bcd239246ac7338c991a62352c6ab8ca521e23a1c88486cd22de1d5c67181712252437c7169061161a2c3c5a78b571ea236bc6da868f00c23bcc79c4ce3847e44342158b4f1d3134c664c8f5f175e391c63e8fa921fa331c8e48b75176e3a148628b9f1b0a36c48d58e67224a2b4c56b8cc921ba30545e58ca521e23a1c69880e522de1d5c671817121be0cac5a78b57211236bc6da8b071cc230bc4df8f091c560c5476f4f09a0e23c246cd8e9908563a4c75b89d70fae2f3c79c4ce3a1fa2eb45d78ad315ae4724892916f0eae2694072823f16ea332460a8c111796338c3648ba7185e11144de8b6319ee366c55590711e7e38ac401831515823cda5d3d0df174e0c5476f8fc499c72ebc7238c7d1f5243f466391c916ea3a148d58e67224a2eb46648c15181630445e58c0319c643f466490dd182a302c60191c916c63df48448e6099c7437c1958ce320e22e9c28581871f8a36ac27482e91f263da42c88d9322d2324a698d10921893bce7798262979f3c147cc4e93841225047a24ba79bae2e9a671cde900222e9e3478f3997263f461958f8899333d7c5d78e4718fa3ea487e8cc723922dd45db8e85218a2e7c6c28db12356399c5c9912515a62b5c6648c91150a1d6c64c8d411a96355c6528fd1047e26948b787571e7243f47af8b9f198e2ebc7238c7d1f523a148e48db1218a36145ba8cc9176e46ac7338b9319223294542817121be0cac3478f889e733ce45d390df137a443279ccb93192213d45428bcd1792357461a90411e720cac3478f889e7343c461f90dd182a437c79c8445137a2dbc79b8d952159443667b910d071e338c8308e9299332e4c64887950eb61cf45428bc9179a357461a8fbb20822e7c56990c51b0a2b5c6058bcb180641c46cd8ca51fa208fc072916f0eae326461a8d5d179e2f246b28fbd19de34c433b90ad04ca437c0b88e0e993336ac5d390df02e22d8a5d3c6c9172612844ae8f89178e3e4a5b1c445137a33dc5558f449fa3442486251ab972644945698ad7175e391c6648c151792302c6088bcb179a300c5f48d4f235603948b78757194a3f4466291b300163a947788e7d207a4104285907112a630bc0248d9b1b563e2434089d7178e3e4c75b90df041225044de8f449fa3353c6488fd10e5e05fc6de4bc58d0235a44828c86998b2fa45c98bad175e3f9c8418a850e5e331465f8953178a3e228d5d10921893f466a78c0b1796300c648873d0e5e1e548388dbd0c2236aa6d8d0fd1ebe331c5d78e4718fa3ea45db8cc9179636c45ba86dd21fa2eb45cf8cc718fa3ea474290c51b0a2ebc86e8c15179230445e58bcd23922e4c7e88e671a1246ac542801119223f9c6f48b6315b238a469d8d3f1a82355c6cd85a31fc22e9c3718049073e401c6498b4f16b642247438e612196042c64c4ba7a21243126d8cdf31b622be47334db19a9e39346e28de2a3572e4c77d4fd197263f427afcf5f1c1a209453490fd218a46ac87e8db1218a3d7c7068825229546ae89e91ab174e457284fcd691c6931ae4728c6a9b6336c411f8b75176e43f466490dd198e30545e48c11179a47245d38d5b174a2e447238c7d1f523a1456b8ad3213e43146e08ba515a62b5c5d38e47172208fc5e58d4f1dde44948b787571e7a43146e08d0515da47aa79ecf3d218a37045698ad722de1d5c3668b0d161e3d4457691ea9e7b37cc79e8aed192647ac1c79096a13f399c652909f1a122e446ad8a1717922f2c5e686dd15f237cc28691d721be05c4586908b1b4a3f4c8c2509fa24a45bc3ab8af91be6427c5c889bd21be0cac8ce509fa112427c0b890df0ffa2c1c7308c2f198a410480c90a3062a34fc76f8c3d2025427e8628dc1182a2f3c5e48c1117962f345b5910d19ee33bc673838f160e324c8f58e611a9630bc6629041213e3ef437a8d6d202545ae6a5916a9b6343f466490dd16be30546d890f11cd23a1a8cecd99174a2e9c60a8bc918222f346c9880d233a324a8ebcb9123ad3bbe6a786dd1fa239347778df31bd212bc66d4bb796ea43f46638c15179230445e58bcd23922edc5d78b9f1c8e31f47d48e8522b22bdc7d18aff1ccd3e8e3478df317262fa40c68c6504c6254c7018cc498cb1a3c0c68be9175a2ebc7c48735150a078c7018fe11bb6183c63f8c6518ba3f9a5dbd19b15c243f45db8fa3224a3d7c706882514d22dd487e8cc72392) (ReplayFast.packedGroup 6 0x2b165628ac3047136266d88f191b12304c84451b7854e46dc2748bdd1bc23da2590cf1b1642315461d8e8b180a452481451039e3640a2748ce91220542a674890a8a1f33a4487c512f9d9644ba664ce3919913d2e78d8f4aa27b3a4489e514b9d22452a721cf1b0d7e390c5ac904c97673c6c5d94e619cc2394a7f6cecb1fd92eee78d8bba9f6b3c6c7da500f9e36403a82bce9120ad44ce8998d6098b33c6c62c4fc39e363f0a7e3cf1b1f8d3f1678d8fc4a0273c6c8094fe79e363f9a7dbcf1b1f6d4176765905c9fbf3c6c7ef4acd9e36315282fcecb20bd3a1e7438e5299af3c6c66b4d899ca63c6c5bb8b7316062bdc57f8e611be6330478b872f1dc636247ef4ac3992a2de45618acb1b4d2b1664a8b79158a2b346d3507b956e41ea6c4cdf31726362278ccca51e323a8c8ef8aff19813c666d8833f1e3232f28bfce531d0e45fc73091d318f144fe89f817f012a43a278cd13316be304c6078d6116b63c64728913f160631ea78cd1331ca633246098b5b1d0e37fc0728d6118123a8c8f1908921da37347308a3522fe38e457b867f1ba63c6486e4db19b9a36c28bed1e922f9320664a8feb16f234a26f5cb4f16ae432a6e6cb0323bd47a67418c9516f2022c07e8da69b6336c46528ea2a31b3a0c64a8b79136e23946d34cff992a2de48d48e8302e231a26d8d1df194a394c7418c951b822de45f78beb1b6241947f58d0d19fe2e4c8c68cff192a2de46d890651fd643bc7418b9f220a022c4db90b723d233028c6d1471cbe2b7407e88e5216e33043fe918d232e373481091870532364c7308deb1902389c11f8c731dca387483f51dfa266358465e51e99ca62e4c609868f1bda06347c48e6103c646546ed8c7e99ff2bdc6f94db19b62394c7658cc91e36304c8778e0d211239847438e83192a30246078b9319fe2bdc6e991e9175a2e7c563868f1bda417c7c48e39150a078c0b88ddb1c2a3304770818d1fce05fc63f51e99d2232548a58e531d223c6c60990891cc237fc11f8e83192a2b3c56b8ad323d2415c7a58feb19ce41b411c91df19923a0c60491d1231633040b88e38a3bf477c05a81711ef633041c78ee31ca936c657b8df298d73a447418c6b192933fe7658c9519fe343c6868d07198245fc6de8ee3158e417a75dca811d7543768278e2e9ebf19b48344da1991a368254fcd571ace2a7a85ecc2f21793b6e68889511db53a766a88e9c9dcf09cc840501b9a320c0c1d48f309e070ea4781519b95ee374c55b907b19f62f22781caf71ba52b466728fca96333c945ee8b18a2b3348459c88bb1ddb04947984c91875233b42798d211d51358e7ea8d62998b3554839514599da00348a24dd5a2de38da8a2cd1b11de4512700c6031c012dee7c48b7b196d30766438c1d1e9947267c18a7d077a3dea5e6c77d1ead2f2e7988af395e63f2a5e4c1c121b12efe4bc8ef49d2f1df47c34b11a1020eec8384b2984b218ac71450359672346481a4e219aa61bac6de4e81985a3e62812d0251d0239c47124f0199463c028b3d09d18ea2e7c8b3502998aa18348148e50953b353c7059080952741346038e8a97733a4487c8ac715423a147a34c8996f2353c5f48b9f213a1b745c88cb703c6376c7688dbd191232fa622cd4f21661cbc7684e2f99923acc5ba8c011c5d394e1f58e53180a33246228b75209e3aca729ccc9188a2dd47598b5f1ca53b2e5348e919d2244cc7654cc995b6332289dd13b16e93c7662b860d1e3a2ee462a4c57989e315a54cca991526292454e8e20964f2c8c5538b751d662c9c5948b111d2e2fec3068e3096232c9c5948e97209d3a466528e9098233a445af8c111ca13a465bc8e9116e931b66368b109c8f328c7808afb1ba52ebe6578ca1199d43ee5638f46a2232bdc6e94d29a2663b2c694510796ea2b1c5678ca5220e444471f8ed8976f39a488a4cc796ea3e947428ca522213be677c904d21fb2fec7454b7595b62dd487e8cc7176e43ec5d78e4718fa3ea47428bbf21fa331c87d8baf1c8e31f47d48e85176e2dd45cf8bc917962f348e48b931baa35445f48b93182a2f246088bcd198a32443978eac998b3314557800b2082254c6c44dd59cce2bfc6ea4bbf9be62efc6f98b9f17963ab40058e7d1dda2bdc8ac4bbf95f2399a75ac0611d692ae655c8ce920f53d868308e2d1ec137568ac8d551dda21a46ea8d790e7a39f45df89531fc221ec6a18cbaa1f743f466390fb1d0a3ea463e8f1b1c8d43ee87e90fb18fa3ea45688f02a2070b7412e910295a343ec63e8fa921fa331c568919b1cce2be46f9519b96ea2b446f990fd176e2dac6d68af723352b4687e8bb716ea43ec63e8fa915a2331c5e591c92036399c7738aff2335406e5d2901a9ddf2e447774bb7a1fa331c5db8f5f175e391c63e8fa921ba37cc6d88d4f15f2399a6d8d0dd1be636c489290fd1ebe2e7c6638baf1c8e31f47d48e8515a643146c28ad716ea2edc66491c9221203948b78757194a3e4475b90df21fa331c6058bcb180647240b890f51cce366c7758de2a1bf437c8118af91ccd3ade7c88bb71ebe43f48628b9f198e2ebc7238c7d1f523a146c28db121ba44246528ad315ae4724892916f0eae039411f8b751be6332475b90fd198e3a145cf8bad175e30546088bcb239226f45b18d9b20e21cf41ce8de91fce29fc030911d2366))) (q (q (ReplayFast.packedGroup 6 0x2fbc84e8b9323be2ddc5b98b6d196e35544348c9f1af21cd40088fff201e336413f8d2b235e430465d4cb79f0e372c7418c95196e3b8c67f918b230d33fe6e68cff05ba415c7f54ee3992a2de48d48f8718d132de64a8b7923523e1c89e8c6b18d12f9e7c38dcb185e2fbc84e8b9323be34cc64a8be717c22e945d68c571fc23a8c5428cc1196e31ac434913c9f0f372c617909d1726477c6998b7716e62fa47c38dcb23be427477191d123113e1e7c3886920822fbc84e8b93175a2fac6e58bef213a078c6ed8e8097d71a3c7c45041a152373451a918900161cbc8208be71fbd3e1e5f48dcb185e2fbc84e8b9323be34cc64f8f87150a2f9c7f04befa13a1b246e54dcd9812373284ecc9516f242745d691a923be304c6078bef17d6372c6178f1910ae37c46aa8ead160a459a756cc691d5a063451a8ec900161cbc6ed8fe7206238cc81b8939094244d478a8f931b762f545e38bc31cde098c2468bf2a1bb20d486e4df19e32372c64a8b79213a46a47418b771be22db48dc8857185e2eb48ef8c13181e353c6f38a351d921cbc53f8ddb1d4a3b1c7f39027127240f425091b51f2646fc25a8f9aa37331a48dc841f136e3fb464251b9a13a2e7c7418c9520ba417c3038c749e33302478c91b9194a3a8a8dccdcb23be46e473a8c2f18262d6c7438dff01ca32545bc909d175a46a4741913b194a478c63a90b70a4e31a4756800b072238cc8778f151b3607e46f5867f21722bec6e94f199e3237366528cc89b972fb460990891cc146e68dc8ca51d4546e60aa91df1aaa304c5ad8e871bfe039464a8b79213a2eb48d48e83227632948f18c75216e149c6348be91d5a002c1c890ef2372366c0fc8deb0cfe42e457d8dd2a37338cc73e8c2f1a663e5483888ed0506374c0b9904097db2d6c5f68c952296329475191b9216e372c6e691df1826303c789868f1e721cd40f190831bb646cc5838cc09b9b3294751913b161231d26f3d1df1a9e063465f51619726477c6998b7716e62fbc5f591611242379c14c868f1775372e57e8df29b63372c6d851b9994a3a8c89d91b9161231d28dccbed194a3a8c8ef8c9515fa374c6f991b915fa37cc5f68ca51d4632545838cc11b9a452a8dcd0a91bfe2b1c8e180e520be353c6f1800b1de22b5436e91e3237247126e6cdcd23bd2fb65f68afd1be52fb68ef8b9f213a32e46528ea317da2fac5f88d9b2372478c28686dd1e523bea5f8cdff194a3a8c5f88f4b18122f6c6648b9f213a477c622841b177a389c8cb80e523be2e7c84e8ea3181233fc6a78ed11dde3a8c8ef8b9f213a314c8e28da89ddf374c77791e322b2413c7175197a32e21a48528d4d160e3302622c39f01ca32947518bf11e9630245ed8cc923be2e7c65c8c131d0e32546228d4f214e322c6958acf20ae3fac8cf8c35215e369430890a11bd5467e7138ed1001640c48cf8d91238a254c64491e29b232bf46e9519f973e427465c8ea317de2fac10e8841238a14348f14c45960e3302852cafd1ba5465e5cf8c951fd62b3c82b50afa32e42ba853d1df1a9e32e45d28d5b1a662ddc85390a5188a376c7139189197e316c139919e97e330246528bdb199232e47518c131d0e2fc45f589b31a5e36447ba8cc109aa20547128f771b2634046b48dff1bd60e7c6858f7897b72e7c84e8cb9194a3a8c8ef87fd06562f6c5cf909d23be32947518cd50dba478c6048d2f1e9637fc8ac904f1c5d2f6e851903117b6389c6228b07198133565cf909d06561ff48ef8cb9194a3a8c6048bef17d632dc54280111bca34dc8598de919aa3d2c69f90731b3637fc75d904f1c5d37364348dcc9e333c6460050a99d063254854913c95ab2e4c56a4dcd831a2e4c347902a9b2332e48ef89b31a5e3dd462284d51b22389a8becc9516f245f28e1cc9516f246a47418cff20be09746344eefa3be353c5c886dd1dde0eec2ce91c3197d32e65cf8b91213939d68ef8d551ce946be5c891df1aaa21a48d790d09e53372c79451919a322f226c4d1df1aaa121473a51df994a3a8c8ef8d8922762c0463a4f19a13a2e7c7418b771be22db478c503d975a304c607850b1ed23d8c27484a11f893c66045895120ba3212600d09d173e3a0c64a905f1fda1e0463a4d899b12477c6008c13160642247304c018d922bdc6f94d899b122bfc8ef518d992a2de4832918d1fd536268ef8d8918023c647c38be3174a2eb462b90ed00163bc464f8af71be530066608ca51d45406e59e901aa1db3a0c64a8c09197e41fc6a88a35227a42a46644f879586376c6098c0f1d023e1c64f8df3095e454c83f4ac396ee2dcc0f18cb71f0e2e443478fb6a2a705fc04a8c589d0338545f48c1316ee303c5b98735150a3bc48778dbd20fe34f40c6853d1f6a31645c88c2d1d02066c7f050ef98262ddc6078b7323a205fc04a9083201d36266098d891606477a6c4d0891cc136c665b8f8717221a3c8a34f19a3be3c646528ea29e333c646d8833f1826478c6c48bad189e315c87791531586304c6c48c5721de2e945d68dff01ca454c6d8833f23c643b478c8e83192a30246008e9119823c5c005872f1c6640f46e88af71ba637cc22291911e9632e46e68ccb23963982561d0b715fe330478b800b15ee3bc46ff8df317263e2405290ed1586374c6f98c0922c616447a58ebb209e38ba561cb031cc1) (ReplayFast.packedGroup 6 0x9946b28d5906323072667cbab1752333a603cc131d7b390475e8e509d0f2d7c7438c0d180e39425dbcbb716e9309e6fd8e28963b2c5c58e852a96432c845a68b55226d3f363018fcc9faf3f5c6f28c27108132c648782cb196133ae3e58ceb1d5135567748f4d099634fc7b6506b912a19b48354d9f980a301c23c8fe7185a05fc7ca50c78efa431a769c2591da53c1e6b88d9f1e0d449e1b09126a35b34640e091aca38f35548e3514d992e453259bcb371626398a85acb9b17ca42d2613cc27171e361a58dcb1b168a2c52759ceb318f6413a728ceb31ca2413a78dcc7b0c193906728860c964f2fb45938f1d1c81407e80f8dd29e4334ac79051d78656475a700c50d1c0131866958c609937130c64d4cf5974a3c6c67a519b8d3e466a89fd13f0e45402e558900aa37f1e348df4c6998d23e9282cd05919bd3e7e6518f9e954b1a7c5e450579f42415c82e5143a28637025cccb9917362a9287ecacd21fa2eca5ffcb7517fe301c7674c1396ea2ff46028ecea3bf2b1c8998ca9159e397a759ceb316eb2dd45f6cbed23be304c8448e60a3bf477c6528ea3227631d484e8afb1be5477e5ad91df22ae21a46c4915b213a3a0c64a8c1318123a1c5bc8be3174a2eb462b8ec12202451c7518c7d073e38348f18fa9042217ec6648b7918ae3a8c8ef91571aaa42746f987e1183228d457c8cc0999333247488cc1217e43b4661800b0e5e39f48378cc51b3607e46f58b3f1c4627d45df4b7996f2383465e4b79992a2de48d48c1316ee303c5b98b6d1bfe43bc84e8af91be543be8778c6922a63eda6ffcb6d213a37cc57c8e8323be455c6098e871bfe36248468c9516f246a44348d751ae2456c5af8aa716ee2dcc634918900161cbc73e8fdf198a2b7c5638d9b03f237ac1f091911ff6086a5b6cc9516f246a48ef9157213a37cc5b68dad15f231a28abd1df22ae45f465e8e0d1f4a373489e8c6922e24624846800b1cfa3c3c8e09181190232947514c8195a6477c89e8cc11a9e32946408dff22b645bc07291df213a37cc56b91c50472366c4f489411eb641c48988d771e5d45f68be8fa51b9a44f487790a923a231a28bece0d22fa3732877cfa5175a31a487783911bcd44f67418c9505ba09740b88cd799ae3faa8abd09d1be62d7c6098c0f22ae2d6c89e91b11ca23a8c57c8cc099af417c82bcb9f20ad320664a8c81158e2e7c82f513da2ae304c7438dff0fc244f48ad91df1812335c2f38ef11c6646846cd85a303f242346528deb2322413c717513d992a2e945d68c57227a31ac7518cc099af335c70687e122ca460489a8dff22b6477c84e8df315ae32547498e2b1bae3d6c89891a11c2a32945618ea30dba478c5728d5720e235dc2ce8f8919722b4c563905f22de08e44f489411e5d2b9675191e318263a1c6048ae521ba37aa66bc7e122ae45948c09135182637fc3f480e522b6477c84e8df319ae0fe471d8c951b822d7c5bc8c0f16da41948c68feb19823a8c62b8e5123522fdc76c82111f522b2c8ef86dd1b623a3a565ce3722de2b2c5628e5f13d225043478e931bae40547c48bdd1e2a173c10f8f3b054e018427491b71e4645ac7bf844d210d3cee8ad8209213a37cc66b83f91826303c7f38db5028e3cec6cb8f931ed2237c6c9918f1e213cbe1c78f2ea34342748d08df29eb7477c6a58f5a9d27304c60783151e2a3e5c61682a71f8944d68ef8d9b0b4607e4572908ca30344d48c04ae598263a1c6ff80e522b62b9464a8b9f18263a1c8ad8ad701ca37ac5638ad320be45bc2158e9295cb2b948b7915b15ae37ac2158ad31d252b9664a8feb159e415a565d15b0412427456b8e8315962b945718ae7234e08e2749ce9304713b0662b8ea31d81455e84e87e123be3a0c51a918900163c3c8ab8ddb12720e44804872f1fb638cc8b8915b1be62b5c6098b7716e62fbc8c091e304123d8c6408b5b1d0e311c62787e1146a477c8c4872f072240246ed893900163c3c8ab8f63188e456c8b88bef23c646041048b5b190229fc8138e331b322b7465c8e271dfa46641538f971b3607e48108c131d0e456c6ca80f7192626548d18ce71e3e21dc1ab8ac90a963fcc7f78d1f1b5d408685990211f023e4a627cfdf15a6313c88091dd01ca1fa48b78bf9047200f44f489411ed2365c79d91a71b3a21847cb8d9b1d25311e5bb8b73188e30fc5ec8fde9ec7477c8b88bef23c6456c3f08a352312002c7879157230208246ed89391c663bc47528d4f192a304c6078bad173e1a3c77e8f8917ba3b2478a8fc51b363d8c6498b5b158e3a1c73491af20bd3d8e46f91b51ec52fbe6528ea2a2b742748ad8ca51d45427684e8bef1b9630bc7ff8d5b17ce45847ff8d5d17a6372c84e91df1826303c7c38869193e1cd470190831cde1a3c153806101213e1e7ff8d5b1f0e372c84e91c31bda37325f3cfff1ab62f9c6e5909d23be2ddc5b98cb71fbe21a47d34f1f95ae41b416089951e3e2afc11c80e51656146c7a14b2b85822d7c5538ebb132a3c7c58d8b1516560722846d1e3194a3a8a89acca51d4546be07291a29fff3e1c6e5909d1ffe2e7c8d78fff173e2f9c6e58c2f17de42745c991df1ae234cc5bb8d5510d2327c6bc8a8503c637947ed8fe11c2a09fc3478ded226a0a0c85a8f9918be42346968cdd081a3a528d7d1c31bda37327ffcbe71b96)) (q (ReplayFast.packedGroup 6 0x30545248fa91c763c4471b8ebb15023484675869f22662b3c6544ba99752391472d90531c6e39fc8f18bb719da34848ac8ea91cc2365485e8857185e173c7ea8de51abe1d0455d8fca9cff3c4463b83f897532edc60a8dd31f52292456d910307f238ec78890531c6e456473090bd062a2ea480b8af723bd2cee5db83a922de396c71b4a9b982a2edc56d8e85220646a487083f9175e2a6c55b8ad09ffb355c3a38c07180a3904806873d1ffa355c8068de9002238ac18a83190e8e262c6c98c07180a39040058a49167639fc590873103be443c56d90be96432edc5248d57201a37a40088e2b062a0c643a38d931646301472d8b2115b63a148818cc307f209644118e911c3e415478891591cc21f8458c4b3b94922c8c6e98df3075242f47308e5b16763a146618b9304b233027feccaf1ffa39846508bb71f5238dc56d915921d941de6b28f4e9c4330545da8bb11fb93ff660a8d57201a1cf47258e2b062a0e747018ffd12de262c005832708f23e547cb8bd70fc21d847109077200a183c2d7882920f940164bf9004994338ec1fc8adb159932be60a8caf19423f72590cbb70e8e262c39d8fa91c6e414c75190bd1cc22ce409291591e623c4468083f91e9e16bc5904e7f982a2edc18c87471b26301c5918c051c820ea472d8e3f1cfe38dc8b790e11c422be476c4e7f976e305418c898b16462b6c742910321c20fe48b78dbd221e399c6908d091cfd396e72d8ced162d330e60a8bb7235243848058f0096772edc63e8fa91c6e456459d90ed9e2242fe88183f8962f478c71d8e5b07f234845668b171d513a465c98cc190460cac7924c19873e2eda664c8c9176d478e1608bb698fb123c5db514781ca2eda880ca17176d3b060ab8bb698af08fc5db4b798a1a456a604c1bb14a226ea78bcea51e2d456e5c98fcc9d9b10fc0c689ba96ab18ac5aa50af986a2e5420d90ae992b353c64a8c41182a3b346208d4f174a1cf473e800b1b12456c7418fe69d9b43fc52f897f1d063b3264ac39d21fe25fc7418c4116be0e4472891d31b792d765908b5c9d072d3c5ab8c74a2b739f400586111b7936263408c629bdf36f45c9832b1bdd37266e48fcca2af3b745a35007936634bc8034f579a7641ca7ddcd330b461b747dd8e290f563c928a8cced156245425cbcd511b79400660a90009a47348c5cb8f569a4730547788d23213b2e245c58f849dab30546a78ed5001636f263acc43189630466da8dae9893108c2ee8784987f30fc6248db8982b30548448c109d0f30bc3648f14a26f44dc7434b2196423a1a620cc411d0d45fe5ad917e9bd737ac7435141a2823a1a8e9cb5b23a546565ad91949b732d6c6dc4e999d323a1a6d7cdaf1d0d2fde5ad8bf6a197432c7434c7996b631e289dca851f113a8e6b28c35094242b268bc61121013b9e6a48ee6a29f345c8a7512b9b4e44ac8694ca590463c1a767cd331f753a1e5ad87231d0d2dd65ba90e7180a3f9a7b8cd51170139c64d990a2a00332bc65091ed20013d7671584771eb93db66558a8f1cfa3ed27eccd5902823d326e8cdd11fb23db473885171ee13dbe2ea8f4c9b9f3d346e78f6ea2eb09cc8ba4f538a1a3d4a5d9c5af05d23ba25c0c77d1a562e446de800b14fe3bc466c8b811f09328e6178b071cc12ffe5ff8b5f2112301a7f0cc231ca144de04a817f226d2e365c68b891fc1337e29e907ea177353c72683bb21013ed65b38b691f6941e6618885720f235ac25090ba994f2e543fe8ca699eb292454a8e671d0a33d46ef4c7b88423c52827ce7d001642025a6c077169937166a78c631b8a4032731cc2d1cc52c560058dbca21f13dc3a3910ea04b12848124b458efa208c5c88f84971f355c8064d879aa6318a7b6cfd91ba23db2589c3751e29398e71583151eab0a3423c8f94952715cc4de8f4096eb2a4c5ba512197da44825dccbed1771331e5f68cc69df33be45ba510797da441a7d7cbed1f5d38165f68e049eb32fb47ac51ed97da47b276acbed1da93c365f68f0c9caf2fb472b4e4b97da392a855cbed215540b65f6902ca09b41345ba4e3f97da38fa7e0cbed1f813b365f68ecc9fcb2fb47f2504397da410a817cbed205d305e5f68c169f632fb47d84e319c622dd2691cbed1a4539ee5f68e7a9fbb2fb47ee4e8597da3a12733cbed1ccd409661a90ba9fc742d47f1512b8efa3c027f4cdc11e02208c6e08fe918c23c02653cd2b2256329a6dbcb9322f137266e48b2896ab148c71450eb986a19b48754e6982aa30bc1538f2699372e4c64d4e179a6a385a7afcc331ace3d7a70bc72f1c2e2e6e5cb8b9b1fc53af60aa91e4969b30cc6469066a02f2fb480b50c98346394287ec28d1ca12eae5d58c851969405e5d18ba1202d2ea65f68bab1752405a74ec5911d3944e6674825d227131066248c41169e2d5c89b4b5d96ba43f2592cb2516a62d2c8644c07980e2dd25aecb7518262d745a68ebca22b2dd46728cf1161e2c2c5af91151cd233f45688b3318262ffc8448ebc9e8f32b47f58f9ea1f32fb487c8aa11c7e2b1c76c8f46a1cf439c5ba4b4d8e462d345aa8db71882312489b50d197522e848a54c0d96a639845a88f1a9953369c7cf8ca91cbe2d1e5d58ba920012d465a88b47188630346dc511f9492369c6678f9f223d2bd65f68d2b21562bd48684e6d9cda409426c8f54992f) (ReplayFast.packedGroup 6 0x2be460a8baf152a3a148008e671bb237cc89c8d091a0e43846db8ddea2732edc60a8c41220237646f98b931cce2ebc6e99139152a3a148008cc71ae2407c69d8d5b1aba350c5dc90c715be43840b88b0d169e42248458b0715fe369425b8e611bbe3a6412c8b6b1cba37cc7068e491b4e07e46528f00a03f407c57f8ddea23730546848d0721c2377c88d8f6c9ccf2b845d78a951702399a815c77d20552e0660a8b811bb22ebc8008a951d0a3b845dc91d915ee377a770cedd15ee377a5c0cdd9175e400454a8e85170231046f18edd1bbe2c0c8448e60970330545d78a951d0a37648008bb923b2377c5c090e110463b826f1cc411be62e4c41186c91bc637cc3648d3d1a76130c5c98bad1f121cd454281e318ce42146ed818d202605fc83f4de39f12371c6f14c0d988239846068db517ed337e620800b1be636f466f8d41215e3f0a770cbb7188234346728df3172633c45878b0b169e2d5c8448e8319fa2c0c6808e610d9244dc7c490af03c63bc47e18e151dc12e066208df31ba6208c3be8b451aa231846a68b811de2317c7418fc29bb32ebc54a8dd9156230545d791ed160a3c02558cab11ccd376660a8baf23da2bec7804f61982a3d845cf8dd8956330546f98baf152a3a148f69001156235fc67a8c15175e47b45808f0099eb377c67a8e5717712ac660a8baf152a3a146618ab11bbe47b4780900118ae41e40c68afb1c2541e65828e6698af310460a8e8316be42247208b57169e2ebc54a8e851562377c8f68f01198643848008bb918ae30545d791ed15f63c0262bcdd31be62c141d48e671c6232547098b09219614f47308c571b6a0dd489b904d20f236ba709cc411d062d7c8448e4116ae2d3c6a78dd3075238c45848e6106ea44dc8278e12975f331c70691a9175d2ac660a8a9523da3a1478090e11562343488a51a9982a41948d48fa115423a1276dcc4118f23b6c6208c7916c22d2c88191409db7432c74c8b531886390279ad1470ae63cd262bcc5719ca3b6a87dce7d1955440e6258e40963b44dc7304caf988238c45af90891d063902738cb951a5e39c26eacbb71baa414a785cab9176d2c8e5fb8c3f987e36d278dcc411cc22c9478d4bb3976e30546038c051c822ecc8268ae11aae2c8c6e98df3167a403471583151e163984657862914922adc1d48b1d22060fe471d8e3f21f62c245838e7b1c6e45bc68b8ed9220e43846db8f009cf7305452491ed1cce3b7478050fb980a374c6038b3d1c822ecc8268ae11be6355c8068e2b062a3c2c7308629195e292455b83a9163a440c1fc8e3b1f6a30545848b0721f63c0464a91069a2f31040058d89031a345c7e150fb982a2edc5918e3f14923db48ec8e671db238dc8b790e0995f30546038c051c822ecc8268ae11be6355c8068e2b062a3c2c730873d1ba632bc7258fa9175243ec59e8b231c7e39ec71d81c1088a0fe45668aef163943ee63b83f91c7638dc87d8bb71882374c3148c07167a37cc602800b038245645778b1d22060fe47888b071db236247e18c350cee18448de4f0b9882301423c8c2f1e163e525d4cc1517462e847ee4ffd982a2b1c5678ca8963b31f458e4f0b8f1a203c7e1516d976e355c699916d20da33bc7858f10976731045db8c1518ae301c6028e410e762ecc6038b23180a39046c9898b0e8e0c647fe8ba91d0a2a6c6e98af71bbd2ece5d98adb1a66355c6668fc316ba2f845d28bad17ca2c9c71083f920b238ec7168c2110e61bac7308be31f5238dc59c91591cf233e467d8d011e223e947b98fbd1c1a132c4148d2d190647248304adb98821cec5d98c0515b62ed437582651f862c9c8a18e0d22663e9457f8ed8976b2b6c39d8bb3180a2ed460a873b176630147868bb70e762ecc602890f0596447c34f8ea31e3a0fe457b8dd31be62a9475d8d011aaa3c42786cfa91d463c345d74bb5976a3a8a5f1cb23160e399a610cc41180a1cec5d98d57199a3f0c5ae83f91c7638840058ee9183a132c60f8c211a0235a45f18bad174a179c1be86db20e238ac18a8f97217a1d845fc90931ed52f8e7308b391c6e2c8c5f18e3d160e399a59ccbb716721cc47764ccd9aca09947a64e219492388439e8b8e976304947304bb5982a2ed45d88f1d199a0fe487b8e3b1c6e3c32751cc41223e3f0c7518af71be5447e60a9133158e2b3c88f5143982a2ed45d28bad176233348a190f695b7310460a8bb70e762ecc5918c0510f62b6c7d48f032266377c63b83f91c7638fc71b8e451ab2325c7e18bb5174a2eb45d8914321ee32d473c8c1d191635a47889151179a3c02722cadb1e0631dc1fc8e3b164638fc6ef8e4510e61bac7308b071db1391660a8bb715b61cec5d98f0318ee0fe471d8e371bbe44cc7d48c05121e0b2c77484cb190639145d28bad1f0645bc1de9053175235a46aa4e4598822c8c71f873b1f8635947518f4d1be6354c57c8ed89cf321cc3758e61160e3b626aac5911aa93c0e5db919b1c6e38ec63b83f895b730545db8b23180a2b6c74291031bbe0fe4781919b1cf239144398b031cc1391672290e115a22bdc54b4e45976e356439d8c1d1ad23c4457b906d1ba5377e60a91a91bbd2ea66028bfb1f522ea47228bb723c630547d483a91676396c71b919b22662b6c88183f91e2234846758acf21a5391672283f915b62b32722cbb723c6)))) (q (q (ReplayFast.packedGroup 6 0x2d3c8344d639d06433c7284ab99a9e18ac76e8fb51a5239f46558ad9157238da76ecd4f031a42048ec8dea957345bc55c8caca2af455c76e914aa0d337ac5ab86810c2230428ecc62b16d22d9c005872f1cfa40dc7ef91d9087e06347574e3b9c7632a663b83f898ff063463f4ea18e5e354c7738d871d4136568ad8f00a0cf24ec1f785911cd942b6725872f1b792e365d48b8d17363f7a6e1cd531b0e16bc6e14d6b88063c9285dcea51c5642ec6f94ea999ce3aa26e1cdc31e9d3b6e242860318712c4e57c8c68985730ac1ba8e7d1c5637a418a8f9516263b6c6b590ad20ce36046ca4b2396ae2d7c5a78b229f4b3e947068acf158e32a282bcac720ad4176563905c98f7359c5fd8e2b18f61cf473e873b1fca448c6b390691ac646fc03a8f4c9e8b3d1424c8f42a37f1cf47158de9237e0c546c74fb796ce2da47db4d498a7a352453f8ef7001640dc6ed81bb0e0636fc5cc8fb6a307353c4b78ad897172e2c5c491829ebb3d748394b25a10a410a6a2cb930d922dea69fca35232a3982859c1e31bb62a145c98be90ffa42cc69f8d451b7a421463ec533085a3f9a6cacd8b1b2a182463e4f8590463e12646cc8d135632c2637cd1921b12fb64118d3a9b1f3b6c7ca4dc19ace31ea60bd085182d34ee3158b9323c234ec12c862b16f234cc5429085224138661d48f78a0c7418c6e08e189a6b34d46198bde9993398463c8f1b209a36e48f180851e2145167188c1317f63aca6dccf1b1cc2413463c8b3f1b7137de71583151b3d3a86443857b1e9a3d3c4098ea098f730ac18a8c7b20cd47667d78f8aa1e7371c879515796d22d9c6a7915723b237dc7398fb69c2f359c70b4f1588a230bc78a8f950c1228148df8fe69cbb39748998e4921a63c5c63450db8e623d0286cc3a921b12bce0bf80951fcd2ab62918e371c7631dc1fc50959d4a4622551c52315453af63da8ebc9bab2a9457b8dd2a0e30a348384ae195fa374a66fcae119bd37666ea8dd89a2f2b8468b4ec19d822ab484a4ced976e33b457990daa2a345445db4ed598823b525bacae116e93ed65708fb4a2573054895514fa29e2eda6cfcae11b3d477e60a91de9907320c7d44aa5954a2eda80bcc15202d32a660a8ca89cbb305472e50f9982a43e2568cad1176d478e8f19144a337466c5db50d9a1b22eda80dd01b176d3aee75d8bb6a35b46b45db4f79a06a2eda8acd159176d2ae655c8bb6a243310460a9120a2ff31048bf4d29982a34a25e4cbc9176d44fe620913ea1c330548704faf988230547d74e05988230547024f59988230547ac507ba0f62eda805d00b176d369e60a8da6a2df45bc5db51d39882474a8cacc412329392e60a8e4a967f2cfc5db50839882420a8bbd1771bb1433e6209088a15730548554fc99d823f226dccc411b7140b660a902c9f973f2c5db506da0da2eda798cf31176d3c467888fa8a0a7414c6ec4bbb95c22eea807cae1201d3f0e5708c411f853f1e6208ae11f8d3f165708c411f89404e6208ae120253f9e6208ae11fcd2a666208a99219d3f066208c151f813f966208c151fc9410e6208c15208540be60a8c41205d305e6208c15182d3ede5708fb69f6330547d84e9f9d3e3ea271bce371bb13f7e5708fde9fbb30547ee4e5f982a397a831cc1520c5419660a9064a20b305488250d3982a434a5fbcc4117ed33f667e8bb698f3310463c4c1998323de277acc191de93aa68f18ea89e8b451c7a24f43a28e3d0a7a0d1471e8131f663e84229e67451c7994e1b9992386a5adcc1518822d6c5f68d8e9c1714f47058d869edb2b846378f6c9d6731047598b251cc1448e60a8c41184630ac7f24edb95c2310461282a71f8d390e5db8dd9209a390c77c8edb07f246b4891505f99ca33a482f4fb38a3e25347d94c2d9882308c6169082a2b7055475e8f0522b52f2e5db8d1919ca1cc441a8bca9a432bf46e94a91a3c631f46768ab7152234845408b3d09e632443c28f9d189225d459b904716353d7e3888f5e9f533ea46ec4f17985e3c5478b83149bb337645868df31726341c8808c15188237645868df3172644e46be8e6715c22ebc8008a951d0a340c411908b1af62ebc54a8e852002399c6ec900304b22bfc6ef50039bb22c346f98b9315c22ebc89c8e6720022a5474288231afe3e1439a900320fa30545db8c411726208c7c281e3150a340c6788d1300c231645c9917915fe377a62cd0e119ca05c45878b4f16ae2d7c8448e8319fa2c1c5918c591a023984826895d204941f683e8c710e6a380c6f98823223610a43158aff1bbd422e8458b0715fe377c7698d3b1aae41247028e6117722fdc63c806117e92c3657c8e66a273399c57c8c41182a399c5d78dd920022a547429139160e37cc6148aff1bbe381462090891cc12ee660a910118822b845d790011bb209643158e67152a3a146818bb9161a475c8458b071ec22d6c5b78e529ec33c6c8264d07975e37647339001152a3a146838f6110463e140088de91a962bfc6ef4d4b9a9637da88dcc15188230a48448b0715fe39847028dde9a07340c88d8f60a27337645d79001104644e46638c0d15f2399a663ce67175e400454a8e850c562bfc6ef4c0d9be6098c70187351fa12c8e6208c751646390278dcf1b18963032683c25915fe377a7e8cc4117262d7c8448e831c823f4482651399cce) (q (ReplayFast.packedGroup 6 0x2d1c5638cd6a17741a46a990bb1dba42b46948af51b362e5c5ff8b2f16621a7c26d8e371a463d1c57b8dd31be636f4005872f14fe38cc6d98e871e3639846da8ee91b26175427b8f11209a13cc7544caf956e32ba5cbd0bb1dba354c856914b16023c0257ad05d1aa642b46948af517fe2e5c5ff8af51aa62bdc5818dd31be63aec2868f111ad217548678e61078e30bc71a4b979c6e466c56b8b9723362b5c6868dd515ee3b045998dd31be63ccc5c98d8b041236f48798e9e972f3d1c5cb872f14fe376c66c8db312722bdc6e98aa51d76070467c8d011e223b040a08d2d1e66321c60e8f671b1611148738df31ba21c247b44caf87522b42691cd53172e0cfc359800b14fe33646914af59aa642b48a58b011e0133266548cc8982b30546a88df31ce234dc0c48af502821cbc6578c41176e2d3c5ab9089219640d458e8dbc9bb338ec6ec50f99c7643e2883ce3b182a441a788cca91e21414e71d90529c7f38ec71f4e499c92418a74fcca91d3d38de71d8e3695af2b5c569914c957344cc7fe50bb9bd642ec76e90691aa6366c85691df17fe2ae45928d530dba41cc73e800b1b792c9671d8e371a66354c5928b8f1cfa2c5255ccbff163e366c55c8d6517192e6e62d8b9a964b354c8568be9164a36f25c6ce83219e39426b2cd331aa642b45f48c05171e371439e8fe71aca30d45c64b25965a002c3978b251c66410c8918c251f293a867308db51d65359e6998d53215a2fa46b38c33171a1cf45c78ea0a17741a476e8deb1c762fa46a990ad23be34cc85d8f4311f225fc0fc8e37164a46227a1cca91c7642ec5968d53215a2fa47a18e3b1aa642ec5f49141195242ec5968d53215a2fa48e98f111d76374c7238d531bfa1b74257904f20e5450671b91411726385c8c451419aa642b48a58f0122822f240e0827b1a023d028a0cd53215a391a7a1d0531d763c446b48f432311317662e8c5b17193906873904d180a3902621cc4318964502592cca9165a002c3978b2520862f746da8b8d1cc235a48ac8f109e8734cc0058f430e5d3d067a08d931e9a425400351d39a6635a42ea8f4d0e7615ec7a1ce7d171a2e3c7a150bba176474c8ba897f14be3a2c71851759726354c5f48e172311474e8e9897f14be3a2c71851d39c762b4c56b91d31c6e41746a990ad22963c046998d2917d245d47f18f5f229a361c71d8ca91c6e09ec6998e7d1c6640cc5c790731a4e3f6478889951e66250474f8c131612449c7594d878016462285dd0bb12fe297c6c350bba0ba354c8568d29157242ec8c48e3b15a62b5c71b905300161cbc53f8e7d1b662e3c8e38f471bb245346188c7717fa359c7748f4f1b26204c7a2851b190530c67458e309b0f3a2c71850bb9572354c69990ad17d21b7485d90730e7a39f40058d8718622c8c7184c3197fa359c7e28c3117192ae66a98df3215a452c57d8f00964b002c592872e9c2f34cc005872f1c2e39f48428b8f20853d7e654915122de3c2c7888fd919593f8e6a990ad1c8d385e6198e169fb335a46968fd91fc615ea8e9d1d311f239f45c791890e5e3d7c7418fe4a3a7002c8c44e47a296391a7a3cac71e8d3b7676e91d3157136d65fb8c4b16a236d28e9d1d31e2a3ed457b90371bd53ed671d8fb51de229245ff919b1c6e2de457b8df2a3a7474c8bf4f159e2a2ec48e9917e97632bdc81b8dea9e2b452c5808f00a3a7136c8e950379c76354c81b8e370d3e2ffa68bcd691fb13ba67a68ee91aca359c7f385af2085474e6e191d316be301a5bdcb4f16ae432a55ccedd1572366c5bd84c316be3a0c6f59069219e354c63f8d170e5e38cc78a8e3b1b362dec6f58e831aa6345c77890cf16be2de46a28c07176238da78acf151cc2394452884791b3e3e545eb8e0a95732ae476e8d9b16f641a40c68edd1b36417c0058e7d1f1646fa82fd0811aa637aa55ccdf31ba641a455c4b7b9f6a477c73e8f8a9dbb3b745bd905f160645fa5bdcedd16f62c0c8bf505f9c7632a44118a4916d22d9c82f8e831bd62b1c8678b231aa62bdc6f98b031cc230bc3648de31d923ed46948bbb201e3f147788e331aca42c45bc8e97224e413471b8cad22ee451c549505f95ee374a5bdce3b19522dec5248deb1aa62bdc5808f012296063481b90811c6e29fc83d8cd920da33bc82f8f110a3e05047b35037887e0634840800b206e2e0c53f8db307221cbc6f98f5f2086294431b8c091d9a420c60f90769fa32d7c6034b7b95ee374a6e1cc791696301a76ece3b14923b7471d8a491b862e4c41191572266477c7418deb15be06345638bff1aa6345c81590d31de22de45bd8fd11c6e362c4de90da9b87370c8348ab89b8741a46e991bf1b8638ec654862b1a9e292421f818d2102002c75291d91cfa40dc63c8ad91f163abc71b8b4b180e394487e8731183639846768a9d16723c445eb8d011a3a32cc74c4dc3a296391a76ed0531dba455c8ef8b5f1d0637ac8348c7f219e002c3978e331e2a39845ff8e5121b211446808dc31b3d3b766f98d6320d23b727a1cc232085465660391951df12d4e00591889e2b2bf46f94d63a2662b1c8828fb795f63c0276ecedd1f6e376c8c44ab99c76292455c913323be2d7c7418deb031a358c56390cf1aa642048828d170e5e3c047198b091e2a39825a5cb4b16a6432a8dfd133158e441457d8f00a0d3) (ReplayFast.packedGroup 6 0x448c75e8e60a27f44fc60291830e7a392c62e513f9d4244fc7418e5096a7374c6a491ad1c6e37cc5a9914b16123a6c60281a3230637147158fc51cc6433c73050f998d23b6487c91071c1a3e9486190cf1d0610fc66790650c563c2c72883a91ce60c047d98cc29bbf35245ff8e071ba646b471b8df320ba2a8471f8ddf2266477c88f8ab91db22b7c63783a9158e2d3c5ab90cf1b3624448828e611bc644dc0aa8f012016397286ccd491a32244486c8b091492452a74dce371d423a6c18a8ea52311381e5ff8b1f1a9241745508e3f1c0e358c5fb8b4f16ae433c89b8afd1cc1358e76c90f9220e3e948678e83199e39444448d63235a31bc71b8aad1b3624447db8e61098612148908e291bf62c626b1cccf1ac6414c7d28d491b6e2fb48708bcb1c6d358e57d8f009c0f2ffc58f8d4920ba2a8471f8ddf2266477c88f8ab91db23a0c5638b4f16ae433c7288e0718de46b457e8d9b1c6e358c73084850c06130c89b8c389c0f381c89b8ae11cc1381e21f818d20a641947038adf1a922bec7808c7f172640ac71b8bcb225d31765798c5d1b713f8636e8d4f163e3a8489f85a3090a3f847289073184a45ca891cb2d1d423f948918155184a3c9a5a9cd4914922d4c6378e7d1b363e2a8f0c0a51726353c5f48d330dba47846b5896f150a305c0f14bf7963e433c7418e5116222bf47304c3f987e2fda8e3cd4f238d2ff65fe8bfb1d663f4689f8fd0a1032e4c5f4873d1cfa38ac6f49085001600448408c631e4a3f144b991a4a18729246f98dd31b6e2fb486190e09623353c1468dc520e237dc588507192de41c2588cd4f0e7a1cbc5884dc7a3c63c4263fd05316f2371c63f4d499a9241745508e3f217632b47d28aff1db132b66a48aff195930e623c8c38995b29246a4905d154238fc85d8ed921f2441c5918b7b195a304457b8df3172632bc6ac8c9b218e1acc677907b1c6d32be52490e1195e45bc8368e311c6e3c442ea8e00982335245808f00995b2bdc6e94d49a0ba2a8471f90bb1a9232b47d28ed9219e2dec6088b071cc1471e43491c71cfa37a4739887b00224272656cd49217641746568d3b219932b68298cad17562dec5c98d571da532b66e990bb20ba2a8471f8ddf15f23b6269dd0bb1a762dea785ca4919563c2c71b90c916a934ee5c78a4918d243e48838e0d158e433c8328c111cc22c247808afd098637cc69d8db71c6e45bc6564c1196ae2d3c60850cd954238fc6ef8ed91bd62e3e5a78b57219e2c1c7308c118f1a203c6084bab9ba642ec57c8dd3220e2bec7804d499a922ae45d58b7b219e2e3a84ed09d219a3ec25c7d05d154238fc85d8fa51db22e3c0fc8b071cc12e3e5c790bb1ffa2c4c7064b8f9d062d7c5c78d791ca12e3e7418b5f171e39426bcce7d1be62e4c6ab8bb312de1b742868d789df33be458f8e409757352482e8aa11c7e42ec7d28ed9160a452e82e8f01229643445d54fb7a20e3eda5b4d1511e2135265bd8d4917fe2cb46cd8a4916d22d9c82e8aa11c7e42ec87f8d7121c61cf47ef8e031662438c6f4801104b22b52598cb311492414c5968b1f16ce2da4871873d1fbe380c6f480111c5609644118e77219e3a0c7208fe515fa2a441808e611eb23c42598cdd91662414c8718e7d0e7638ac39e8a491a2a3db48bc851f1a2e0c6488c8bdd1e223c845488b749663438457c8ed89ae342ec6a48bff21fe208c6b88b31163e292482e913323be2a7c56f8dd31be62b1c55b8f07225633947e550ff965a366c5b48b6718f643fc39e8fdf1c062be457d91071e01380e21f90ff1cfa1cec1ce8e030e7a18ac6ab8a491ba63f3c7f28c0906ba2f0403090b515463f9c71b8d5d195245b47d44c099f9e26ec6048c1f20ee3f9a63dd05d154238fc6ef91331db22b1c8828b051e0135266a48c7b1ba6360c5248ab70752436467d8fca9b0731ec85d8d8316f535265bd8a4916d22d9c85d8d49217638cc5ff4d499ba637cc6a48c330c562534655873d073a39f47158fdf1c0621ec39d843f0a3e3f3c7b28faf1c6e345c7888ebb22a23c0488390cf16462c1c7188dc11cc13c1e5508e3f1bbe3b6474190cf160e394473084511e0d360e6f98b931ba6208c6c18d571da5360e5248d7120ba2a8471f8ddf2266477c76c8adf158e433c5918b071c6239842a88f070c0644ac861d16f1c6d31ee5bd8a4916d22d9c82e8aa11c7e42ec54f90e30e7a39f47ef873b18f6438c6f4801116ce2da439e8fdf1ce609643158823149236dc68a8fb32186414c6c986b31b06362c79a8e3698f72ffc63d90531d7643647888d011ede37648708af91db13dbe6ab88f91edd31ee8718de90022096456a4a9fa0ba2a8471f90bb1bbe2be476c4f0ba2de3c2c6564c33a0ba2a8471f8ddf22663b648328ac71c0e2c147804d499492374c55b8d4918660ea486c8cfb1f9530ce6f98dd320ba355c5248aa11c7e433c7418b231c6230cc52f8a9f21fe36043368cc318f63b645838e609a9341745508e3f1bbe44cc76c9065158e381c5828f009c6738cc58f843f1a92355c31590cf1d0639444bf900d073a38ac701831517ae11e47ca4bd795fa39827cacf9517ae3ad46164f659ab21acc47c8f649c67452c87c8b051e01352682e8aa11c7e377c57c8ed8a17742ec6f54ee79dce3524005872f1c66367a7a9cb931ea53d1e7a38d2915be))) (q (q (ReplayFast.packedGroup 6 0x3c446a98a9515d63d1c6868ce7161e2c2c5bd8d1b19f9354e68c8c692156002c7cf8a951aa6368c6de4c69973e2a546348a95222229247508e3723362ffa634cc69220e38345678e5f20a637ac68c8a4916162c3c5808f011fd234645248ab715d634348b78ad119ca41b471b8d8119fa3c445bc8d01200d3fa67f489b320da3c426f5caf71be5414e74190cf16be29248298deb1c6e34847288e6116021ed46ca4da39b462c0c8bf4deba3362ffa750cea115ee37ca750cea1160637ac5818da322fe35a26f5cd19173e0c045288b95149234a47d0906d1e2226cc1668deb203645146098c2f02aa3af423c85cf1246087c8088fd71cda419c6ee900904f23e3c17f8c6c9ad3346475086371aa629248368f11136634bc16685d51ad2373a750ca4916063a846d08b9f1a3205546178e8b1a523e844d98d2f1886354c1a783c70baa427a621cc43203638c46098c8c9b4341b47884c8d9b423232888d111152b2a5455c8f9f1a32353c5d4873d1846405c8389183201a38dc7678d9b12fe369469a87a31c362cd48d68b7a966b2cd46d28dc3232a301a69ad17f235a451280bcba1174634646118ba90e7a42ac005902d1f62405c69a8d191846353c5d4873d215635347268e371d9e2bf4750917f235a3f4269acdf31a6a30a47e08b2d167e353c56c844b197d2cfe71b8b3f1a32353c855800b1b12297c7e186111acd2cfe6218b3f17fa36943d189e51c362cd48ca8e50967f353c7675195a32a19fc59f8ef516ca30fa767cd192156002c6de4f9f9a32441c7cf4c2397422e8c6ad8d1920a62e546e990ab001640b47d890171a9e308c69a8ecf180a30d47688fc2952b292454a8e3f1db234648958c951cca44ac5c68afd169e2d5c8678e61226e2c425c6cb5f171939966e98df31cca38dc6f591ad17fd3b666348ed9220e39245af90cf1d062ffc72890c31a323a0c5af90cf1ca229245ff9107152a38fc76c8bed1cde3edc6a48b91151e0a348708dd9090a37225f6cd191492414c5f68e370e622bf47308e051e02330c8a890fb1ce23c42861cdd31be6430c1d48f0119862c244a68cab1cc2309c73e828d1c6e2ecc8d68b7a97db2fb457d8f009ccb34646ad8b95192a34cc5248e650e7a39f47159085062a3b547f28ebd1e3637ac70c8bfe9fcb3a2c6218fe5209a009c5a68dc69e3734647308f1b199236e463c904d23c63c4469782cd1ada32c2621cc43169631e47284ed59cca1cf463e8ed4a2572e7c56e8d19149244cc5af8e83159e433c5ff8e5f1b4e3944596912b15ba34645af8e831492433c7289133159e369c5ab8b4f1a8a39bc6a48afb226e11e478088231ee21ed476d4f719bb23dc48694d4595ba2d7c74190cf1ca244cc5678da716ae2d3c8298afd1cc230bc89b847915f63c043648bcf1a8944ae6e98df3075244ac56e8d191be6374c5678da7219e3a0c7e68add14922c248058e6121a611e43da8d51185e05547648c2f1e4e3c5c2e7817f1fcd3f367808b791f9a3bc48348cdea25738dc8b790d3225630545b44d4d9a9e002c1dd8cbe984734646a790ab0016153465f4d359a32356c5ca8d351d9e308c7e0512b95ba34647808fe922562d146a6841b1de23f0a7e6cd19172a29242868fcd150a42cc69b8dc71df135268678afd1cc12e7e5cf8d1895bb2b7468c4ba1974234626adcd5b1a312e8e5d18d199a322bfc6a48d191a1e368c82e8aa11c7e452c7d28a491a323524679901b17fd3e967d28ed922762d6c7038ad71d8244ec5ad8d191a922c7c6f98b931aa20cfc7a98c9f1fa200441818ebb19b23afc7884b93a0ba44ec7038ad7163e12146f98b931c9634646a48f47169e2d5c5af90cf1d063ff45ff91371ca2383418187b51f923b9c45191309d8338dc3d88af71d8237cc7a286c91b2610ac33f84b11e8e390c74e8f10963f2bdc68c4e0796b634646a4901b17fd2d6e68c8af71ba544ee68c8b03219e3982725ce4b0d1e44ea679cd1915ee374a8a5cd19229634645248cf31a92406c5ff514b9602452a609cc1315421ed444a8b5a99e7346457b8dd2a28b3c6c8a24d199a3233cc5ff8b2d1c0e352457c8b1f1ba637cc36491ad172630bc71b86dd0b46309c6128fe5205e2a1439e8f571f752c7e8678b1e984b34cc6148c251e4e0c547158f572031309e2d1896f184e3af258fce07160e3982679ce0719e62ffc6a48a49163e31bc6cd91ad1c6e34646858b2d1c0e2be45aa8df30e7a38ac0aa8e831fca0c548f24d0b9a162ffc86c8ae09a17433c7304cf3960a452a58fce0715f2374a68ccd4917fe346458f8cf31c0e342c689911f15723a0c58790cf19fa39445548f791cc231ec68c8af115f23cc46f98d9b106a456c71b4c7b9c0e35fc63d4e079a9241745508e3f17fe2c7c7038dd3235a38dc6ef90f91a6635246e991ad1c6e37cc68c8b2d1b462fa46a78b5322ae1b748f08e9f210236947f08d49235a38dc36e850d1a9e346458f89111ef2240c70d8d811006015c8a78c3f18ea43248e38f5d1e8e364c6888c189fc33f8469f8c0512de460c890873d17162bcc7ee8b9b1b71420671b86dd0a1a455c6a78d331a923d4c8408def1e8e460c83990e71a22024c74d8d9b11e630625a9cd4f17d234cc6a48dd3235a38dc58f8da316a6436469f913f1a92374c8d68e371be629247328c6f0e7a38ac6cd8315219e) (ReplayFast.packedGroup 4 0x2d7e68c8e83219e2d7c12c8b911be6352487e8b291bd200447c25133a2663a0c5678b0f219e434c6d38d0919ca33f46808fb1157231a4524916f160e38dc7308b79150a078c70a8ebd153222547954ab995f2374a7d8cc6915f237ca5d4cba91f622ae454285cf16be433c7418a95184e34646ad8d33172230bc36490fd17be3c9c4468f88984f2c1c7304a9598d22be46f94cb5996a2b746348a95184e37cc56790cf160e398482b8add18d22b3c6138df31ba62a547808d1918d2433c5248ab7160e39846518b231d062d7c3158cab194e43f47158ef915e23d545c78b7b235a478c7188b4d1e213c068998da7160a3c0282bce3702da415c3158b94a0af44cc6d38b051e0132d65d18ba118d232d45679057160a32127aace2b062a3d546158fc0984f2be46344b959a322e546178c270b4605547148c250e7a0e747158fc1062a43ac7349012952b2e7c6348a951be629246948b0f219e2c8c5838e6119463fac68c8c691a2637cc6e9906d1e2226cc6978ab719e234248b78ce519fa38dc7e58d0116660b34658906b1c613fae7f58b051e012a5657c8c689a27344c6344d7f9afe31a66348af7152931a66f98ba11746346463490ab00163e7c6a98aaf1a5640b45ca90a308363a0c7e34d539aa637cc57b8a949aa7346463490ab1ce2)) (q (ReplayFast.packedGroup 2 0x2e8c5d08cb517522b746898c69196a292467891331afe34645248cb510462a3c5a28c611c921cd40f18ef11c2a2c4c5cf8c691a3235fc8678e831a523e845838e611be62be46344df39be6435c738841b0ffa182478890131df2478c15390cd1f312c4e5898dd2a26744cc63490cf1d062d7c7028b071cc1) (ReplayFast.packedGroup 0 0xd1915fe31a268ccc691a32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x180010000000000000040000000000802000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x180010000000000000040000000000802000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7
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
    exact eq.mpr (j7.mpr trivial)
  have b29 : plus l z d 29 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  have b51 : plus l z d 51 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j0.mp) (eq.mp a))
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  exact peel_all [8,34,49,59,102,160,175,176] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b24,b29,b51,b80,b87,b88]) rfl
