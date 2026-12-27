import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 452637237995)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 42682916941) (leaf 643)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 26940249612303) (leaf 4440477)) (leaf 4358525)) (.fork (leaf 88521223381137) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4440541)) (leaf 4440531)) (.fork (.fork (leaf 575) (leaf 871577492225609516479219892256)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 673482905652448238364382052364)) (leaf 103915996749877)) (.fork (leaf 4424129) (leaf 57252663))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 455858856691)) (leaf 62129453998121)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 110512261243017)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 4227393) (leaf 119311307448473)) (leaf 85214231765019)) (.fork (leaf 141303956250817) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 57809787)) (leaf 127008023060679)) (.fork (leaf 112707257344069) (leaf 4473289))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 138005018534011)) (leaf 25839664226311)) (.fork (leaf 665) (leaf 472235418401))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 70926084087873)) (leaf 468879565591)) (.fork (.fork (leaf 7194383321030331514884) (leaf 464584073995)) (leaf 4506063))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4489645)) (leaf 141304224555201)) (.fork (leaf 137997098901619) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 478275953455)) (leaf 4309253)) (.fork (.fork (leaf 4276565) (leaf 841863304062557166928214392852)) (leaf 55777923))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 99509359386645)) (leaf 132506789159081)) (.fork (leaf 55204413) (leaf 476665144109))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 56695539)) (leaf 52229017165851)) (.fork (.fork (leaf 42686259806) (leaf 4260113)) (leaf 172))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 454113813233)) (leaf 30238650343447)) (.fork (leaf 16079734143533146123) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 58384753)) (leaf 16480616639220310139)) (.fork (leaf 4235779) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 812149115899509319876720754696)) (leaf 46440415236)) (.fork (leaf 68727329169461) (leaf 54893079))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(incC true 25 50 6 (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 911196409186092210184164016176)) (leaf 24740152582149)) (.fork (.fork (leaf 107211712913411) (leaf 57629541)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 89618989211651) (leaf 136904835670185)) (leaf 4210999)) (.fork (leaf 464449839883) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 138004750229731)) (leaf 139103322218701)) (.fork (.fork (leaf 127008828317795) (leaf 138003542139035)) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4571575)) (leaf 4424093)) (.fork (leaf 130) (leaf 124801751228515))))) (.fork (.fork (.fork (.fork (.fork (leaf 124801751212067) (leaf 4555249)) (leaf 29140078370853)) (.fork (.fork (leaf 141304224751841) (leaf 119311441666201)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 4489723) (leaf 4227369)) (leaf 134705544077493)) (.fork (leaf 132505178595533) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 47830836387863)) (leaf 4530727)) (.fork (leaf 56187573) (leaf 137997098901611))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 53025075)) (leaf 106114751766697)) (.fork (leaf 131407143526567) (leaf 1134023806189564056888371396682))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 17, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 136905775440055)) (leaf 5014110)) (.fork (.fork (leaf 4292909) (leaf 58384705)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 5218508)) (leaf 114912858317001)) (.fork (leaf 110511187435657) (leaf 47830433718279)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 16084238292916330507)) (leaf 87420906365063)) (.fork (leaf 1079557465668652625655670014100) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 133606435217507)) (leaf 140204444672231)) (.fork (leaf 4432411) (leaf 43354087511))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 58384687)) (leaf 137997233119347)) (.fork (.fork (leaf 4522423) (leaf 931005867666333557036501762104)) (leaf 5021748))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 822053844696854088489839919116)) (leaf 250)) (.fork (leaf 99517816021045) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 4588003)) (leaf 448073278175)) (.fork (leaf 25840603750407) (leaf 128107668906121))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 443777786579)) (leaf 97318390243373)) (.fork (leaf 132507057627309) (leaf 4243797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4407687)) (leaf 138004481663099)) (.fork (.fork (leaf 88521357598865) (leaf 53762445)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1163730740281207899548793618518)) (leaf 131407277777123)) (.fork (leaf 136904298930329) (leaf 140204578693311)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 1025081454921766890906921844766)) (leaf 98416693764227)) (.fork (.fork (leaf 4440475) (leaf 30239724199943)) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 15976165094388424707) (leaf 53331750395921)) (leaf 18144022437905)) (.fork (leaf 95111849812011) (leaf 4587991))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 66524816023605)) (leaf 457066963705)) (.fork (.fork (leaf 4358513) (leaf 1228113899115955198962762645616)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 14844950634499)) (leaf 101717107974313)) (.fork (leaf 4538777) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 78624276406403)) (leaf 639)) (.fork (leaf 141304358969569) (leaf 47245819920))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 4440501)) (leaf 970605442699177659059233914888)) (.fork (leaf 72022508199939) (leaf 99513654517813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [17, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 460154348287)) (leaf 68726792233005)) (.fork (.fork (leaf 123709085573265) (leaf 54843921)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 66528037642341)) (leaf 673482905652376172523805573128)) (.fork (leaf 52212482138) (leaf 4587993)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 70927023743041)) (leaf 67627146567723)) (.fork (leaf 117111747322053) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 4522395)) (leaf 671)) (.fork (leaf 138003407855771) (leaf 54628696190))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 54712833)) (leaf 46732801122309)) (.fork (.fork (leaf 58203051) (leaf 1188490447982663666200514658400)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 53221707)) (leaf 55056939)) (.fork (leaf 112711552868493) (leaf 72020360470531)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 139105067032699)) (leaf 4407743)) (.fork (leaf 66527500738601) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 56122029) (leaf 106115557138605)) (leaf 732911280207620468745741565960)) (.fork (leaf 123709622493385) (leaf 1247918824308831417896466317432))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 19 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 4342021)) (leaf 4571527)) (.fork (.fork (leaf 130307497500845) (leaf 18144022454287)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 443375084243)) (leaf 822024830477183337389646970892)) (.fork (leaf 129207986053219) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 1188499817268455151218130681952)) (leaf 121509793849421)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 49259331630)) (leaf 4235779))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 827006209981051255601953849414)) (leaf 4210991)) (.fork (leaf 4555201) (leaf 4456911))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 123709622395033)) (leaf 57645927)) (.fork (.fork (leaf 4473321) (leaf 16408563441617887363)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 55450203) (leaf 4358445)) (leaf 4596271)) (.fork (leaf 140204578824383) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 990405230067978467210733617168)) (leaf 136904298930377)) (.fork (leaf 34638307647527) (leaf 47834057990151))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 53332287234073)) (leaf 16476099295160590435)) (.fork (leaf 123710025162959) (leaf 59930430972003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 693292364427837482149534138376)) (leaf 135805189939383)) (.fork (.fork (leaf 4473317) (leaf 1158785629363652716749034913876)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 4292893) (leaf 123705863954585)) (leaf 58383297)) (.fork (leaf 1228113899115946189564484649072) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 43891023967)) (leaf 4555181)) (.fork (leaf 4456839) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 122) (leaf 1247920940039705221737177874552)) (leaf 139105067180253)) (.fork (leaf 4358505) (leaf 66528440148023))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 135805324288227)) (leaf 98)) (.fork (.fork (leaf 55528894341157) (leaf 747768376060022817247728025614)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 56367819) (leaf 4292891)) (leaf 4596271)) (.fork (leaf 83022322917507) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 40266702889)) (leaf 58384685)) (.fork (leaf 439213826761) (leaf 4227345))) (.fork (.fork (.fork (leaf 53017886822) (leaf 4555261)) (leaf 4506085)) (.fork (leaf 1104319288879598739917588643902) (leaf 124808731320451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4972590)) (leaf 58384647)) (.fork (.fork (leaf 53565813) (leaf 140202699514015)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4243717)) (leaf 51944013910)) (.fork (leaf 132503030833297) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 53385567)) (leaf 44535388905541)) (.fork (.fork (leaf 4530727) (leaf 33538661785629)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 476933612333) (leaf 985462537371051437238592258062)) (leaf 123709890928845)) (.fork (leaf 46734143692805) (leaf 141304224751857))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1084492905179650891422031331382)) (leaf 136905372803303)) (.fork (.fork (leaf 53205321) (leaf 112713163448397)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 54696447) (leaf 4243741)) (leaf 136905372803301)) (.fork (leaf 76425118900227) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 39058595863)) (leaf 43432789811215)) (.fork (leaf 57105189) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4391269) (leaf 48934106112023)) (leaf 31339772813337)) (.fork (leaf 141302345244833) (leaf 51132995575837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 16404006515675783203)) (leaf 141304358772929)) (.fork (.fork (leaf 54663675) (leaf 47380054034)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4522453)) (leaf 138004616012003)) (.fork (leaf 4588027) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 140204578824415)) (leaf 123710025179351)) (.fork (.fork (leaf 95115071037453) (leaf 4473257)) (leaf 106115691389111))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 34636696870927)) (leaf 136901614280857)) (.fork (leaf 593) (leaf 1124119076801887445271303995462))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4292929)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 444985893593) (leaf 124801751212099)) (leaf 4325717))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 625)) (leaf 42336097181701)) (.fork (leaf 136901614297269) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4407723)) (leaf 464315605771)) (.fork (leaf 693292364427837485998026178580) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 1010224360840251973481320742936)) (leaf 4522465)) (.fork (leaf 1228113899115955198964373258352) (leaf 137997233119339))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 33, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4538781)) (leaf 615)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 99509896421429)) (leaf 4506089))) (.fork (.fork (.fork (leaf 4424189) (leaf 45099130993)) (leaf 436126442177)) (.fork (leaf 4522431) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 673482904471784551806394269704)) (leaf 52822711)) (.fork (.fork (leaf 137997233119323) (leaf 112705378295877)) (leaf 4522493))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 85221748859011)) (leaf 4227333)) (.fork (leaf 140204713140347) (leaf 113810124955783))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 57596769)) (leaf 138005018599603)) (.fork (.fork (leaf 123709622509781) (leaf 51129505521691)) (leaf 54431396159491))) (.fork (.fork (.fork (leaf 51809779796) (leaf 72019286745091)) (leaf 103915996995637)) (.fork (leaf 4473335) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 881482221023039860632889884708)) (leaf 106114751766673)) (.fork (leaf 113809185431687) (leaf 72022508003331))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 112707257475149)) (leaf 89620063739907)) (.fork (leaf 455456154355) (leaf 140203907735759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4571565)) (leaf 4407759)) (.fork (.fork (leaf 51407077454) (leaf 141304224768237)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 438945358537)) (leaf 62128917192777)) (.fork (leaf 121509793800269) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 55974555)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4972718) (leaf 471966950177))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 55040553)) (leaf 4440493)) (.fork (leaf 70926889525345) (leaf 29140078338053))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 95118829920301)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 4571529) (leaf 7129)) (leaf 53002939))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 141304224686305)) (leaf 841863303177095435342177665044)) (.fork (leaf 101716972740661) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 55237185)) (leaf 114912724066449)) (.fork (leaf 31339638497305) (leaf 4571545))) (.fork (.fork (.fork (leaf 4424109) (leaf 124806046703747)) (leaf 4268551)) (.fork (leaf 56531679) (leaf 95115071168557))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(incC true 27 55 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(limitC h true)⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 53328528793617)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 67626206978075) (leaf 138005287166179)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 67627415068771)) (leaf 454248047345)) (.fork (leaf 4456905) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 70926620958809)) (leaf 134702322458677)) (.fork (.fork (leaf 64328477483107) (leaf 103916265447477)) (leaf 681))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 15971647750865510403)) (leaf 112707257376845)) (.fork (leaf 4424105) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 53614971)) (leaf 645)) (.fork (.fork (leaf 469013799703) (leaf 141303419248833)) (leaf 56859399))) (.fork (.fork (.fork (leaf 72020360486915) (leaf 4538849)) (leaf 4456927)) (.fork (leaf 2631743855013002399413158475791326184317681676) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 88521223397525)) (leaf 140202833862815)) (.fork (leaf 4407767) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 4538769) (leaf 121510330736797)) (leaf 4456945)) (.fork (leaf 4424149) (leaf 4505987))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (leavePort h 21 (sub (by decide)) [21, 24, 18, 30, 6, 54, 85, 88, 82, 94, 70, 118] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 54155709)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 72022507954179) (leaf 137997098901595)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4506097) (leaf 118209782145159)) (leaf 1188499817268446144018875940960)) (.fork (leaf 95117218521101) (leaf 121506840682651)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 119311441666247)) (leaf 56171187)) (.fork (leaf 99516339658901) (leaf 53746059))) (.fork (.fork (.fork (leaf 48453926946) (leaf 1109271653573455062323789299776)) (leaf 727958917284696619459446849542)) (.fork (leaf 57039645) (leaf 55810695))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 132506252353741)) (leaf 54876693)) (.fork (.fork (leaf 132506789404841) (leaf 54499815)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 130306155323469)) (leaf 4456953)) (.fork (leaf 4211023) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 124807791796355)) (leaf 4260161)) (.fork (leaf 1005271995260933923337441165334) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 46173003905)) (leaf 58384669)) (.fork (leaf 1129071441495703231432567619656) (leaf 226))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(monoC true 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 141304358969585)) (leaf 35736342732817)) (.fork (.fork (leaf 56548065) (leaf 140203907735783)) (leaf 124801348558915))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 57990033)) (leaf 469282267927)) (.fork (leaf 4358441) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 123709085573325)) (leaf 4522397)) (.fork (.fork (leaf 44) (leaf 4407779)) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 123708011454617)) (leaf 85218258313243)) (.fork (leaf 4473315) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 4424137)) (leaf 99509627953173)) (.fork (.fork (leaf 461496689413) (leaf 87421711769627)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 42145980485) (leaf 43435608825863)) (leaf 4571547)) (.fork (leaf 85214097530891) (leaf 734096635537178628)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4473337)) (leaf 4325661)) (.fork (leaf 124805644050563) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 62125695688749)) (leaf 87421577486363)) (.fork (leaf 437603017411) (leaf 54430590853123))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 66527500738633)) (leaf 58186665)) (.fork (.fork (leaf 42334217707533) (leaf 455321920243)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 67626072694811)) (leaf 140204578889919)) (.fork (leaf 57416523) (leaf 95110776053773)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 441898509007)) (leaf 4587989)) (.fork (leaf 53330676293663) (leaf 4440451))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 58384737)) (leaf 118211393167559)) (.fork (leaf 101716973658265) (leaf 139104933028021))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 44535388446733)) (leaf 140204578857083)) (.fork (.fork (leaf 136905641205941) (leaf 136904835899561)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 54352341) (leaf 4424089)) (leaf 4571537)) (.fork (leaf 56908557) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 52642485)) (leaf 4522491)) (.fork (leaf 123709890896077) (leaf 133))) (.fork (.fork (.fork (leaf 55614063) (leaf 66528037642313)) (leaf 55433817)) (.fork (leaf 792339658304644129070137081888) (leaf 128108474425541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 8, 38, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 134702322327605)) (leaf 1044890913106887354177939357734)) (.fork (.fork (leaf 31339772813353) (leaf 66524279119897)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 673) (leaf 57072417)) (leaf 121510330736837)) (.fork (leaf 57613155) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 92919001391241)) (leaf 124808194449539)) (.fork (.fork (leaf 99509896388629) (leaf 657)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 140200686117047)) (leaf 599)) (.fork (leaf 48856629288) (leaf 12645390409731))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 43433863553039)) (leaf 54494462076)) (.fork (.fork (leaf 92918464454791) (leaf 437468783299)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 4563499) (leaf 107212249784323)) (leaf 15971660945005240323)) (.fork (leaf 123709622509721) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 99517816152117)) (leaf 62129454227497)) (.fork (leaf 4571549) (leaf 56711925))) (.fork (.fork (.fork (leaf 4571585) (leaf 97318389293101)) (leaf 1084509830362490931463398277174)) (.fork (leaf 35738356211759) (leaf 4440499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 62129722662957)) (leaf 66526426767385)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 29139004465157)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1257824460501553204927940493436)) (leaf 123709622509769)) (.fork (leaf 72020360519683) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 48934106603545)) (leaf 66526426865737)) (.fork (.fork (leaf 140204578660475) (leaf 4555257)) (leaf 43432789794823))) (.fork (.fork (.fork (leaf 4571523) (leaf 4563499)) (leaf 56138415)) (.fork (leaf 101716973494325) (leaf 4260121))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 29139004497941)) (leaf 4587977)) (.fork (.fork (leaf 70927023349823) (leaf 140200551833759)) (leaf 4571563))) (.fork (.fork (.fork (leaf 435992208065) (leaf 42334217674757)) (leaf 1109271653573455062324326301760)) (.fork (leaf 132506789388457) (leaf 4505999)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 26)) (leaf 120407194820635)) (.fork (leaf 4489725) (leaf 53401953))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 1208304440598833875863278780520)) (leaf 792339655980340863884071403552)) (.fork (leaf 4342093) (leaf 132506252353681))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 112706183602245)) (leaf 4522421)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 53332555702301)) (leaf 4260225))) (.fork (.fork (.fork (leaf 4506029) (leaf 56154801)) (leaf 110512261111943)) (.fork (leaf 29138736029701) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4522393)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 109410601984131)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 43756789853) (leaf 649)) (leaf 467402990357)) (.fork (leaf 4555177) (leaf 5014111))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 123708011454623)) (leaf 4506061)) (.fork (.fork (leaf 62125695672361) (leaf 89619258433539)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 123709085556937)) (leaf 473443525411)) (.fork (leaf 62127843385361) (leaf 62129856700463)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1109252612881106658073752371264)) (leaf 123705863954577)) (.fork (leaf 45636067449) (leaf 141303956185305))) (.fork (.fork (.fork (leaf 40132468775) (leaf 35736342732825)) (leaf 136903762026697)) (.fork (leaf 100615985488007) (leaf 112705109844037))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 475188568873)) (leaf 54303183)) (.fork (.fork (leaf 4276503) (leaf 72020360585219)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 140202833862863)) (leaf 931005867666333555936184696888)) (.fork (leaf 437334549187) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 132506789388489)) (leaf 443509318355)) (.fork (leaf 53332689936415) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 450892194535) (leaf 990414902064898750246649167888)) (leaf 74225826193411)) (.fork (leaf 1163737994057491022556762914902) (leaf 440556167885))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 72019286777859)) (leaf 48934106603603)) (.fork (.fork (leaf 647) (leaf 4555255)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 4325659) (leaf 469148033815)) (leaf 1054795642494563965795006758954)) (.fork (leaf 583) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 85222151577731)) (leaf 4276521)) (.fork (leaf 641) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 4260135)) (leaf 4407803)) (.fork (leaf 86322065793051) (leaf 140204578791547))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 432904823479)) (leaf 4227373)) (.fork (.fork (leaf 57465681) (leaf 4440525)) (leaf 57269049))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 70926621089889)) (leaf 87421443301511)) (.fork (leaf 4432411) (leaf 747768376060085868192602603534)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 648721082183211673325238550535)) (leaf 55253571)) (.fork (.fork (leaf 99515801968661) (leaf 473711993635)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 58219437)) (leaf 911196409186092209084383756336)) (.fork (leaf 4497955) (leaf 950815326183454880137596502112))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 140202699579599)) (leaf 4456887)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 57432909)) (leaf 4489627))) (.fork (.fork (.fork (leaf 58384681) (leaf 46574649350)) (leaf 653)) (.fork (leaf 56482521) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 51132727140421)) (leaf 35737953542169)) (.fork (leaf 35737416622125) (leaf 4358465))) (.fork (.fork (.fork (leaf 4506083) (leaf 5021876)) (leaf 53582199)) (.fork (leaf 1059748007188411278803332268172) (leaf 1168690358751333830316596068440))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 679)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 58384665) (leaf 132506252353737)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 53598585) (leaf 127008828350631)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 128108608643271) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 85214097530899)) (leaf 16408510665058967587)) (.fork (leaf 50601672770) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 56875785)) (leaf 54122937)) (.fork (leaf 91818818592899) (leaf 132506789404873))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4309289)) (leaf 129208120270947)) (.fork (.fork (leaf 4276505) (leaf 4407695)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 57285435) (leaf 53328528744465)) (leaf 137996964552795)) (.fork (leaf 53959077) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 688339999733990172990103502854)) (leaf 46843117578)) (.fork (leaf 53823291506) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 4366867)) (leaf 4301323)) (.fork (leaf 80823433846787) (leaf 58384719))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 48933972287513)) (leaf 434515632827)) (.fork (.fork (leaf 120407060602907) (leaf 4506057)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 62127843434573)) (leaf 122608365592731)) (.fork (leaf 448207512287) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 985452865374135659451705769998)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 58384725) (leaf 55531042086981)) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 139104664461493)) (leaf 70926889394241)) (.fork (leaf 55530505150469) (leaf 62127843418185))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4342045)) (leaf 68725718556749)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 132507057823917)) (leaf 55024167))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 114912724066501)) (leaf 52231030431771)) (.fork (leaf 70927023611969) (leaf 1104319288916514748262167855166)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 451026428647)) (leaf 955748349207967563039883952259)) (.fork (leaf 136905775308983) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 4407791) (leaf 141304358904033)) (leaf 139104127393965)) (.fork (leaf 970605443289509498214958530568) (leaf 47782756376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 118210990497927)) (leaf 99517413531813)) (.fork (.fork (leaf 453979579121) (leaf 118207768879239)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 56679153) (leaf 97318390276241)) (leaf 4399639)) (.fork (leaf 4407711) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 95118293082253)) (leaf 4440573)) (.fork (leaf 53008689) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4571561) (leaf 1049843277800703140339202981928)) (leaf 4473301)) (.fork (leaf 136905372803273) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 100615985504407)) (leaf 4489643)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 85218258296859)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 16084304263614980227)) (leaf 4555235)) (.fork (leaf 1223161534422098876556561989742) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 109411541508227)) (leaf 72022507970563)) (.fork (leaf 54428443107331) (leaf 124802288148579))) (.fork (.fork (.fork (leaf 807196751205662003570263212038) (leaf 693292363247137775041065943048)) (leaf 4522389)) (.fork (leaf 80814775779332) (leaf 50467438656))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 123709890863261)) (leaf 72019286728707)) (.fork (.fork (leaf 4424177) (leaf 4456841)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 54139323) (leaf 66526963769429)) (leaf 47833655336967)) (.fork (leaf 53332555767837) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 67627683438643)) (leaf 134705812644067)) (.fork (.fork (leaf 34636696870935) (leaf 53975463)) (leaf 15935667331822084195))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 445120127705)) (leaf 91819355463811)) (.fork (leaf 55073325) (leaf 26941055115281))))) (.fork (.fork (.fork (.fork (.fork (leaf 16404059292234702979) (leaf 42951385169)) (leaf 4407703)) (.fork (.fork (leaf 53330676293661) (leaf 66528305913909)) (leaf 4538755))) (.fork (.fork (.fork (leaf 4260137) (leaf 87421577420827)) (leaf 55958169)) (.fork (leaf 138004481728715) (leaf 437737251523)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 762606125262424593148619816980)) (leaf 1084509830362490931464203714614)) (.fork (leaf 4374789) (leaf 4555199))) (.fork (.fork (.fork (leaf 49796268086) (leaf 117110136348821)) (leaf 123710025162911)) (.fork (leaf 473846227747) (leaf 38521659407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 119307817394313)) (leaf 35737416605737)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 125909316690019)) (leaf 4325657))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 127007486189767)) (leaf 4473241)) (.fork (leaf 1158785629363652716749034520660) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 747768376060085867642511212558)) (leaf 70926620958785)) (.fork (leaf 4522451) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4538779) (leaf 4407755)) (leaf 871577492225609516479488393296)) (.fork (leaf 4276533) (leaf 66527500509225))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 127008962797667)) (leaf 464718308107)) (.fork (.fork (leaf 44535388905489) (leaf 1105924)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 92919001325703)) (leaf 990414901474535384244131266576)) (.fork (leaf 655) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 841863304062557166928214507588)) (leaf 45631544647683)) (.fork (leaf 127007083520135) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 56302275)) (leaf 54680061)) (.fork (leaf 57449295) (leaf 4211027))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(monoC true 11 4 (by decide))⟩,⟨(monoC true 26 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 467671458581)) (leaf 139103053652125)) (.fork (.fork (leaf 16480603444543774819) (leaf 4465183)) (leaf 56351433))) (.fork (.fork (.fork (leaf 4538837) (leaf 35738356146207)) (leaf 67627683438675)) (.fork (leaf 4325697) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 140200686117023)) (leaf 35736342749201)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4489665)) (leaf 34637770711055))) (.fork (.fork (.fork (leaf 53926305) (leaf 30239724216359)) (leaf 53332287332425)) (.fork (leaf 95111849844781) (leaf 54319569))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 132504104607917)) (leaf 123705863938193)) (.fork (.fork (leaf 4210971) (leaf 1129071441495734758279226654792)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 4588005) (leaf 4440571)) (leaf 99513654485013)) (.fork (leaf 58399683) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 55531042054213)) (leaf 53332555767885)) (.fork (leaf 443643552467) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 88521357615247)) (leaf 1129071441495734758279361364040)) (.fork (leaf 35737953558581) (leaf 4407707))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4465183)) (leaf 53331750395977)) (.fork (.fork (leaf 47834058006599) (leaf 34637770743847)) (leaf 90713266429989))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 4489713)) (leaf 127005875314855)) (.fork (leaf 68727597867061) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 101717107974297)) (leaf 58006419)) (.fork (leaf 139103322218653) (leaf 4555265))) (.fork (.fork (.fork (leaf 58384741) (leaf 137996964618331)) (leaf 846815668756404478836625424406)) (.fork (leaf 85214231748619) (leaf 4538829))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 1158785629216065251710269030484)) (leaf 58384717)) (.fork (.fork (leaf 53795217) (leaf 53332287348761)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 4456857) (leaf 62126769446957)) (leaf 139105067163771)) (.fork (leaf 4522457) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 134702859460661)) (leaf 4407719)) (.fork (leaf 128106594902153) (leaf 56498907))) (.fork (.fork (.fork (leaf 4440533) (leaf 4268551)) (leaf 4325655)) (.fork (leaf 4309265) (leaf 4473299))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 82] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 130305886871629)) (leaf 55401045)) (.fork (.fork (leaf 123709622493337) (leaf 123705863938201)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 475054334761) (leaf 57730333745221)) (leaf 629)) (.fork (leaf 120406926319643) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 136904298930391)) (leaf 53332690001951)) (.fork (.fork (leaf 48051224604) (leaf 585)) (leaf 4210983))) (.fork (.fork (.fork (leaf 55941783) (leaf 136904835915945)) (leaf 4456943)) (.fork (leaf 58384761) (leaf 56335047))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 1138976170883411369896697168012)) (leaf 53778831)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 99517815234611)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 447939044063)) (leaf 53942691)) (.fork (leaf 1188499817268455153417153937504) (leaf 89619526868995)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 466060649233)) (leaf 439079592649)) (.fork (leaf 15940171481205268579) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 55220799) (leaf 4505991)) (leaf 106113677910169)) (.fork (leaf 52883652708) (leaf 17044242358287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 118, 38] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(monoC true 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 1143923699357457876775989264462)) (leaf 139100905971885)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 836910939368709853920291733522)) (leaf 4555191))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 1084509830141125496230477217846)) (leaf 445254361817)) (.fork (leaf 631) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 891386950410734484999266664520)) (leaf 45501833335)) (.fork (leaf 14844279480323) (leaf 4424141))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 46734412161093)) (leaf 53331750412365)) (.fork (leaf 48934106505241) (leaf 4473271))))) (.fork (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 137997233135739)) (leaf 132505178546321)) (.fork (.fork (leaf 457201197817) (leaf 732911281978543932467369508872)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 67627817787491)) (leaf 1049843277800734667185996464168)) (.fork (leaf 473577759523) (leaf 4440469)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 50064736314)) (leaf 4588001)) (.fork (leaf 55761537) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 44964896879) (leaf 113810124972175)) (leaf 72018749874179)) (.fork (leaf 69826572574767) (leaf 4506027))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 26941189365801)) (leaf 114912724033613)) (.fork (.fork (leaf 4374801) (leaf 120406926254107)) (leaf 54335955))) (.fork (.fork (.fork (leaf 455724622579) (leaf 76424849481731)) (leaf 39035280089091)) (.fork (leaf 123709085556881) (leaf 4440565)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 127004935774343)) (leaf 57088803)) (.fork (.fork (leaf 4555179) (leaf 4456849)) (leaf 4211015))) (.fork (.fork (.fork (leaf 57793401) (leaf 577)) (leaf 67627280851043)) (.fork (leaf 4506001) (leaf 125906229502117))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 16476112489837125755)) (leaf 4497955)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 56515293)) (leaf 58384727))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4555237)) (leaf 56892171)) (.fork (leaf 70926621089897) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 1049828770395719859609753681960)) (leaf 136904835801289)) (.fork (leaf 58022805) (leaf 42414448713))) (.fork (.fork (.fork (leaf 57056031) (leaf 86322064891931)) (leaf 125909315919971)) (.fork (leaf 121509793341517) (leaf 133606166782051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 28 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 53689057392)) (leaf 141304358985975)) (.fork (.fork (leaf 623) (leaf 633)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 129207850852451) (leaf 1267728283084220674327277469824)) (leaf 70927023743073)) (.fork (leaf 4227417) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 1238016210762704572061983604852)) (leaf 693292364427837485998026178568)) (.fork (leaf 112713566101581) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 72018481422339)) (leaf 455590388467)) (.fork (leaf 871577492225609516479488393248) (leaf 123708011454621))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 42280214599)) (leaf 95111849811981)) (.fork (.fork (leaf 106113677861009) (leaf 106115288703129)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 461630923525)) (leaf 452368769771)) (.fork (leaf 30238247673863) (leaf 822053845287203942044074016780)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 35736342749209)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4588017) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 43433863536647)) (leaf 24740957888517)) (.fork (leaf 54532587) (leaf 116008879808643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 53, 113, 117] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x194a65bc6ad1963081465ac885048a27446598cb515522ac46584cb5996a0aec3bc8885066609145128075172213aa65ac0eb092a23f463e8aa712962e245c584eb144a19d4199877899672aac5598cb194ce31f44a58caf901623f2656c51d102d32ae5578ab715861d740d64ca9889e0dac083879714da179c06689b501c223ba651c44f17a22f2c6514ca785d6319c1944ca59206182c4b988171931328e543802f0c6a32863298ae3051d327e5578ab714ce31f44a5805311fa202c64ec41b09d5326e0b5849f0cf6147464cc3cf182e07e264bc653191a2f3c52184eb048a01d264ac24700a9324e4e58c8e992319c4647c793086132366468ae315d60a3c5e38a24991b194c5e28bcd051e2b945124c8b88862dd43d44c89888631643d44c87990e316c5bc8442990f2d3c1754c859316320e53a8356990311e441287ec98ff11e425587ec98fb1bf42f04c7b8e1215c263cc3590ae131de452857098eb14f42b84c73887e15c2638c5b90ae131be01a857098db28d42b84c6b845e15c2634c571081206e2633c571138206e2632c571054606e2631c5710fe606e2630c57108fa06e262fc57111d206e262ec5710aee06e262dc571037a06e262cc571072a06e262bc57108aa1fb262ac571016a1fb2629c571141a1fb2628c5710d621fb2627c5db0cc1313610c866098971d543304c4987e21982623c0490cc1311652d866098871fb4379857098831fb41a38570987f1fb44488570987b1fb42928570987724ac3f64c3987a21fb261bc6db0fd930d619587ec986721e43f64c318a121fb2617c7fd0fd930b624387ec98571ce43f64c298fda26c423c4c278fda195c23c4c258fda0a4423c4c238fda1f7c23c4c218fda11ac23c4c1f8fda032c23c4c1d8fda289c23c4c1b8fda1b3423c4c198fda0c6423c4c178fda219c23c4c158ae2075406b4c138ae20ea406b4c118ae2005406b4c0f8ae22a4406b4c0d8fda1fe41c84c0b8fda120c1c84c098fda03741c84c078fda23b41c84c0593d21982601c3050cc1300642b866097ff13543304bfd826219825fdc93b0cc12fe62e8866097ef0f2c3304bf58cc200cc14e4bf38cc221d414e4bf18cc2053c14e4bef8cc217c414e4bed8722025c3f64beb872227d43f64be987221a443f64be787220b743f64be58a36035a5f1c16901ad2f8603d80d697bf275c06b4bdd8cf2035a5edc72d01ad2f6646680d697af119406b4bd581ae287c4714bd381ae0c3c4714bd181ae138c4714bcf81ae251c4714bcd81ae17744714bcb81ae086c4714bc981ae0fcc4714bc781ae012c4714bc581ae29744714bc381ae1ffc1c84bc181ae12241c84bbf81ae037c1c84bbd81ae23cc1c84bbb8e3619825dcc3690cc12ede45d8660976b0e440ca80d697670e444ca80d697630e4431980d6975f03a41c84bad91f60e425d5c58707212ea60eb8390974f0eac1c84ba5802e0e425d1ca9307212e863958390973f0de41c84b9d91920e425cdc391026e00025ccc391128600025cbc3910baa00025cac391042200025c9c3910e9e00025c8c39107d600025c7c391008600025c6c39114a600025c5c3910dda00025c4c391068a00025c3c1b90e7e15c25c2c1b90ad615c25c1c1b9136e15c25c0c1b9052a15c25bfc1b90fca15c25bec1b908e215c25bdc1b9145a15c25bcc1b90da215c25bbc1b9064215c25bac1b910de15c25b9c1b9110e11e25b8c1b90a2e11e25b7c1b912de11e25b6c42905392dae042829c96d31a1414e4b6790460a725b2c479095206e25b1c47901fa06e25b0c479121a06e25afc4790b3e06e25aec65108f12d6e146847896b31f6423c4b5788f204fc3f64b5588f2177c3f64b5388f201443f64b5188f229943f64b4f88f21bec3f64b4d88f218743f64b4b88f21e443f64b49837204cc4714b47837224f44714b45837208344714b4388f219540004b4188f21f740004b3f950a0a7259ec16f05392cee4bb829c9673183c14e4b3784a60a7259ac78705392cce213829c9663277414e4b2f8d020a72596c2cb05392cae40f829c96530a740328660964f0a744e18660964b199c14e4b23853a0a943304b21853a1fd43304b1f853a11fc3304b1d853a06fc3304b1b853a0e5c3304b19853a1cf43304b17853a0e243304b15853a033c3304b1388a20a72588c00105f611e2587c55b11c52c360d288e2961726944714b098c92238a583c28711c52c163e788e2960711844714b018182238a57fca1911c52bf635f88e295f729544714af98dde238a57bc8e30106035a57ac8e313be035a579c68311c52bc647180fb01ad2bbe471859d01ad2bb647183b701ad2bae471802101ad2ba64718a7b01ad2b9e471835d01ad2b9647188ab01ad2b8e471854101ad2b8647184e700012b7e471894900012b7614e832d0cc12b6e0ad829c95b3258c14e4ad78bfe0a7256ac23d05392b4e3b9829c95a3104414e4acf80020abc4714acd8a3e0002565c78300012b26000811107212b1e000891f07212b1600085b307212b0e00083c907212b06000803107212afe0008a3307212af600086d507212aee000832307212ae6000887307212ade00084fb07212ad6000814d07212ace000895507212ac600085ef07212abe000822d07212ab6000876907212aae000840707212aa6000806107212a9e00089bf0721) (q (ReplayFast.packedGroup 6 0x36040aa8d4700e61b5c0ee85bb071603c26f8c9d90d3537be5b18b611b4e1a8c3dd4ded9b022d8c5b08d9515fe03b42c48b03006e1b2415b8521176e2ffc648852d1bd736a41148de98f7608d2648c761129a285c4d18901073207746ad864e9bcf1b046f2c38b001d377e3ed81a91b0236c46ef87fb1bca2bfc0768589160600dc36482b70a422edc5ff88391b2a36c43ed8bc51a3234b46908de71922223c1a180a114061f6a6f3c64f0142071c28283810e6613641858a1700d2111c05389010a0e0bb40ee888b0b6e354c6cb8dbf125d37966d8869a9bc70e7c26880089bc32a941c58a969bbf23fc69282e4998f2e645ca8a2515722bac65984eb198e106c64689690e3a376c3714ddd9bb2103c5a98b5100761dc41ea82ab171e2e545cd8cbd035a091466a84b30f2e29b42f380cd136a03844774ccb95c62b943298a250e3a332a6edca090b9537665a98dd508661c041128a290cb615fc4774dd7820e0dac65887b30a9e1c742e584b30ca606b45758b8d144a32f465bca43048937562d58dd51232065c65b4dd599aa06b41228dd3971a2e4c65e4ca7994e374c3f6821708f1374e6e9857109c206e26e9c4790d0e06e2653cca71ba611e416781b89ba715c442f81b8994f1fb42ec84789937326c6538c8708b2082c64d8dd11b8e374a653cb4f170a329a6e9c1fd014a22d4489878f14be21844d58b4b16a22de45c2832918be110c31284b7151628441f38ca50abe1b0c1fa8617095a1c443d6811f0556307461283cf03f225cc0794dd196fe2e143d48c650651321e39084b7169e2dfc67082df078e321c175862518c237326e7c44305d6320c16f83c69b9b371c3d44c9b83fa029445a89130f1e297c510855f16962d4464d837d08ce0fd430b84ad0e221eb408f82ab183a30946564dcb896e18942214dc995ca2b8c5e88bd317aa194c5128cbd11de091452185cb14121c7408382d70f2e06b45368b9b0bce0aac06685bf136a1dc40704dc794ea1c1a641cc830309321664280989b8b22f465b4cb1815e32c265ac9351969323e1308c8e9b87024c4f64dc18d1a0b4a6dfc82b095d36f608189149b7716a40f74db9878200aa6dbca830e2d36d61b388b89b67152c0c94db1932618c26d7c2730f6136b622680a89b5728043534da985e6211a6d3c4c90249369651f86de9b470cbc43f4da18a1e05726cfc9650c01367611f87749b3710540384d9981ca23e26cbc58303a536561d280129b272a3c3924d9186e623126c7c99f0c81363614087c6992715446494d8b8336324a6c4c99b1925361e31d8c929b0b09f46494d838f7a324a6c0cc93085e19826bfcc93011e1982602cc05192535f62d28c929af707ac6494d79877a324a6bbc027192535d653f8c929ae71c4c6494d7186ca324a6b7c8b7192535b62a48c929ad706446494d698562324a6b3cc93100632426b2cc93091a32426b1cc9301c632426b0cc9311ee32426afcc930b0232426aecc9303a232426adcc93074632426accc93002232426abcc93151a32426aacc930e4632426a9cc9306e232426a8cc93118632426a7cc930aaa32426a6cc930f3e19826a5cc93087619826a4c6fd00d9351e4e38c929a8b19b46494d43855a324a6a0c6fd0b9134fe37e83da9a7b1bf426d83909a771d2c6484d3987c2324269bca47192134d63738c909a670cdc6484d31992200b414e4b3f967e3242697cc910e320a72696ca03192134ae3548c909a530bd46484d2790923242692c4cb1921348e0938c909a4317146484d1f8406324268ec3d71921346e64987271921346664983751921345e4638c909a2b32442ab8c929a2732440d08c929a2332444d08c929a1f32443218c929a1b32441418c929a1732443e48c929a13324c22e8c909a0f324405e8c929a0b324450a8c929a07324435c8c929a0332445278c9299ff324431b829c99fb324413c829c99f732443da829c96272c4c6484cf999220a2c6494cf788d2324267ac0c7192133ce5118c9099e31b146484cef86263242676c863192133ae37e81e099d31a842a385a30f1e09744898155116a2504224806899cf32a40954ce5905a2a1c13b884d18fa23f4533874707ba1454095841b089e202c1b5894b05ae2ad40d64ce397ce2fac5fb4ce1990629d41348707030a2de45bf8c8899bf003c66ec38b0a4d336e4108c91167e2cec64a4cc786d62e645ca8b8f198a1ecc51285cb157232cc3718cc709d533664b28c9319222cfc5b28b5f180a18040d589ad0e262c9c5ff83830d922c4c5698b2499af2a0c2a582f30e2e2d8c5af86ff1132064c42382fd15b6092a66accb71962153c45e8a09015e172c5218c8c995b0f3c65681f899a709cc3d88c09181a2422668c90312e607e2666caaf156e2af4560875c999f32c45788aef15d2333c5778ae9198a0a3c5e28bc9199a194a667ca25178e2f3414786530e3a02ba666ccbd0e3a0914665ca091993172c5214cc792d2106a662ccb106d602bc3d9871d0b96194c5218bcf1987091465e4cc1902220fa65fc99f0c820a4a65ec9d1197a2a9c554894b09d601d424a4cbd98fa23f4075880b00ea252c55884ea992f32dc6588cbb0a9e28242e588bd015e3234521824500ea325c2758ae317920a3a64bc6ad0a9e28242e580af117a325a65dccb1196e22f42a780af15ce2bb465cc28f178a) (ReplayFast.packedGroup 6 0xadc0ee8d671a86248c3ed8dc31a4a23fc3af4c9d806e0af42f183fd1a32349c410856f0142079c41f4cb3957232746594df39a5e0af441083fc959f34bc0958c8d12d20dac5c68b93197a09145cb8b6516c2348c7208acf09d6106c6598a251486172c50487b30e3a0a3c5e28653122e178c57f81e303322b643ae4c8d86d61b8c1ee85cb14121ecc38e8c8c9bdf2d845af8dc302da1834660883f013e02826efc6cf0361394e6778ad919f6377435085470b4609747298e0d1a8e05540058cea9ca724c415a8c8e9c272edc6c08d43060238340ee8db300e6384c0aa4e3d856a391e4988c8e9c4b14840b6803713123892706cd811776105c0ee4e19992e03ac47e8c7d0a9e282465a8e079c0e1f6a67fcb8f172a32f271fcceb0aca01a272ac5fd11de20042b4846d028a016c30f82d706d6113c09584f90bda1e3c48988b5014a2d4466a84b30f2e261c53685e709e203344da88db01c21dc44b085bf05562e3c5ca8b991736301c6058cbd198e0f7452181630b96133c50487b30e3a39546658e3f19fe2cbc54c4cff95b62cfc5738ae509f22d945af8b53164a2c4c67d838304422cfc56d8b5f09f22d945928cff162621c43b3878f1bba244c45a84491b0238cc54c4e3f8d9238fc6c68e19167e2b6c7288e4f1b022d945af8b57189e2ee470680371c961f6c72388d90e762a7c1858a1711ca16d471e8b2519fe391270cc931056a323a71fc4f9167e2b6c3648e511816301c5cd8b951b022d945ab8e3f006e38646278bb91c761abc3db8a990616268c72088e509720e0c2b98e529c3324c415a8c8e9cab23843f5847709f21d9c6ee86a10a8e168c12e878f01fe244c45a8449051e2f143298e551c32377c6278bbb1a862bb45758c0b180e36045b18b6116be2d4c6f78bbb1a862bb45758d8116ca2d7c5a98d8f15aa38846f98c4f1816301c5b18b61093a205414289a308a627e44278e23006e38941a88e289be707746ca86b30ff634bc59c8b25130233ec0ff82209bdf1b2418081dd093a0a14229884f1b520c7c27a8703006e01a411a82b3133237bc11b82210a0a2b642b2851909ae05540b88df29bbf24c415a8c8e9cab2bb4575865f0fd611dc51884f904561d9c2028b6316be2d4c3ed8e550fb630346038d811bbe33e46868d111a1233c40aa80731b1613fc2dd845f01e202c41718dfd1a2234346fd4dfd83ba302c6038b791b2a37f405b84570ff600dc6ff8e0100a937f65b28b5f0d9207fc6fe8c8f100a2cbc592887d0c31377e3ed81a917322e3c6ef8ded11fe34944fd4ded8352303460387fb1bda38445ec8bdb0f7e00dc6f889fb0d3601a468c8d2d1a5203dc050838302aa360c30689111bea1b5a708cded035236044fd869b1a3234b46908d290142071c1c18d830c1a2fe43278a9708be237414b80d305b6244428283af00d139561108e551b6601cc20b8e1102a9395627c822b0ece017c72a8c0d180e36045bc8dad1a8e362c27f85bb08be03c41718e5716362c7c69787fb1c062fd45db89230d9205b42908589107e381401b4e039b0207746ca80b70f7e1b2401b898904bd395e6d68d47181a301c6c584ff0b76117c17180b101e233ec6c08b7916ca2d7c6fd81dd15b22c9472b8d2d1a4a02843fd860d016e248c3648c471c05395e6ca8c0b180e395c05b8e010ff5395e67786c9165e27ec4028b051bfa323a72ac15515b233bc67d800b19d5391e44183831c822a62729cd4b17ed38fe27c8b3f15b6394443885ed1c7e2ee46278e4b0fb62b6c59f8b9b172a36045b28b571532390472983831b2e352c4418d791c8e237a729cb6516c22d5c7208a79114e0e0c5968d9d1a961fec0978d731c92234a728cb6516be2c9c5fd8b2516260e0a723c38d1c8e1d0a727c20909a61f6c72580369c9b268c0e64e0d97720c7c71d8e0d1365392e6768adb167e2bd45098077042539261c087331c8f0c2c50b88e50b6a39162b98bf69c872d8c5af877f090a092a720cb6516be2c4c5958b249c7f24c415a8c8e9c7b2ee46278d8116ca2d5c06c85b5153215cc5958bf71a960e0a71dcbb9189e124418f884e9c732d945b08b271c6f29e454c4e359c1a213a6f4cd8f16c62d842948d950ef600dc248886d069e36d40948de89c67363c56d8b6516c217043858a791b3a365c16c81c7112a05ec6b68d95083a099c0bf87fb00d220fc60088d30b4237842b74e3187162a92717c837141538b641080ee9c57360420e877b0ff6193c29080369c5308d42628e2785661eea712cd8116f22d845af883f167a03bc6e1890b1246360c0504e239b1e2d8c5b0886d113a20fc11a8b3d098a1eec58189809c43350c6c08da91312099c0bf803700d220fc507885912ea387e0ee8901142e1d842964e1d9bba1a842a380ff122622d42248b6316c203441148069046a386e4ae827a9c33105c49882b5191d385e39d8e15876210d2709cb6316be38460058ad90efd383e4d183989c1b282c705c837153d38262ac857c9c0f341458f8b1b19de08ac3b386c90b1227ec58288949c0b1c1412f4e03967a20fa700cb2d1676201441f8c8f188e24c4367884e9bff36046e188211246311c41f4dfd9816301c4988ad5189e14a46d4884e9bf72d945af8add17762edc59289310d922cbc4028c8e9bf30c346fbc83703ed37d606981f7106e15b26f9cc0d180e))) (q (q (ReplayFast.packedGroup 6 0x27bc1858a171346269c54f87610f6e1f4465f834f14d238ec370825112ea36c46d08069014220fc4fe879b13c137ce665865305e237cc5fd8e3903320e0a567cacf178a134c1478ae7167e2b6c3ae8e411ca233ec1c18ce3069a16d45968a170ff61ccc2908dea959f24c44778913116a02945a88b9b055616fc3b880e1136a03342f38a6d0f2e041c5c68b93197a09145cb8ca9025632344b48cb3144a290c2e58a090e3a376411d8b6516be332c3298df315da2c9c5ff875d0ff633ec56c8d2f1649312e01b8c4b159e2c9c5ff8c030ff620fc3118e2c959f00dc5dc8c4f11de244c45a80a516a22e6c15585bf0ee203844da80cd0bce29b43cb8107171a2e4c65e8245172e32a40958c8d12d232cc5128a430b96282438e836b0f66133c5a98dd504ca376411d8be917ce26f414d87eb146221c427c822b1b022de467185b50226285c1428743093a1a5456784f90bda2cfc56d8e4b1c821f6c1c188831c452b3e1478bc50ca638a43ed8acf01da105c6278d811ace33e46a3892302aa370c26b80f7077e1c545848a9505ca342c5504acf9c1a02dc5674c4b91de1e3c48988b5014a2d445cd82ab0b7e1dc407089b5019a2d4c6ea84330e02253c54c4e11856a323a709c1ad1caa384c60e82ab0b7e1dc411d80e1136a03342f3894f14da1e5c2598cbb192e03ac24a88fd18fa2a9c4a58b8909d619d43028e111896325c07588fd18fa153c6588dc518da38945978a989c4b325c07588fd18fa2b4467d84f900be2d945af8b251a1a2a546754c6d95a2363c67d84f90ece2d945af8c6d1c4a2cbc54c4e25964a05ec59f8aff197131b65688d8f0ece097c5978a98989724c415a8c8e9c231b247088a9916a606b447788b5014a2d4460e82ab0b7e1dc407089b5019a179c5368797096637142a78cb11cae2ffc64b849501d623f463e8aa712962e246ea826508661c041128a290366312c6a68def0e66285c2da8381061623946c08b6516ae0ad42b98c8f17ee2ee44984e118ff638445968a989c273954477878f122622d40528b51048a33fc15585bf0ee203844da80cd0bce29b43cb84b3192e03ac47e8c7d19f6153c5048cb5196232ec5a98dd508661c044a78dd9047611dc27c805f1bba1a842a385a304ba11246538b6516be2d5c70988ef16a2091467f82ab0b7e1dc407089b5019a179c536879709663714571865315b62cfc573824509f223bc5a98dd508661c046538b6516be2d5c5a88bcf197a13ac5c68b8f14ce19d461582ab19f6181454e85bf164a0c2c3b88b270e7603844da80cd0bce253c53687970966153c5048cb5056a323c4988c6d165e2a62636ca6719e633ec56d85ed00be1b242588e4f177223643018e3e9c270a3c5e48cbd09d62b645c686751856181454e830b0b220e0408a8e13192e03ac47e8c7d15b237142a78cb1051e2f143298cfb09f22d945af8d8f18da2c9c5928d2f1c321fec6a186b31c1a38f2636cd8f192e03ac47e8c7d15b237145e2865319f6238427c8d8116ca2d7c6368b2f153131b65928d2f0ff638646ba86b30c9e31b46378e249c271b2470987db1ca602dc3fd8d2f164a2cb454c4def97fe367c6c08b6116be37bc6cf8cfb1b022d945af8b3f15ae2c947208b31163d37be1478bb71c0638143278dc302da37bc660883f070636e40778243053236a41c98e4d0525381667d8d191ae635ac1c181c7132e17a2701cd9f1b022cc45958b1f870620fc6b9816d0c9d395e09780b7194137d656c8cfb0c061ddc03487db0aca33bc6754df197722ffc5c58b89039a069c5ed89b311b236a418f84f50d9e090c3bb803700d220fc1c187db13b211042b289e097b704bc05b8bd697b30e4c72681b09c231fec6978c9701d623f463e8cfb09f22d945af8ad9164937b659c8b249c0338c449b4dff9672363c20e825e9bfb338c2da8113142e0a1439986951bf937ee1cc8143129937f62488c4f1b02367c29087bf0c9e35744914cf1991e20145978d8f08ee1d9c5b18b5f0402262456a824b14260a3c5e28653024220344c04e299a860c047064e239af2237a6f5cd730c9d37ce4778913116a02945a88b9b055616fc3b880e1136a03342f38a6d0f2e041c1b58b8d172632f41228b97195204ac64689691966289452185cb0f660a3c22b84911772313c6ec823b1b022de46718113050a127434a8e0d1ace248c2908acf8ff62cb45674c719bba1a842a385a3011a013452f878f01fe2d8c5b08db50b8e04a428282350db227fc0594e1d9bba1a842a380ff1b5208a470e89ff0469382e6c08c4f17720c7c67189b31c1616d264ecdef07052b3e4778913116a02945a88b9b055616fc3b880e1136a03342f38a6d0f2e041c1b58b8d172632f41228b97195204ac64689691966289452185cb0f660a3c6ec823b0ff62b3c5db8bc516a637544778913116a02945a88b9b055616fc3b880e1136a03342f38a6d04ca0e0c6ec823b0ff634bc3cb8107195236046ee86a10a8e03fc5bc8b6316c2172c2678a090e3a194c48b8c9d18e231b4623883f1be600dc22b8deb08ae2bb45758bb71a5e2d945af8d071a4e349459280a10fb62b641848d430eba387c1788da91c3937ae11185e301f22bfc47f8b0301421f6c1848d431bd6387a64ecbb71a5e2fa45f38d8119c616d40898a17050a1d0c24e8695193a2edc6978d8108ae) (ReplayFast.packedGroup 6 0x6d41c14e0b91de071c40088da98e338ac553894b092a325c259879714da179c06689b501c223ba6f9cb87081933166588cc50e3a28945e686529bd32a544984dfd8ade2e8414c4add95a2363c1a98b0f82f62bfc12f4e2b98fa23f40758c9709661e5c53685e7019a26d407088ee99e332dc5124e0d97722b645b18b5f1b52182418f84f5006e01a42b2851909ae284c0aa828f1a8e0772702cd731c0a2cac1c14e299412153c2598e538f2e23bc53680e10bce26d40664bdb9a5e365418085e31a4a1f6a6f8caa9154e23bc07089b5019a179c53687970966325c66a84950c0a252c33a8e45971213aa625c5cb0f660a3a701cb531baa10cc380894f019a26d407088ee993b09946f7ca6d0bce03344da8cbb81c223ba708c7db1c2201a26f2cde51549384e6ee86a10a8e168c046804d14be1e3c48988b5014a37645a98dd508661c045a78ca705d633845bf8b7916a2321c22c820b193628443e08a8b096e1a4c21e8625088631643d488ef1142384c6128c27055606b42df8e550ee208ec07089b5019a179c4a78a6d0f2e12cc65d8c9701d6125447e8c7d154e252c5c484eb0cea18146f78b53184e06b4477878f122622d40528b51184a0aac2df877101c226d406685e714da1e5c2598c97092a03ac47e8c7d154e252c67d854f141232d46588dc51baa09942198701044a28a40d988e10fd6035443884f90296017c6c08ddd0d42151c07f844916ca2d845af8d9f193a380c6258c4f19f62b642b28e210d9239146a583831c663902722cbb917fe2e2c5c4878f122622d46ee84491c8a268c0d388151be22f6c258865317ae2b8c7298e290fb539166c08b6516ae0a7c25c8e44989724c415a8c8e9c0701a47018d8f15a22cbc5928e05167e38641478161178a1acc329812118960a3c6a18d930e662a5c50b845f1202149c706868b1262216467880369897312c5b08b5f1b8614840b68037107e1c140774c4b835636743854e0397162e245b28b6316c21b245ff8e570c06380c1c08a9700120c2c22f82850fae2a941cf8c4b165638ac6c684b105aa1c2c3298bd7046a2c3c5db87bb1b520a4a715c009050a0e7c5ff8e2b15ba2362715cbff152e002422f8285154a0e7c62588d91c822edc59f828e9c072ffc6cf8d811c0532765a988ef0f1e244c45a80a516a2309415585bf0ee203844da80cd1baa10cc380894f153137be3fd8def165a2a626f7c4f9192e03ac47e8c7d0ff634bc67d8b6516be2b645924ded9a5e33ec5b28b5f15a237b2701ce031bde38146a58c9d0c9d38862b28ad919f62d945af8b2f164a38ce6868cea959f36b415489411a8a054a70cc54f1962371459f8e191971312e1c18d4b1ae6063414c4e1199de2b6467d856519d5384e47084f9029623bc6ee86a10a8e168c046804d14be1e3c48988b5014a37645a98dd508661c045a88e130fd621c427c876711de297c3c78ddd0d42151c07f8913116a11240528dd916a637542198701044a28a45a88b8d17262e5c5cd8cbd055609142df8771047632a4070812b136a06cc06685e7129e29b43cb8265020e0dac64689691966289452185cb099e28243d9871d1c22363c625893115aa2b3c6278ad5171a2e4c65e8245172e289452185cb14121c741b587b309f217b45b28b5f1b52099c0bf81d91312042c034883f006e08d42488e33131200dc248817f107e313c56a8d8116f22bd45e28bbb0ca638843ed8e2b180237f2715c5891b1e28c43b387fb1a5e2ce469285e316162252719c28f167e332c0948e33167e25d46008853069e2a642f28e41050a0e0c09685a1067138ce3fd8b39083a2c946888212959f2b3c6c784f90ece2d945af8d2f16722c9467d8dff051e2f143298aed092e1d740ff8980959f1fec5678c4f1b1e2f145dd86531c66363c5f48be7171a36045938b35167a338c1c1883f0b6a35cc0b68a17140e1d0c39988df0ade193c2d086b31a8138ce7198aff02f538ce6c7825e959f0a3c6658acf15aa365433b877b0fb600dc6ba85211c662c9c59e81011c5620fc6fd8de89c672cfc5738ad517ce36045b28b5f164a2c4c67d83830eba38cc54c4acf84be2cbc54c4c4b856a323a708cb8d172632f452f878f122622d40528b5117360aac2df8771195204ac47780e1136a03342f38a6d0f2e041c64681630d9238446ec8a5f0f1e244c45a80a516a22e6c15585bf047623843f580d5146221c427c8ddd0d42151c2d1825d16c22d7c4988c4b11de297c3c78913116a02945a88b9b055616fc3b880e1136a03345a98dd508661c044a78a9912622ee462788ef14be1e3c48988b5014a2d445cd82ab0b7e1dc407089b5019a179c5368797020e0dac5c68b93197a09145cb8ca9025632344b48cb3144a290c2e587b316a637541328dd904762fac5f38d8116ca2d7c567893111de297c3c78913116a02945a88b9b055616fc3b880e1136a03342f38a6d0f2e041c5c68b93197a09145cb8ca9025632344b48cb3144a290c2e58a090e3a2d4c6ea826508661c044a78df312620c7c2488db71772313c4778a5f0f1e244c45a80a516a22e6c15585bf0ee203844da80cd0bce29b43cb810706d62e345c98cbd048a2e5c654812b191a25a46598a251486172c3d98b531baa09946c08ddd08922d8c5ab8bc509a631c41478b3f15b639447208ce31c160e0c0fa85b50972)) (q (ReplayFast.packedGroup 6 0xdc3ed87fb099a254c6ba84251e063c6a724c6c909ea2ee47248b3f1b2a2be47288f1f0dc23cac1c14e4995b6084a7a6c931056a323a7a5c2211e962b5c67d8cf31e9a204c6754f4d967e2b5c67d8ebd1e560e0c6a58cf304263d346ca8b3f15ae33ec75e8b9b172a2ee47244f4d8d922cbc54c4f4b92620ad46474f499b32220c1808c8298df367c6978c6e9e8f34bc5768b6516c22d4c54c89170e16385c17882209e8b1e6c24d4d3f96261f6c69f8d2919de36945378db90bae36c47a1c8390cd204627a0c0811892363c5ca8b8f07020024185828514d60e7c09689b3149236343ea89849e7f002c0aa4ee99b1e1fec72b8d731366378c7754f3d977635fc79e8d4b164e367c72b8d731dd60e04399830b142e23942da8a990ae62cc47748bf69e7b1fec5968a989c4f2d8c5b0831f0e0600dc71382349bd32c4c56a876700be33ac6f4817a97b702dc3fd8b2d122e2f6a637c8ff1a4a178a641cd4b11be379465f4e1799f62b6475e4e1b80d207cc70d4e49964e2d945ab8a9916622cb441f87fb1892020460288971c923362700cbfb1b3233845a78ca705d62844545869316c62d7c4d78d130a32206c251879b0fb6028441f88831af220746248e009e3f3c7c6f38cbe9a2733d459f8b4f194e0bac5b28b6316be1f1456d89af042614645508d951b52099c3cd843703e6344c364883f006e08d470b8c8305be0f1c5938a110f822a2c63784b7164a189427c85389c2f2ee426687d513de042470b89b29e771f1456d8e429e7336c442c84d90a461f6c05085051a5a1cc441c4f37977239361cc8e4d197d3cd66c981189a232cfc27c85ed15a62cbc1098d111d793a7e6d68c0d180e39e45348e9f03ed3cce6cb84029c8f20147234f319b1e2cbc2e0817a9e5f2d8c5b08da90e0608d44ff8e1a9e5b0e0c795cb3f15b6390454c4c9996963262794c4f91d793c9e4b087fa9e4b09a43494f23831a227c4dd4eeb980a193c09e88d29e433c844dd8eeb008a30ec6154f21831a30ac78fcc071812085278ec30b153a30aa78dcc05084a225c0d54f1982fa27c2700cd4b1c013c5e1c588dc9e2b0fdc3be83169e270aa477f8a571db33a744494edb933a367c6028a4d1db23b6a788c46d09e13c3e71680089e1b12cc6e286529e17337454b4f09804619ac52b4f078bd60a82782c2b5191d3b460c68ed09d2b11b474a83829e0737ec44c4f018762029a77fcd4512821a2a77ec3c704d20b7a77dc9411cf93ade5af8b631d7a3adc28c4cad969632b277ccd3915413bd65c48b951de93bde5c58b991deb3b246384ebb896e3aec1f34c8b896e10f431288a119153bce49c885913c93bc63c780fe9ddf07f44b0823b18e216fc5c782aa9d1b3a343fd4ca5994a157a746c3c31d193bb66028d9f0b9e234a775cc0718121d42774cc49107d3b9e6d68aa09dcb2a2c05c4ee38ab2070a770c50d0ff53b7e6df879c9dbb185c41482349db729344ce852c9db337ec3274ed791de20042b44ed58142110c64186929da7015c1e28a689da30b9c0224ecf896e1ea4766c8a108792dc66d68b709cb715fc72d4e598366396264bc94f192d3a46748801a9bab09946ea4e8f9d1e19ea643cc870a39326e6438c9a9c03079c19c8e0105313b2e0fe85fd1d0e2abc5558cb5099e38a43b885bf05562e646788cfe9d6b3ad448e4e7594222a2c1754def83fa17f424583870fc221a41ff852f1bde39d416b87710b9616fc1558cff196e331a764c2ab1d8f16fc3b84ec598a231541934ec3871616ea760c4d100053afe64b894f019a26d407088ee9d7b2d7c5b28b249d772a2c5084cad990e307c6138cac9d7322d42244eb792b227ac1f14eb58f523ace45087a096e32dbc5b880049d63030c757c14307253ab63458bdd01152f0e6d58bc29bdf37bc6ea4eab87161b02644c4b7087a18944508c889d53292c12681f89d4f1f0441f4ea581de20fa751c2d1108200943164ea185ae1c7274fc8370ec13a063888e80993b37547148cb5193a1f6a74ec285143537266658cc29ccb2f4c5ea8e651b922e340d64cbb997626d274dcd81124532767118c9d0705388e6a58e229d330b5c0a28e9780b6187a74ac14500b6261a749ca2114bd3a461628e8f990e05aa746cd1d0bc53a2e26787da9cfb029445a8e7d12253a2638887ac9d0f113c1b582d71ce739cc30f4e8587ea3a0e30b84ac99a3334446780369d0309bc0344c85878e32140504e7f9346214273ec61712fe12b40aa87111cf209bc15480689cf7156437a4e799472359c36b4e778fc221a273aca090a9e12cc4c38e7380b623bc0a288010ad211b2738c46d028a016a6f7cdef04c92f0e5e18c0d182631540e04e6f81e626aa736cae317a2194c4778dc501c212cc735c9b51cd31e5c06685e714d9399e40b855e990f082c64384589ccb2b8c5e88653163e23ba731c3e7190e1f02730c3e712e5397e6de849a9cbb01bc1d08e5b8cb639665148225192f1c042198dd58b56375464b8aad156a1254660ca6712952c7e6e284b30f2e29b42f380cd136a03843b881fd0b7e17f42458801070e15a43f0846d10d205141ff805b02fa187c4f882d7005e1c742278a090256172c646896919662894521824519fe32f41558aaf14cd31be5fe8b69107d38962ac81ba98db2cb454c4e2d89a204b26efcbb91bbd37ae6a581b49c77) (ReplayFast.packedGroup 6 0xa3c569877116a638ac0d68a6717d22f9c75f847701aa1d9c6ec823b1bfe1fec6888d7317f213344298f1b084a2a5c1cc845f134602b4552894d0ade237c66b8db90de235046d8820f00d239544f04d11806e1dec5098d1115313a967528b2f15313a963648ad109f237b467d814b1d7a38643598e269a7f2b4467d84f9164e38dc7a0cd0d1d7938367108bb71b1e35fc15a8a99191e2f6c4988df51c1a0a4a710cb271c6538e65fd838315320bc40cc8e389bd333ec56884f91d7a343402f82b51532323c0908de91c420e0c2b788df05ee01a271bcbf9056a2a641c18f45991e04846f44e3397fe1fec6978e169c4f3bac7028a989c232fa45f38a99164e2c7458d8bdb1c822cc45968f3d070620fc3fd8a971c0a117c552856f11be16844418e109e7f2edc67d8beb17ce35fc57a8733142e24042da8bf7007e077467c8d471e7e33aa75dcb4f194e0bac5c28b79190e205c2af8861144226ac1948dd101e6317c6e389730886189475d4cc59962153c08384b3191a06b44b48b8d17262e5c6598dd715ee331279ecb27165a1fec7028eea9e8f12c46c789311c9e37d45dc88d8980f379446f4e51967e2b6c7284af98ff62cb46c78b3f1e6a349c4d98055001e2be44e9845f1c821f6c55283831e5b220c7114f4d838e298c6b8810d098d325659f8d9f165a349c2538c949e6b36542698209025e00dc3ed87fb00fe33b46928f349e9711d46ae89b89cab26bc0aa4e65969e329c1758b7f16f22d4c5a88c5f18ca110c3d48dc70c4a12dc5458a1107ce25cc07989ab10c2297c3c78913116a02947324cc7993617f447788010ad211b40a2805b0c3e2d4c5cc8b9b19fe06b412282d706d6331c52185cb0f6639545e58bd119960a3a72acb53173606b464d85fd11de20042b4846d028a016c30f82d719fe09146638a430b96282438e836b0f663a1c2678b95025632344b48cb302c6335425989870f2e29b42788b8f18e225846ee86a10a8e168c04686f7169e329c1758ce1170a2dfc5b18b6116be321c40b855f065228841888a5f009a26ac467878f01e6244c07f8973116a0f9c73184491422384c54585391b8e1a4c02f822b029613e443887eb11c239543d48f4b178a194c5768f4d1e5a301c7a38b9b172a2d945ab8f3c9e8f0e0c5958a98980f301c5ff8f470ff5301e6038da90d9e1c0c27a8e27107e08d40348b0d0d46397c4cc8221031633ec70b8ad91c65301e5a98b9b035a23bc400856908da051402d861f05ae33fc1228cc71486172c504871d178a194c7438b95025632344b48cb319aa12cc3cb8a6d09e23d1c5dd8b53173606b447788010ad211b40a2805b0c3e0b5c67f8245198e290c2e58a090e3a2f143298d7f06d61ecc74384cf172a04ac64689691966335425989870f2e29b427885e7019a236c5b28b6116be2d5c3fd8e57180e352c6cc8ee91ae6363477583810e662a5c004830b142e117c14288e50b6a2a941cf8cbf0dc201a47a28db90ade365c71b4f4597362e542b98bf718923d1441f4c0797762bb46bf8bc516a630246038b8f07062c4c7a08d3f162634646bb80a1013e29ba69fceeb0e662a5c0048a1708be0a1448080ad0d820e7c65f8d3f1b7a2eec6bf8af516c22d7c6a1833103ba01a44038441006e14d424d4d3f8fb634fc69482210bd2066454c4f4196ca2d8441f80811e8226b47758d9d0d4a071c54c899700393cb654c86c902422cbc438876716ca2d8456a870b160222527a6c931056a323a7a5c4f90bda017c67f8245198e290c2e5836b0f662e645a9828f15ce332c7a5828f053611dc27c85ed19c22d3c65382eb14222a2c3498ddd0abe2e141948a2114be1e3c48988b508921a842a380ff0b46097404686f70622233c0268f4d11c21fac23b84f90bda08ac3b38ddd0abe2e141948a2114be1e3c35085470b46023437b8311119e01347968f2b07063a946db8e4b14261f6c6bc89411a8a29047568d4b1b4a36b46068c071736329c5ab897d02ee224c1858a17050a2a740fb88810006286c73c8f210c120902752c037099a3a942c28931056a323a752c03707d236b46068c071cf20f3418582cd1d4a00dc1f48e4f01a23a7a752c6c91d4a365449c885317ba1f6c3fd8cd319da3494282873113f53a966d68c07181a0fa473c81f7142e1d845b08b5f1d3e335c6d48a2b1b8620fc59e8ea49e5b377448988b508921a842a380ff17362e3c0348f2d15b6302c56d82671e622a62605c6c91c9e2a646058bfb15b636646a58e4b14261f6c72188831af235145dc8f2f197e1cec007830b08be13dc2938aa504b6237c43d8f32981700dc2668e1d181636cc2c28e4298173a7c6d8820f0e9a09543ed80a10a0a33b4696873110713d360aa8f4d051e2de4221829b08ee13e42f68ce1169e329c1758a1115161a4c6ee8913116a1124350854701fe302c6d88d131e760a3c67a8b3f09f217b41158f39006e0c1c56d8f2b1c96084c1c187db1b2a091c3bd8d7914821fec3648bff112e3bb427a8f369e7724c415a8c8e9a2701a47968d131e753d367a68cf5167e1f147248f2d1e0633d45bc844318163c7c57c8e01063e00dc2cb8d129c032de42218c0b1c013c7e59f8adb04253c0e3648ad3042636543bd8677083a00dc3ed87fb099a35e42128f1b1bf6335a724cb3f00d2392459f8ad3042636543bd8677083a)))) (q (q (q (ReplayFast.packedGroup 6 0x151c2d1825d011a1bdc5bf8c87102e14e46e3805f0bda052c27c8a3108ee37443d483111356233c07989731cc6384c5a88c25055616fc3b88b53184e06b47158df119f638a465a88ef01c239647018c711dea3bdc58f8def1bb23bbc59f8ad71d7a323c5a98c27035a2d4461282ab0b7e1dc47158cfb15ae2cfc75e8e03165e2a62647c6c9191e2cb454c4c8f99f62b5c59f8ebd164e2b8c32987fb1cae0ad454c8c8f1e7a378c7a34e13851e2f143298e13178a194c7068e21178a194c7a28bb716362c7415a8a99191e2f6c7208b31165a24c41c1883f0ff637d46b9889f0d9e320a7a2cf451a5e385a7a2c7fb1cae389a709c6c91bda2b443fd8d3f1d4a2a5c22f8aa51c262cd459e8383107e352c6b9826d1bf9384e75e8d0d1c3235d470982b51e8a2a62709c3831a96227c4b388de9cdb39845e58e6d051d398675d8ddd0d42151c2d1808d0dee2e14643881706520c444d588cf01e6384c7304ea59d4a1b22713ce270ff538363998009142e0a14480839f1c1937fe268839e998f23bc6ee86a10a8e168c04686f7194e37645c28b7f16ae2d4c5a88c87102e331c1558ebb14be1e3c12e8913116a029422485bf0ee208ec65480e1025626d472c80cd0bce325c53687971baa33146ff8bc5178e2f245e58329062226ac46780f312e60f9c7318e130a72371c02f84f9146211dc3d48dc9146221c45e38bc916a20aac48988b5014a16fc3b88ca9025623bc07089b5019a179c5368797020e32344b48cb3144a35fc5e28b53198a375464b8e591bb208ec6ee8449171a2f9c5f48beb17da32f412281631486172c2678a090e3a194c5768ebf146213e40a5805f1c0e2f143298e111c662f143298e111c2e2b6469787fb1cae389c79f8931056a323a703c6c91bda1fec7038b2f1531381e3648ad109f237b467d8bc50ca62fa45f3814b1d7a343470386b31aea38dc7138a9708be2a946f44ebf8eba3afc5db8e3919ca0ad454c8c8f17b62cc45958b2d126220fc1c187fb010231246b9864f19c61ccc41b85b499cb2f143298e39176e35fc5b28b61056a2a646478bdb05e224c453c870b03322a246ce89170706071c3fd8d731dd60e043998a970616285c22f80a70b6a2a9412c84c717ee15bc46f810d189236e417b89e29d7f2f1432988710ece1b2475f8b2f15313afe0ff8b6516c22a643858b0115aa22526e4c1ad185631c458f84b31c5238ac54e8653196a37c4185873b0b220e0470686c91bda1fec69f8ea49bff2d4466382ab193617f447788010ad211b40a2805b0c3e377435085470b46023437b8b4f194e0bac6708b8516fe2d4c64388170abe0a3c5718e65065228841888a5f009a26ac467878f04ba03cc4898973116a0f9c73180a50892284470985bf151614e46e387710d26017c2f6814b09f21ea465480e1025626d472c80cd0bce29b43cb8dd5020e32346ff8dc915ae2cfc67d8ebd16a20aac2df87711d7e32a46ec823b15ca2f345e78a2519ca3b2c5c68be717d232f41228a43099e2a6456b8b3f19f63af459687fb1c0a2cc441f8b2719e63cac72783831e7a2a5c22f8aa50ade168471f4ecb95ae2cfc67d8ebd164e2d4415585bf0ee2329c5ab8b53035a30ac6388ecb153a0c2c39d8f47056a323a672cb5319ca2f3c5c68cbd02c61b245978a9899cb06b46f886c9165e2a626e4c6531b8a12cc0d68b8d17262e5c6e44dff96a60a3c3b88ebf1952238414d87eb08ee28c443884f90bda08ac6ec823b1bba244c45a8449014a1a842a380ff15ce2b945338e2b1bfe299c5728ce517262e5c5cd8ccd197a289415581630b7e0f743b88ce699cb31f447e80eb057618145728ae319ca2e445e78053144a194c55a8a43035a172c16b871d141133965338ae715ca2b8c2758cbd02c61b8c2e58a0919ca28945e683fb0ca62ad438e82d7035937fe0d68b93172e1d7465e8a25048a332c52185cb099e282438e8dff1bba244c45a84490d42151c07f8b6316be39446d48e1d09ea01a47978a989c3b24c46478adb049620145098e1d006d39467288bed17d22f9c6888bb916c22d7c54c8e551532386c4ff8a989c37369c5dc8b6316c23cac72783831c360e0c6d38b6516c62d8400781cd08be268c55288511c76246c2d781f3107e00dc0348c490b42276c19c4e3b84f62b344ae8a7900d22cc4370883f0b4238ea70dccbf0dc2386a72ac23513de39546e18af91b3e020433f8ee9107e02841c18b31013e204257ccdc30ff62be4050881d059220fc01b8cdb1a32349469187db070608244418c829cab27bc5028bb91b1e39546c78e57112e26cc6f18cd89cab1fec72a8db11e6a1fec5968b3f1e9a3a3412389d3006e0c243ed4f4d93de363c7a680a706161cec72789b29e6b028479a8c95136600dc1cf82850bca0d3c6d9858502aa33d469b8f39154226bc0344e5593de28146c78e551b1e3cd44d9839f050a00242f28cd7006e32543fd889719b139560508e550ff62cb459f873b073e0c2c14280a70bca3d347468d95048e335c01b4e559c9e26ca688c931056a323a6ffc6c90ee232a41478ae516a638ac0d68b97144a299c5c98cbd048a290c2678ae70eba2fa45f38ebf09f208ac79583831bfe36a4133817f02162624034883f046a00dc5fe89db0b421f54374893708be2a942b78d191af235b43ed81c719da19dc1bf89fa9bff) (ReplayFast.packedGroup 6 0x37762a386a117332e642078ddc999f385c0ac4ca9875a3aee3268ebb02761bdc04685a30a8e1a846548b8d1732103c0e789b5019a179c5368797020e333a75dc13b0dee02342d185470d422e6420781cf136a03342f38a6d0f2e330c194813b0dee02342d185470d4200ec3b88ebb1cba0bbc0c781e913ce13941a54e5d947a3972654cca91732103c0e789b5019a179c5368797096633541228cb711de396c1ea840e995300ec3b88ca9025632bc0d64b9980761dc41ea8eba9a7f34fc3b885bf17322b1c1554d3f9a7e2e2c6384d3f9a7e2e5c0d64ebb9d7632ac5578a6718e13aee75d82aa996f33fc1558aaf14ce32dc65e4b95972a3b1c5c94b95972a32dc1554b9397262e246384b9397263a940d64caf995e25a41ee8e12995f32bc20d8abb1d4a13aa657ccaf155a31f2657cab5155a330263eccaf18f9384e55f8d3f14493a9655a8aad00a534fe55a8aad15760fea713ce290256113c1b582d7195538a67148ac7955e2adc55e83fa996f2abc55b805299733a8c65c85ca9d473a8c65b8ac71552332a751cab91c1a2892665ca6719792e6e6668b9b05553aee5cd8eba9c2f385c665837d018a08740bc8ea299c3338416f83c7194e2d3c1754e17984a2d441554e0d9c1a385c06b897b0721385e70b88e31162035a70bc001131a0e42706ce0d1c2e000431483909c2f238c1b080d69c1b035c0ba8390993f2cac6cc8b13132e347c2f44e29957a2b047148c9e99572af45608caa9bdb370414b4cb399fe09145cc8b950dc6290c4b48cb314493c166dc89e29943367c3274e8b901a26240144c25984a30746ec4ccb893e3a3c6438c98980f36646a58d8f180e23626ebc66f070d3d0667d8aab15522bcc12b82e10b2a102c7a08cea991b2aac55486f905c2095c5794dc59b861e2a658ccb1051d32766c9825a9d7b2d5467d8d0b1d7937be6978105165a088a5c7cb8f14ce2abc15585bf0ee2364c5c68aad035a37bc64e896707053316083836b089e04ac6628dc506d6113c0958c8d12d22e345c98b971bae2e4c5c68cbd048a2e5c5728a2514860dac665844f0b9e3a2a6ebccbd19662894147824514861acc7454dc5835a12cc2a78dc51412194c65a8ae30fb61acc1474cc3820e0dac227812b17aa330c5c68a67155a06b45ea8bd317a22f2c2598dd71b8a3282661ccc9198539660708e589cff39fc0e64f4795ea084a72bc78d1ab62792636ca430c093cae1868ba29d7b235468481c519d614ec1634dc793ee1dac5924e618bd613ca732c4f30bd62192714ce2912d1309e6138c1f1bb32d2c1e78dd903f1398e4308a5e9be31e3c4894e039626089a642cc8505d53a1e36183f50c2e12b438887ad18ca2ad455b8ac50556047c0d685fd18e21dc42df80a5116a244c3c78a5f14420ca46678e8711dd38ae25f8d090d353cb66cc8f2c99732b9c5768cb9020e1e5c53685e7019a26d407088ee9c530f745124b1f81d6125447e894b154e31f2656cb9b199a0aac08f87ad0e2212b430b83f50d8632b42af4eef8b7e08ea77aca6d0f2d3bde5aa8d9919f629bc0a389f7120a1cd46758d1511a93a1e40082d7198f15a4738ce710c3d2e8e6d28a571746175a65cc36b14121ecc38e8cb89cdb30146cf88d29d772e645ca8b8f18e206b45568ab515762afc63e894b09d6289447e880b083625a41ee8ca90255326e6028d9f025e26b2664cbd517a62f445e5836b191a332c4b4828f19661ecc6648a249cd703847354ddd9cb623ba6eccc87102e2d3c5a88b5316fe2e146708ca71bb2377417586a10a8e168c04686f711de326c75d85fd14be01343c7825d122622d405284491cda331c60e8c1f055606b42df8e871dee3bd47778def0ee204ac58f80e118e238a47158e03136a396465a8cfb1be203342f38a6d0f2e33142598e6316a6326c2fe8e6d198e307c0d68e87025623bc75d8a5f0f1e244c45a80a516a2307415585bf0ee203844da80cd0bce29b43cb8cc51c5637c467d8e031dea3bdc58f8def1bb23bbc400856908da051402d861f1bba112435085470b46023437b8b8516fe321c40b8b3f1cca2b5c1948e61062214e46e388cf00be17b427c87a91d7a2c9c7958b53183e06b45a88c1d055616fc3b88e2b19f62b5c59f8ebd1c062cbc54c4f2b8d923cac6368ae30ca6395c6cf8e29196a38ac63883831ae63bac0048285073e3d1c7824c6d98da1fea731c28f178a2f2c32983291cc20c4429c8dc71356233c02f8767029613e45188477071e1ea4079897307ce398c5088a8b0d2637b45e286531c1a385c6cf8bff1cae389a70bc7fb1a5e31b470b4ded8d922b446f687fb1a7e3a9454b845f0a4e2a947098ebd1a1e341470c8d931a861acc6ba8dd115ba01a40b0825b0d162eac36e8a3b10b21aec64e81c70a0a00dc05087b91216027c5384dd199f62b4427c8d3f1c263af4682814b1a9a20fc6e88d990bd2365c6f44dd19a9a37441c14e139a9a2cd459e8383107e35cc6e8c3631bf939b675d8a5f0f1e244c45a80a5193617f44778b5316a2309461382ab035a3a1c09585bf0ee203844da80cd0bce29b43cb8cc51cda2d4c61381ad11de2d4461282ab1d76297c3c78913116a02942df877101c226d406685e714da1e5c2598c9b0bfa3a1c0958cc51c5637c467d8e29196a39647018c711dea3bdc58f8def1bb23bbc6ee84490d42)) (q (ReplayFast.packedGroup 6 0xe0c7888dd49d2f2a647ab8e969deb2a647888ef4992f2a640668c969cef0e0c73b83ff0a5d405e1c18dd5019a179a750c1ad1d42194a786cf0d03593c6678c81aca02b06b416b836aa02706b4259854ea0230a3c3ed8635099d32d614787db0f6632d275dc28f0c6a04aa759c2eb088602843d48eb31d76043c2a94ebb90aa3aea772c2eb1dca20fa807c2eb107e3aec1b786b49dfb3bf4175500d85d60dbc1814ca9879e00dc40b88ce9d1f0f3c1948e8f1951396e1e780371d1e1cba733ce67079d39be73783ce99ab0ca42828cd514420132748c329006e3a442334ef18652127c6544e939d260ca2563cac706220ca272ece5d04ba05526eec2351de23772777c2ab0ff63bbc72d4e8985563a2408f500b8ca6041c38e5009805e194a7acc44301421ea47ac8302a00f110c050862510653ad675a84429d9b02843d48ecd10653c9679280a09d7301a475c8b98a00b25cc0fc4c87990e07e2801c037093e1cba800c0371206233a770c83f118202e270bce171dc133ae3be84a119d53ffe3be886a9a2f17ac1d38d169ffb17ac07a8cea9ff717ac1354ff98bd608ca615c1430af630aa5fbc14309722fda7fbc1430d6d3fd60a18aa29fe7050c5394ff182861b1a7f7c1430c5d3fb626881cb18553fae268811317ed2b1626889cf158934f626887cd1a793fa626886149fcf13443b14fe587160e746154fe3871602fc69e4fe187160d527efc38b04b13f761c587f69fb703241638cea9fb3032410f4df393d614046f94fd793d60ee27eac9eb04913f4e4f586ca9fa327ac18e4fcf8af220d45fb4bd78af215745eb4fcd8af210645624fcb8af2068c69e4fc98af209d27e3c579132131ae1d885f318d5302e1d8833b18153f161d8880915893f0e1d881da9f830ec406d4fbf87621c327dec3b109d13eee1d884469f730ec45354af38d32095c5794fb78d320db27dac6990d3d3ece34c87e69f631a642884faf8d3216627d6c6990d1d3d1e2fa89451e8d3eae2fa890519d53ea62fa87f09f4f1f6c13b82f89f4b1f6c22784ce9f471f6c5048cb498db289436483dd02c5391651286c918da39127d0c83712ae31aa7cfc837001a30aa6b4c837139235a27cec8370b6a2fda7cdc83705122f5a7ccc8370d7a34f27cbc83709013e563a28df2964b08c45924f9389f22c927c8c1391e8d3e3e26e8f469f1b216c7a34f8b8bda3d1a7c4c97915e53e1e0b98af29f0b20646754f838b2a33aa7c0c05f19d53dfe0a88c6a9efb0c946354f7b89fa31aa7bcc8f118553dde2098d689eeb24845fb4f73834e2f5a7b8c64b17ad3dbe4d48bd69edb0ae45624f6b8c8e34f27b4c8c114213d9e52587809ecb077c4d54f63916a02927b0c48b070d3d7e47a85689ebb041c1b54f5b889e04aa7acceb3021e067a7abc7e1063537565368dd498fb145463e4f5592d231f620d8c7c9def363c42e86c10616117c3eb800f0ace134c22b8bd69d7b3af477b4e8b9b6e3a2a784cda51e113bce6c98ef29d3334dc74c4f439b263d0a587cd8f161d3b4e6db8ed29dff364c77f4ef99b5a3be27a9cdad00093d466d887ca9b7b36f45244f4f9b7a0f92700cdb7069d369e6d384b49e3f369c4174f039b2627ea724cd8f0acd3cde6c789b29e77363c32c4d139b1e2362799cdb90d11390e6d8824e9b37366c0914c0b95ee2222669cd8f11292f766cd892e9d3f366c2e14f219b8214ca606cdad09fd3ab66bf81dc9c9737043f44cd79b5a21da79ccdad02a53a366d683269e9b36dc44c4f359b2610b266ccd9301153ba66db852c95f336dc5344daf9b5e0eca71dcda507d9386e6d28a569cab369410a4d119b4a0112797cd930d1538766d285d6958b2b142494bed97da02ea728cd9b02bd2d8e6dc88ae9c7f370432e4e4f9b82034a702cdb10c893b2e6db8a8099c7364c08c4ce59b260b9271ccdb703d938de6db85a69e7f36940434e339b4a10aa708cd1b117d381e6de80ee9d7f36f42c54be99b8624fa5f3cdb70e2937266c7825e9beb36f44084e4196aa23525edcd8f13013d166c785289c43363c30c4f3d9b1e05ea647cda70c7137a66a6806a9ba336943a84e199b7a0102687cd8f036131fe6978c7e9c272ecc6c6889a994330146504def9b3e37ba64dcbff19353d1e59f8f469c0736647014eed9aea3bb2775cd9f1dd5388e6cc8e229d8b36b47624cdb9b3e336a73ccdad1cf13d2e6e08f4a9a63364c72b4d49977a3522675ccfb19d537ce6988df29c57364c7154ea59b5a239c68a857495bb2cf456e4f2d97f63cb2706ce0d07f53b1e6028d7519412e4e6de8338998f05544bf8912990313443104e999b5a26bc2518aa098ff367c02a82630bc533266648c7f1d323204000818907213a663f68047072133266408cc90fda29641c84cc998fe00042a183909947366c4224cb798061b3c5dc8cbe9737366c2634e6b9cd61dc447781fd0b7e17f45cd8cb719462004122812b0ad23324657846d1d3206b2651c8ef19462004663882c99570e2c3d74c71922e2cb46374c998a0a244c3ab878e963f1cec54f83b1106e23942da8bf7176a2c542b94cc19b4e0422558cbb50ae5391633a82bb092a39145588aa9198139167228b1e9e331f8443483ff1e31396e72d88ee99530df42334e6b91de39ac6614ebb867a01f475d85931952108464c4ac78dee33560468e5d8b46) (ReplayFast.packedGroup 6 0x445e7079044a22b210c5ed5113a0123d6a882d1051c1543ee56d90faa223378c815510f9266408479b4c9199223ba2886cd4701ce387a885cefd084a148486e4d679ace3cba884ce9d1ca9441e6b98ca0a20b327c74a5103965e44060908cd29c5738ac6c88e9ea1ff02040b683411e4943f65968d25207143ee67a87c51f1543e626b8ee6a1c32f2c87050eb8ece08ac87550e195de438287bcced21b543d657090f39d623742878ccef21df2b6486350ed835238aa875ce21160a38aa874cbd121c33a4c76b8df10bfa3d8c0fe4ad394622ce456990e12071439e0f290d69f2b34247c04d679ace393a58ec53f076a242c83a4f458ea6381a710ce21163a3d1269cc45b1a723e52872cced15b63e2a871cb6d1f2943866848f8aa1bb43746e750df9d422b8c8504f259daa3c9486ecb751b99436e56d8a131f1543665968917206d435e6e68dcaa1ab2da43a98e5ea1a72b54587505398da2aac5598ab920a54346005908aa19f405476b8e70a19b321c73350cb965e04845ed4fcf9f9e2c5462185790cc62ac2864ccef218f15947c050c59c822a7c68950c39e063fec4325019989a019c80c50c1979e2f347cc50bf9af636aa85ecbc9178e34f282bcfa520ae32d285dc3c3206130be5c28b4b190e305c747505b97a231aa71acf5d1c6a2e446ed8fa52016274c82d4e359eba3d6c65790131e1a3e8c5e289d3196133fe6bc824317f60c7c5dc8c6918ce374c67f8c83197e227c5d38a9f001e3e7c7188e35185e2b8271acd8f182a303c6268bb9063e38d446c50b98486259c7d28e44a16f3ae46f886c31d260fd47358b439d063a027d9cad1152a2c3a721cee71ea6390c239833f1f662d0a721cee71ea611cc72150b5993a337482150b39d4232c2858c58512a60aa472a8e7910762f0a857d01317333c345e28cb099d333a45cc5061a02a4182856cd2320653ad675a900ca15737c46ee811b1d71371e5af8b651b8d42a66928ce2a14f348c81950a5833240ca851cbbb1c813d7e6ed8f5f1ce242845e290631d423d6c65750a1905a2a1c6258ebb195e405284fcb691f25426680a9098a13b35ec6fe509b9e1a404c5718cb0a13332d48488fa2a12f3d6c543900915c63aea84acaab1566424e533901ca1232b8c7504ac79cc62b1c6f88f631cd5423e4948cfc9be718fc6f9508d9a7633f2845cad919ee3e02844c03f1c79322e29c8c8aa10f321c80150639eba3da665d8e6897232e347518b9115562acc80e4c8999122e0c5c08b7b1ed239d462d8c611d6942165e2900896472d245a28b22a0c33e8c65a8bc51d412bc65a98af115de41848428ae9178a32c45e68b5315e2404c8309062a10b2e4478650839a863cba659ccb317223e7a840cefd20e741cc6e7507f95d232c48388b5315e22bbc8048c4b19662e447448ea10bfa39ca83ed07115de40245a98fa31f4a3a84659907b9ce241be744906ea0f32ef45df8c9ca0ef2e045bd90759e4a3b54839cc591b992e465cb9062a0bb41747504e459c8a2e4436486e302c52e465c58b91197941c66678b53105a3c647388cad20df17f476b506d9c7a30646268b1ea0d712c428590699a26419e66f8c9c9e93350c5fd8bbb1c463d243a190658c12390260ece3d177635fc5e48c19183a313458f8d13197e2e9c3048d3d2081418e6788dd2a0c3376c5778ae91eba416c805505f9ae6407a591c167164625c282ed01520b72f146254c8997022dec29c8c88a0b341645a98af115de2ba480a8ea1179e2f345e28ccb189633c282ccaf115d2376c658905797922f1c6788ccaa0ab2ee43818cbe9e2736944a08f129c3f2bd46bf8e1e98fb014c275894b144a1b2413b884d0e8e31f2648cd9f180a3242637c6071b1e2ce46378f151129320e5fd8d9919053b6e6008db71db53d5602984eb129628941ee8f54a0a7014c275894b0d9200f463e4f4997f635e47a450519a5e367c1e185e29da3144c6d28ed0a09f310c26887ef15613ab657a857905863ab274dcc43076223945584b87970e20dc25d8e9a9c23314441b871f1c212fb662b88370f862fb2826cc43106e03645584e4195ea20dc4808eac99fb33f40db8e40a0972e1c04d8e9aa0932e1c34a8e9aa08f310c23d8ab0a08b2bd440a8eaca0872bd40788eaca0832bd424e8eac9caf08246c987770a16395a5eccbfb1b3235ec5dc8d4b1b1e1b8427a891117b20a62791cd4b1b32144c7914f1b9b3e214c78d4c09977e36441764edf98a63b7a6dfcc531b7e06026d1cda318121e9281fcb131b32100281ecb131b321d9281dcb131b3229ba6dacdb5182202aa5a0cda3168207ea56fcd9115be23aa81ccd2f1b3e015281bcd2f1b3e0ff281acb131b3229ba819cb131b3217a2818cd2f1b3e088a817cd2f1b3e178a6ddcdbb187e0062588cb111b2e16b2816cd9f180a158a815cd9f180a26b2814cd9d07f1409e6ce875aa04b367c60281aaa04736ec61f837aa04336345d98984a03f352c6cc88de9bd736646f54dfd9b32352c6fe4ae19b32352c14c4dab9b32352c2b74ddf9806363c6ef4b43968636ac5708a2ea03b014c275894b0dc63d526a4ccf9106e1dbc6a4501b99f217ec6a44de996aa050c4af8de8a0332d5426885f91bd13d5e5aa838b047237a26eacb55106e1db46f44dd796aa055c6f44e5991de39640e34ccf91de333c6eb4f119532))) (q (q (ReplayFast.packedGroup 6 0x13d48d38c03178a12c46878c4b163e2cfc6a58f931656405a5cccad9165e2d7c5cc4f2b9f02345c54a8f0d1b922f1433b8c4aa263380c5c290851d2637c47b18b951a7e07f42fe8ed71ce2389c7648ce7195e32ec73490131bb645646658cb9189e360462e8b3122622cc45b48ad9173144c67228bb916d22e148428e931be23d8c5ca8d3f03fa17f476b8e711c4e3b246738caf197639a48098ddb22b2332c56c8cfb197a2d945bf8ecf1f2644c46978b3f1dde32c45ff8bc5016e3c34795916f1a96090c58f8faf219242da8d3cb951a7e404c6ed9159197a180c5dc8c4f1b0231747b88f0d196231c420b8eef17fe02dc7d78a9f163e358c7204f2b829608ac6778ad9170a4214749914321163e0481a8f43216e39746d08db91b6213d48bf8f2a973333ec8098b6516fe3b3c3b38f931a2e2cfc5cc4e0398b60f9c5a78e749a3f347c70151a58602082483f50e19afe350c5dd90e0a34742148b18e629c07265c70151a1848e0af4859506f999e20b478c8e71158641ba8a9cb2f1b5214c48a94eb598ce319462f8b4b16f22dfc75a8f64a10b319c6328c5f07ce2d3c73a8c0996f22dfc86b5059a0e22a1c82c507fa0fe41c484b8e289f773eec7808c08a2b7338c4e28f02a0a30f0c8ad90509cdf3d4c68d8d3b1cde313433580231bad33c672887491ccb2cac1e18c9f1cca40c2746cbc31d19444e5dd8807223f350c88f90429d77333c36183f51d0641647498bd117a62f5466591591d762b8c8cc85fd1d122b0c7148f19222546668cd8ed7195e39c47ad882d20113aee5e58ebb233238a474485fca2b3456455c8cf0a0b32ba4577907120b239c476b85fd1d1238a47ad90851d75466e6ed919b15d22b8c76b8e931ce22f44750519f99f60e147fe8b5f16ca2c928cecb2b206944fe595913ea33746647498aef1dae39c482e5199979639cc8504ea997922f1c8ac8cbc9ecb3d947b38ea9182e39ba8c2ccef0eb229840278fd11f563fec8c24f098a263c247688cb2a0bb41746ed4ed39776201c3df83d91c821d847695197a2aa3a4c7298cc29a2f2cbc56881210b12334a880cb2f15a24402894cbb909ea1b848948d0e9cbf238472f51919ae646428c3c12f230d379e5dc84f50c0620ec79b8de71ca92dce53e8dfd1c4a375a5b7cb6f16e6345a8cacb2b1a5242928c8d19120bd464e80f919185ee36aa891ccbf1906448c54f510d9b62206c8868e5ca31f13d46b986e1190530265cd8ca3014630228c6ce5d21630fa4858518b989e46266248be895bf338c78189c515bd461e6b98c06a30b34a481a890f1e85460e6d08e931b62460c6d88da1158e072407b88a319523354011883b1c75460e72e8f391cf235545e1892d1945460669085611e0531be090891718dd45fe5dd8d47139a3902861c8ff0ac23494861902ea2fb40d47818ce31b7223446d88d039a2220ec66a4b1984fe2c646894e519a462cac64f8e6520a13ea65dc831f0c7a32fa57fcbb904fe3ebc58ccdff1aea00247364faf89ea32fa7d8c94105522e8a6f4cc4d0cd637a284accf7197245d484a8f6922aa2cb41c28fb11ade39641e18997193e25440a38e611f5e2bcc7d588651632458457f8b6103c53ec66918d43210632746d88d910dba39641e18997193e25440a38fb11f5239446818ee6a2f73e9c7148ec920c73e9c65791731722418c7d25173a2e63e8a8bccb9f1e693dc657a8ae303fa17f47358d3f172a3b5c7b88e711fc6389c5338ec9155a45c2680cbbb082e313c870cbf720893c2e7858c9c999b07f42fe8f611eb63aec8318ec9199a2b0c7138f1921c12fb66808bec9eef314462b8f76a273312489c4db79776283c40389531b6d2d6681a8b5920093da67b48c4aa2ef394c62551759bb645ce7b490129c47259c71151719ca63c328b7ccbb202d45b61c28f80a2d7310c61e8f9ca2d3299c7aa51679a8a083c797516598920d445c95163969640128b0cd1d20a1457e0a58f81206a36846dc8e1aa00b40043059005182e32a27e2cb2b214e365c80282e71f8937165bc8b7f1b8e051c309913f206a11046e2515da0222e448304c4b99623d748098c4b172144b66bc912ca2b71d248185159a12a33c266fc2090eee395c66f8d12a1d32f1475d90e919ce39c47138ec8a2af34fc5ca8e29195e3b2465c8e4522ae376c5728cbb18da39a465e8b8d2025455e7148ec9197239145e28c4b1eba387c7344e45a12a39128aace5315e1387e5e28cbb1d7638a4764508b8016422a6dbcdb710b2350c70f51539dba45464218f3ca1c340248708e70a29f20f48a6cb6b19f9452e7f5904f962a413a8a4c88315c142365b5908ca28f39ec77f4e4d97fe3b1c1988e4ca28b1a7475e51439a522cdc22090349b6b34a48194ee99dd236d47005141966e027c81a513f9a561e9c81a513d99e615947c7cceb1f1d44ee6008d730b4244cc6505139829216845c951378a7e0fbc70351358a423e82874cae921d144ce7878b92a22f445c76351319a0e34147c9512f85fe2e4a896c883180d44ae6078c111c0139fe65b8e7f17253e367e98f8c9be718fc56d8d0b1a1237cc7c651299bca407a6dac4a51b69449e4418f48a0e73bf41ad859b20e544965998d2318fd448e6ad8e40a1bb3bf433f860d21b9448676e8eb8a23f3374841511d8ba6387288dcc471b062e1a88ccead0979) (ReplayFast.packedGroup 6 0x2abc5538d170b12048463786f90eb229840278fd9230a3bbc7da8fb71fa23f547eb8fab1ff6024485b90351b42204c54a82c10fa6002c1cd8f4322b63c0c7b28db91cba36c466a8b41161227346a38c8f1bba14c47698ba3200a0c34745807f1bee2d8c79c9137076a362c6c38f58a39f473c8d48e68a39f39ac7498cef155e3b2456c8aad1e1a312c8b78d170b1231bc6bf8bbb1a9629840278eef1f563fec5fc8d730aca002c8c090b71cba39642898d4703063cf482f51cd9c8e2b6467d8fb31b8e29828e5c56519d547265578ec91976325a7bfc7431c623b048b58f771efd3eb679c8c0d0c222f0a60ecb351a52391c6778ad90b1230742c48b351a5233bc55386f90eb2013c7d68fd11ff62c448194c1d99a644c45828ceb0c4e3c0a588d181162146ce5578ec9155a45d28d4caaf1d9232ea79ec7431c623b048b58f771f42313c7ce9047962a411a8e3d1c71c792d5e3b38adb1f16232c6e44e119f4230647084e0395aa099c58751c7970a42147498df11ec607f42fe8ed71ce2389c7648cbb192e471c7018b85210a3a4c6f88f6303fa17f45ab8ed71ce2389c7648ce7195e32ec73490131bb632e469f915921923cf47228209172a32f425887771772318463191a9238e2e148428e931be23d8c0fe85fd16ae3b5c7388e271d92339c6578cbb1cd2404c6ed8d3f22b243245ca8ccb178a312c59f8ad919f62cac79451a9a02e352c6bc8bfb225a41ac689889f1abe3d2639d906d1e393cf65c290851d2637c47b18ec919ce32bc7348bc518962e5465e850b1e7a325a8e3cb85210a3a4c6f88f63172a34fc0fe85fd16ae3b5c7388e271d92339c6578cbb1cd2404c6ed9159197a32e46308c631c063dc46588d7f1a862eec8e3916f1a9635e44b38f49170a42147498df11ec607f42fe8ed71ce2389c7648cbb192e2e148428e931be23d8c0fe85fd16ae3b5c7388e271d92339c6578cbb1cd246a48644f499c8a0c045fd8f492366227c60e803f1f9e3de2789c10b098a2f6a8e3cb85210a3a4c6f88f6303fa17f45ab8ed71ce2389c7648ce7195e32ec73490131ee232c47018b951a7e376c8ac8cbd1972471c65d90c91e26325a8e3ce450eee471464b8df11ec607f42fe8ed71ce2389c7648eef1be23d8c5ca8d3f19ce32bc65d8e692026376c8ac8ccb19f62b648648b2b1a5e3ca28e2c3011a862ffc8df91c0a387350c67b8e5d193e45fc72c8177235735bc8d551c19aea3baa8dfcbbb00121ccc6ff8e41237b182465f50c9a192316429c8b791b952d5e5c290851d2637c47b181fd0bfa3b5c7388e271d9232ec5ab8c96a213334c585902e96af2e148428e931be23d8c0fe85fd1dae39c47138ec919ce32bc65d913b1c062d5c1f34f3d970a42147498df11ec62e546658cf315b232f43b38b2f21163e048638ce91b42204c54a90b71f163cf40b08d95108634c46ee90ab112614c488451bb86021ddc6a190411c8237fc0bb8e4923732e9464e51b7939a447a8dacbbb1a8635fc68091b3007e3f3c7be914b1eed46ce6a190451c823abc8d8c177171e2eac64e50e19776350c304896d2082413c8704d01977635fc20b8d01209e4102789ccbb1cd2339c6578f0d0ece2e148428e931be23d8c5ca8d3f2026376c8ac8ccb165e3ecc56c8cbd0296364c8458f8122062c3c64f8e5d1a1236546d482671cb240d485b8d6f1b72058478951af939a04d488f51ad9aea1ddc57f8faf0e76003c7de8cdd205246ae36e8c9c9733125c8654b57972a34fc73490131bb645646658ad919f632f47648cb916be2d5c5b28b7f169e329c5cc8c091b9a36046278efd23562f146258b3f1f262c9c5978b3116563914753901717721ddc1048cb71a962c7a8d5cb6516be2e5469f90131bb645646658ad919f632f47648cb91ee232c46a18bbb082e46a472287770602390454f8177196e3a9c5988f931a5e3bbc6ba8bff193a2e9486251a9a0263c345b28b5f172a34fc6ed915919962b6467d8767165e3e4c7d98d0d1f0144ee1f38b7f1d9e2e62701ce03170a42147498df11ec607f42fe8ed71ce2389c7648cbb192d43966778ad90cee3e044098f8aa2632cd47d94e03970a42147498df11ec607f42fe8e031dae39c47138ec91976339c7348caf202644c47d14e039c0630245cc83e6a26343245c290851d2637c47b18b951a7e07f42fe8ed71ce2389c7648ce7195e32ec73490131bb645646658ad919f632f465c8c6118b20f9c5af8b6516f22d3c6e58dcf0a7243c479590b71c8a180c27a9131178a12c462590e5167e405c7c98b2d16623bbc753812f1892020489d50c997320f9a8d3cd731bf943960fe85fd1dae39c47138ec919ce32bc65d8e69178a312c5dc8cef15b2052c64f8f811cb2204c8728d9513a6392477781cd17fe35ac30d8e0f1cd944c66f88f63172a34fc8098ddb22b232f47648cb919963cac7228603177228c47b88f0d196231c47778bff016e3ebc54f917f21163972795ccef0ece2b545978f2a97332d3c6538e749c072e148428e931be23d8c0fe85fd1dae39c47138ec91976339c7348caf20263e8c5c290851d2637c47b181fd0bfa3b5c7388e271d92339c6578cbb1cd2404c6ed8cb9172a34fc8ac8ccb1c062e647228bb922622b6467d8cbd189e316c6c08c5d07ce2d7c5b28b7f169e3b3c6e68a3121e23bf485b8ea70c06)) (q (ReplayFast.packedGroup 6 0xb5473289cd23ba3972732cd231a860c045db91bb1c8235bc2a687611cb239946788dc31dd2458a832c3351ca943165b486231c0d3d965568aaf1d923da41808bb70eee39ac8aa8e931fe63bbc7b28d4306022edc3bb90c50602419471e8d5921c1431686286091c793d967728e3d212b2ab47b48d43153e39046d9800f19ba35fc4e6803f1cba42548b78d4b1ec93fce6a183010eee35d47f98d751a860c045db877720ca43143048e3c9fe73b9439d800f039a3ef466e8e0f235640a473650659a860c045db8777174a327471e906502ed3fc65d38ba9174a38f427a8d4306022edc6bf8777193a46ec449817706920cd44e684171d3a3fbc7f88ff31ba2395481384df14a236fc74f8bed1ad231447084dbf986636fa8fbcd4306021ddc6ba91f709ea38f28fbcee50e76003c0e68fbd19ba383c8d590291cd947d61808bb71afe1ddc6a58bfb1af238f487091bb1f5e00fc8f9cf65153d478e1808bb70eee2b1c5578ec91cd6478c6a18301176e2ffc8d68e3ca3c73bbc8228e3d09ea39245d48b771aba35bc88c8e5923c639725bbc4f5165636941808bb70eee46ec8ea8db3001633dc7ea50459a46350c39d8a9f001e390466e91ab1cb2327c678814723a6397407380731a02450c63551e19ae647827b2d16b163d3e2666a883b1da1450e6118cd09a0330846684ee1976e02dc8c74d21955a1b0c1fa8e83155e3a242fe8f611e322a1c8bd8d211cd63b245ca8d3f239e456465e91eb238e3b845568f69176e35fc6ca8bff1a022ffc5568f69176e33bc8aa8e93158e2b645558aa9165634a48d890b70aca45147d58ffd028e1e8c64f9143227e39646b58f891eca365429c80ed1e8640146d8881b208934068b782431ae634047624ee19dde23fc71a8cbb1cd13b9665f8bb91c79340e0c18d6d232534060c18ba71a02344a8d8caad23622cac5ff8d951c7a180c6948bb719de3a4c27a8faf153e003c8bf8eab1cba474c0a387a3206a3d0c6dc8db11146340a690ccef1cd62ab45578ec922aa3a4c5638b951a7e473c8ac8cbd15b247ac8e38f691afe2edc8f890b70aca3eac27687a323de3bbc5ff80b71a4233bc56c85651f561e8c0a38539165634a48a2913f193e450c6718e591eca36c44ec881b1ad641148024d21a2de090c71e8ec503062e9c72c8d131a422a7c671917f10363972762ce3d1ae6352c5ff905f190638c44b690471ee9411672e80e71a8e410c8228ec31c1e3b146508521149a1bac6458ee51dc22ddc80351f1955a2abc7648f691cd6455456c8cfb23e22edc05b918f22fa45ba8f8ceef1a5e2cb48f78dc709d947be6388e531e193dfe67d8dc709d945f65958aad236202dc5ff8603176e33bc7498d291c7a13d47d78a9f001e45fc7558e5d23a6051c3d1917ca3633c3465d8e68a31f2ffc3018d731c7a463c7d781831a031cec0e68fbd1c1e40a473651eba3d634045748f631be23a4c5638b4f1d6934067b891eaa28f451c25e519995ce2b8c6f886c307ea3a0c5578e890bfa46647228ed71ce22ab457a9099165e19dc7c78e3c9faf058442c8d309f1f33cc56d8f8f1b9229847d588131e8d46167d581469f1f33cc56d81d9152a3e3a8f5cb8523d63d8c6f88e631d262d3c75a506fa0de2a1a8dbc941236d46d66bc81611dfe05dc8bf8e3c95bf458456f51ed993e2b7a8e4c95310b2267457c4efb9ec6331c7418efb1d0147ae8f58b951a7e473c8ac8ccb23922aa47228e3d172a34fc8e7915919962ab45578ec91ed239ac8aa8e93197a47b48da8cbb1cd146d63598d751776350c6bf8e6b1d262e5469f915919962ab465e8f0d236a3f643598d7517762cbc56c91851c062c3c85b8da903b2042c0b090ab1faa33dc7eb51b5a2de352c4b38bf9236a34048b58f7f236147b67778f1522de44c48d451eba39e2e5469f915919962abc76491d69da3118c6888ed123d3008c7bc51e793122f6a8f2cec11e4637f40118feca3c7474c0a38c9ea3c339b48efc009152e3b047918dfd00463f928a2c56515b22dac8a251dd95b233dc8cf51db972a34fc8e7915919962abc76491d6a2332eec6a189cd22322b3a8eccb0b22e1475e65d8c96a3ab2eec7eb4fd39b4a1d645308fd323a639746748eff19b2365436e91611cb1474e56c800b19ee3eaa8a8cb2f0216454276cced91ca93d665078f58a3a33c8c66851a9955a45548d48ad90eb229847e98fab1a122d8c64651a9a26e3c3465d8e689eb321648895137892e44025b1cb2f122e3a2e24b902ea263259c6bc8bbb165e350c56c8da1152a15940058ce91cba273488f8d951b921d647e991611cb21b740c18cd902ee0d246fb8fef1fe23ce48138d5519453c565568f151e1a32ec7344f159a462cbc48b8497205e3c548804ed3955a3b4c6918b2f122e125c8988f15205d3b4e7868cbb1cd13f5e72e8ce9236d3f560b08bbb1a862b647c28ceb1fa2199464f8e590dba327444981771d3a45fc7208e5d066a39546e88db11b723b9c6859034a30b2cbc67d8a611f5634346e34fd98d6635d45dd8565001642dc72e8ce902c246da8e7d173158632bc7648ce6a2e707f42fe8f611e3245d45438ec9199a38a28e4d1c9155e3b248d991551c7a2ab45578ec922e62aa47228b951a7e456465e91cf155e3b247ec8cbb1cd13f6655691c71e1a312c6948e6b1d262b1c5978cef15b2) (ReplayFast.packedGroup 6 0x2ab436183f51d063a242fe919b15b233ec8e78e45165e46dc71e8aad0d860fd47418aaf1d1217f457f919b1552391470e91971d922f4c8e78161168e41fc7498c0f1826330c7348ed717063a546bc91471c3a2bfc36183f51d06473c5548aad155e3a242fe919b17a6391471e8b471dae39c43b38d952331451e8459146a36f3a042b28f811a1a3ca28daccb11ce63a828a3cda51ec6331c8a38efaa3332cbc55691011f1e42ca5c1c1611b4a3d8c0a58c9f2116382c6638efb1ade1b746a28941097a39ec66c4b4782c22abc8cb8ec91ec6398c36183f51d063a242fe829b179635fc6a18bbb1d262d1c5a28b7b17022e0c5788ed71b9a39a48cc91b51776052c64f908b1c16331c6b791b6a36b3a546a58d79236a331c0058cf7182a3d4c752889302ee39ec68d8d37223e3a747378d690c120cd420b8f6718ae2e8c8068911200d466636183f51d062abc74485fd17963a4c76b8af1165e465c7648f631cc62b6451887671b2a1acc5079199222a3c9c36e8edd023614c48568e9503063f32752cb45168e36c44a08ea5198d3f360b08ad90ece471c36183f52116334c6e48cc71b1a26244a08fcd1a02450c76850ad965e28c40a58767215a348c6698697205d30565e590831d2636c45a38b451d4946666ca91970bfa2f2c3598e931e4e2bc48b08e0b1cd1387657f8e1d239e2bfc8cc8aaf232e3b247b18aa9155a1b0c1fa8e831d1217f48cd8bd314622f2c6078c1518be330c76b8e71213243c47408e3d23d636547b084f51772180c6778ed71cd22b640a58bff231e3ebc74a8a9f001e07345958d29193e38bc7558e0f1fee422c7c08e0b22be331c6d08d6b07d2174c4279189194147ae36183f51d062abc57f91971d92473c8788e811c7a13d45548aad1d1217f48cd8bd30c063b5c6618c6918ce304c6078ad919f647ac74190f11d0233bc56c822b165634a48458ce31b6239f46fc915ea3d73a548688f271a5e2cb47944e1d970a3a4a868cd4b1c7a13d45dc8603180a2ffc8228d0f17522e9c82f838d1c4a38c423190471eea31343728f1d20fb06346e84f4596d22cc47a24f619e4e274c63890b2a3332abc8cb8ec91ec62ab436183f51d063a242fe919b15521d9c72291991ec22cbc55791971d923d8c5548aad0d860fd47418e890bfa466c5e98e6315b2052c3b391c717963a4c578907d1dae33bc87890d11d02331c8a88f811a8e3b746d0839b023638f45dd9153139a2a546e48d9512d6181c8bf90431e4e1d0c1868fdd1d86387474a85131ae642c48e84f6199623b5c73890991a2e3a8270ecd29206a40146dc83e91c392bfe6f88f63155e3b248eb8aff1be23d8c55686c307ea3a0c5578e890bfa3d8478c8a8723d645ec5ca8d3f1ee246cc8ac8cbd1d923da48aa91cf238e3fcc7778f65155a45c471e8b2d22aa3da41808777158e2b64518814b1a46470c86390b7205e40c46e187491b6e2b127b2d16f17f647d47b290b6958b2b647c0839b200945c648b91709fe72ffc7f94aff9be23d8c5578ec923ae37c47b18f7123662aa47228aad155e3b247b486c307ea3a0c74485fd1ec23c6454391eb22f645545638b951a7e456465e91cf0ece471c5978aff1dde2b143b38ad91b2a28c45978e6b22de38f489891d8958b2b1485b8e031e1a32ec7344ac59a862ab4518876702c238f45628ad90296470c7698f80958b45bc6bc8f59158a125c7868cbb1cd12b166bc81611b4a2cbc56c9161222a396485586dd2356060c4498ec1158a3c8c6c68bdb13123342770c2671b9147665568a310ece334c7c091d91a1240ba88acb2f02164452735caad1a46334c8ec902e95ff2cbc5568f6922aa1d9c71e8aff0d6635d46d281612116475257fd0b71c063c3465d8e68a3d737c47b18aaf1d92475c6f88f6323662ab45578ec9239e2aa48f58e4514622bfc7b88aad155e3b248aa91cf21e242dc5ca8d3f2366456465e8f691cd63b848b791b123e12bfe8f78eee9d6b2ab47b88aaf1d923da405b91ef1ddd47ae6f88f63155e3b248eb8df11ec62ab45578ec90ece345c7868cbb1cd1473e8e78b4f23d5473e36183f51d0641bc75d8df11ec63dc45ca8d3f239e2ba68ac8cca9d8b2ffc6028ec4a3db2b642b29184a3d747ac8f68ae91d263ad456351eda3d637c47b18f709bcb37946f54ff99cc23fec7fc8aa71a5247b26f1cde31cd92be63bb885915f217942778dff1cf639245d28fd69d8b38f45dc8ec4a35b38f45dc8bff1aea30146348c6718be1ddc8d68aff09ea3ebc7268d631aa61cec0e68e0920da2c7c7808fbd1fee3de4624902900ba2fa436e883117b946168c28c9ea3d747ac7b18df11cc62e147498b4f1d693b167629045174e344a5e9c6c307ea3a0c754907f1d262f4c5ea8e65a2b232f28f1cd0f23d3003c7048e311bd606348f451cb99de2b648e550459ae630146a5873b001e41b47188f1d113e407a690cdd11c0947ae55791eb1d92475a588cd25166640ca853cb331a5e371c4f981470f462c4485351eba3d62e5469f91cf22b232f469087771cd62ab45578ec922aa3a4c56391c71ed22edc18090451a422ab45578ec91ed247ac5ca8d3f239e456465e8e6b22aa3a4c8e391f523c645ba822d0b71eca2c9c5fd8bff1c7a45bc7778d2f208a39946918d4306022edc3bb831f0c1239040bb91ab1cb233c48b14e659c92))))) (q (q (q (ReplayFast.packedGroup 6 0x3f5c6918cf3167e2b1c56c8cfb1e0e316c5888c0322c6091c7c88f4716de13b48928cdb192a3b348074f079a462cfc5639163048e3e447a38f0716de13b477c9125192a329c75951678eee3ae48a291ed1cb235bc89e9005063e39240078cdd22ce467a7bbd0171a962fec1218f77179e2f348d99159197a090c5fd8e3d17722abc7648cbb1cd233cc2589155158e2b6457b84f51a1e1cec54f800f1f8237dc66e8e311d56340c72c90451dde34741e18be9216239743e28f8d1c6a142c6bc8ef29eef3ae48c38eef1eee134c689800f1c623f7c56f912d1af2337c8359149113e0c246af91f320da31527bbd155158e44f48b14c5598923c1256fcaa71f4638d46928adea30f090c5fd8d4b1c7a2ee42588bc5180a04bc6b991871c3a344c44f8c3d211231343728c49153e003c0e68dff1fca37dc66e8e311fbe383c62a8f771bfa328478286d31cae39e46a44f8d9f1a40ba5f4cbe91c6a091c6bc91d097d340bc2768f471426458a822c4b117f6090c71e8bb909ea343c0e68ff71c1e003c7558e3119ba2a7c6fb873b1f82352c7c28dff17b22f14602812f1ae6464470e916b19422eac624904517d23ddc7eb90b12035467e8cf8e5ca27b2b641238a1322792c463018e3d177213d425882091c922c947c2ce3d1b02313c8f94b25841235646b1906a9ff3348c6798b3f15b233ec4e98f7f1ff240bc7c889d510262c947c28a371fa22c42629c12f17fe2ee467984b122aa2b1c56c8565228a47b47fe8e590c3635ac73680091bfe344c79b8777063e3e8c7769004a317142c6ba8cdf1c9a3f5c83586bb1ac6462c70e4de3825e186c6f14adfa39617dc313831715bd3bb603b8a131f213fbe8cd8aaf1d922ab45e28c4b197639a270ece3d1772301409791f31a2546362b2800b231a42da89acaaf1d9244d48eb4f09912605dc74e8f08a2af33bc7c05135955e3b24556919b179a2f3c89a919b199e2ab478c8a8721d2455c70e8e3ca26b32f48ac8ddb1ca6404a680c77b22aa458c5634e1da3362abc7648e1d155a2f146258cbb1cd138768cd8e1d165e2abc76491971be22b6467d91c7167e3e3c57d8d01155e2cbc7c7841d1dde35d43bd8d951d9232ec2859155158e058489a8161155e2cbc7c7841d1dde35d43bd8d95167e142c7649155158e2b6467d8d99236e224c0bb83491d3a3fa47f78e0f1dda30046298e59193e371c0a34eed965e2abc7648ad919f63bb430d8e59193e371c0a35135a02e2fe489a8eed17ca458c4a988591fae224c73d8ec11d3a13bc8c891c9175e4192680ceb904ce159475b513582c2142c0048a971d82337477991d098a737dc7cb81611b4a35d42858ad917a2186c8128c53226a30646108d0112a6216485886eb1cba3ccc8e98d1114c245448555135a26a458a629cc5318ae366a8dbcef322c53876597919b155e3b246678aad1e322a1c5e29173198632ec7344cc3a026312c33b8fa2a2e72ab45e28f8f1896387c734519ba336333636183f51d0641bc75d8df11ec62e5469f8f71199a332c657917322b13b8656c8ee097a725b40b28f9ca2c32cb48b04aff97f247826f1cbff1ad6378c65f5119a2fe05dc0b091191aba3bfa8cdd19b15fe1b0c1fa8e83155e3a245e951e389ea478a5e9c5fd17a63a4c6618ed71de92f4e2fe8af11dae3bd28cdcaad0d860fd47418aaf1d1217f457f919b15522f4c5c591591c3a46dc73191a51c7a41fc6618e6918d2319c6098c0f0eee465c2fe91cf146233fc7628f27165a41446bc8bfb1a96060c7968743071a38947188ec11e023ef423187291126411a828ce0b1a3a41448d1507f9af22fec6a587770d860fd47418e9320fe35fc5db8d431c7a3cf48708bab20ce3b9279ece3d1a963cf471151a59c3a398c6bc91b717f6352c5548aff155a1b0c1fa8e83155e3a242fe919b17a6465c8e78a311b2a09fc31e91a51e4e3a4c5969161181e304c6338c69198639a470581831e5a1d0c1c68e251c623b047808fbd08c61ca444990471c79409e53e898f1f3d411e0078df70dba1ddc5dc9047204e328c74f8d551a9e354c7ce8cd912da31343728d0f1f3e30345d48c33106210e46904e639c3a2aa457f8aad0d860fd47418aaf1d1217f48cd8bd3236e1ddc8cb8ec91ec6398c56c91cf1462052c8e38b83168a471c8e786c307ea3a0c5578e8915fe38748db8b8315522ab42fe919b17a6465c56c8cfb029638f45dc84f518222aa455685fd23362f4c5e58e9315e23b5c7348e9515f22ffc8fb4af995f2350c5e58e3d09ea2ee43bb8b8b1ade46ac4498dff1dca39245f78ff095f3327c7054c11a0fe3a4c6078c1119862be476b91ad1d2a3c9c5958d2f1e512d167408b4520fe3a4c6618e691dae3a5459590c719f234246798cf7193e45148da8cc71c1646ac4498177069239ec6ff8df71c1e3fdc2778e3d1656317c6098c0f22561ddc65b8bff1d8e3b947d48be9083e04d473c512b9e4e2d1c48b82bd206240146e1831f22552d162b287771ec6398c2fe8ad908ee052c36183f517962edc6a18e93168a2d245788ed71cd23a5459590c71a1233dc64f8cc71c1646ac0bb917f1c822c8c3bf80e7086e2d625c1d1971cc617f45568a310d860fd47418d9504fe18f418091a51e4e3a4c6618ed71d2a2d1c8da8cf321b6458a5a3cb2b1a46245c81751b7955e2bfc8cb8ec91552) (q (ReplayFast.packedGroup 6 0x45cc8318b2f199e3c645438ad919f63eac6ba850b165e37c47b18aaf1d9245545638afb1f1e1dec8db83491c1e3c6c8b151b79aea46da57dcdf11ec62ab45e28c4b1c3e39a27d5ceb904ce15947d58b3f1f1e2bec75b4fab955a3eaa7c3ceef1f0e37c47b18aad1f55330e5568df11ec62abc6668b2f199e3c645438cc3199a44d45568df11ec62abc76491c722e6418c2e78b951a7e46cc8ac8cbd173a2e7c44b915502c23ae46ee8d7518160e0478d8b2f199e3c645438fab1a023e3a661ceef19863e1e20e8f8e998737c47b18aad178a312c70f8e68991b32ec80b4fab978a312c70f8e689bbb159456c8af7140a37748a88a611f5633cc6465063999e3c645439062a2e72cbc6f88f63199e2ab478c8a87178a364c8b98cc30cee387c7344ccd999a38f27a4c4f517f6352c8f18d0f113e3d22666cccd1be23d8c5578ec923ae333455691351be23d8c7b88aaf1d923da48d98aa91f0e39145db8b951a7e456465e86c307ea3a0c83791c723ea3ae48bd8df11ec62abc7648b951a7e46cc8ac8cbd155a3dc47b48c6118c6472c18b8eb522de159456c8cef23960c5c3138f83176e37c47b18aaf1d9245545638aab15522cac8a28d2915e631c47a18eef13b24014212831f221945be8b782431d8a47bc777517ba2f61ddc18091c51dde43845569171165a34bc18087770aca2b6467d8d231b8a3ffc8e18cea9b8b0c5c818902f0e923712870d16f1a962fec87090951dc947d689a8df11ec633348d98aa91f0e39145578ec922aa2b1c5ca8d3f22b232f45568f711ed22b6436183f51d0641bc8e38da50c0647d427a8b951a7e44d466691b322b232f43018aad1ee22abc7648f69176e35fc6308c6321a22e5469f9135199a46cc8ac8cbd155a3dc45578ec91ed2455456c8c65165632ec7348f0d23623bbc6978f7f18e143468b78d4b17f643447778ffb1b2a3ebc00791f320da42247f2889f22453fee6928ccd155a44d48b88b2d19de45545558aa918c2318c63291ef028221947fd8f891c4a340c57990c31cb13e262898ce322b636c47c451f5a2f6350c8fa8301238a45bc88c8eef165639748b88d23001633dc8e98e51230a051c2768e59206235bc36e91ab0e922ddc7ac897d17523f148004e519a462cac728902f1cb213b46b791d323a946c68d8917c9f0f38f46668df11ec62abc76491d71be23d8c36183f51d0644d48378f8722f633347da8eb90aca2e5469f91b322b232f45578ec91ee246a45568f691a862eec6bf86b318de2ab47b48b2f0aca476c6ba86b315b21d645308fd123a63eac64f8e5d238639648bf8ba1173e260c22587331d3e31cc81251db9c063c3465d8e6898df31bc8b751a9a3523bba637cd4b17f247040048733229642247204f87999a37c47da8eb90aca3d8c5578ec915b233bc8e58fab14c2475c6668f71155e3b248aa8aab1552345c7c34fb59c7a37c47b18ccd155e3b245568fb5226a37c47b18f710d860fd4741906f18de45ec8ed8b2f199a2ab45578ec91ed2350c5ca8d3f2366456465e816118c2318c8ef8df11ec63dc436183f51d0641bc637917b23b62cbc5ca8d3f199a46cc8ac8cbd02c236945568aaf1d923da48aa8ad91e2a3bbc3598fd91aea475467b91d314c2454458790ab1b5207647ea51dfa2de35e48ef8eef235244dc0058fd31cba224c0bb897d139a3b046fb8f23159e324c78e4fb59e1a32ec73451df9af2318463186b317f2477c8e04c6f9be23d8c6668aaf1d9231bc65d8e6898df33346778df11ec62e5469f91352366456465e8aad1ee22abc7648f6922aa2b647438c6118c631948e3860b1e1a162465d8c9718de345c77786f90eb229840278fb51fa2474c7d58ffb1cba1f4c8c08d47139a39644c18d6b23c22cbc2c48da518ca34a46da915b1e06338c6cb8cd5168236445848db1012a20ec6478e9f1bba3f1c42587891b5d47868b7851317f2060c8f091e520be1efc1388009054e2494712902d08c631cc8c18e2aa26b44d48cd8f631be23aec8388a86a337466c5618caf1d92339a8cdd19b179a2f3c89a8ccb22b2333c78c8a8721d238a47649174a26b466c89a8f631be22f445c28e929e133f5c4a988591e113b660b08ad90ece422c8a89153198e3b744a082a91dfe046c76c4de79b1237527dbc86d1725323e085884322a2323c7db86f8a26b2abc764913523ad3bb66798ad91dda01dc7fd8ffd19c6456c6d08db11bce335289ad19b155e3b2465d9135179e2f348d99159197a3fbc5968b2b1dde405c82291869fdf44d471e8bb9155a466c5578ec91fde32ec734901319e62f3c5e691b322b232f425891971be22bdc8e38f77226a38f45dc8aad23362abc7648fef197639a48098cf3167e2f3c5e691b322b232f425891971be245545638ad915ee471c8b391351c7a2ab48cd8aaf1d923fbc65d8e6920262f3c5e691b322b232f48aa91c718a642dc0978bff1c7a2ee45568cbb1cd2404c258919722aa180c27a8faf0e762a7c00781cd1f8233747558ff71bc639648c58df71c7a33cc5638ad9193e4614730918d1dda458a8c5d18b1f45459e7778ff91f4608248b382090a1638f45dc8cf309622b1c6d2860309ea39240078cdd1cae3f5c6d88ce900161f14783829b21f63b9c1238d3b20093c1e3e2800b0c0638f45dc84f509620824724800f19ba395c35d8db10a16) (ReplayFast.packedGroup 6 0x316e62c8c5b1d9e39d25bdcf7116f62e0486b506d988e05b46008b92980f1d0400483151aee3004650902d1c7e2f8441890289f5b24941538fac985f2d2c6174cf58f8a33d4773511d85524472617ce87182e30bc7334c918f7e2bd4648506b84121ddc8355191913e2fe48c84ab395662e346034c1f9a9a307c8364bef8eee2fbc5924e0d9c1a299c63e514f9a6a06bc8a751499af22fec8a451699c1a45a2827cbeb209d41365f58b1520993a6e5f58e9a97db2f045f64f0995663c2270ecbff1c393cae5568f2a9cff1b3c73f4ac99a9a2b22889ca0f222544a65fd91289e272b5478951bb976e46ea66fc4b119bd2c665ff8b189f5f2ee47d74e4d84fe3932875c58921d52aa65ff8aa8966f110459b4f87967a3e1a563c607158d454656a9150a22b2b5488a513997fa44e26f9cb6d1be52b4e20e8ad2a1772cb485d4df18d3a37c2883cbf9220d455e5689156a2371e1488d5057a022415a82fcbf920bd2e465c89097195e426a808d0111565424e7519092981330247494ea99d463aa2747c77b1f15437e84b8caf21be376a851cd43082e428a7cacef11f2a3a3a866ce87183230848664c1b985e3bc289dce870a7244ec6e5860b1cea306c733500987ea331a743cc251d0d37be69381871bdd38163558e051a6140467d28ae515d640445e290089d372c5474d515d948230ca842c17f1d7d44866248b9322ca05248904e7f9806312473f4cfd96d633f27b8d0851ee141c68428f70a12f41c484b4ab995724572617d085185d3a468428b851d213a3e8428e8e9d4f3a9c80e4c89991240727d3cab91f4d31f655c8c7c97af42145eb4f6fa10a3dba804d0712011333e6678e769ef742147bd4f7da10a3df2635d08518d53e868428fa09ee742147b94f9ba10a3e6a778d0851de1404655c90109d2f333c74b4e759cea407277bd0851ded4376842852aa18f2b6486350ffa03a39d487f8ea721ba32128a0cd2b2281423654d908c958f2ce4568876722ae2a546e451558cd6375280ccc9320312dce6bd8d8516e53e1e56883531b913ede6248fb69db735d476d4cfd9a6a0ba41cd8cfc9a3f2cac68f4df195b2431c68a8df09eab414c6654ac999262b227afccef1f012aa60ce8ca0997334ec5b388d7199b047467e4c339af22b8287cccf7001643e25ced0f11d0143e669b890721f132963708ae0a10b42146524f379e6e2e7465f4ded9bda30cc7274b37966e40d26f8c1af2299423e5b38d35211d3d1648d8f4499cf35dc3758ca09c8b3a8c7224f699bb6385c73490129ee330bc7784c23a006308c6434cc9a0e2425c6648f711c523b247b44e2783fa2e5469f8cc90bfa32f471391591d9245d280ec3e719492ae68388a8695672acc5558a6715724072664ccc915863b246738cae9c4f389c76b8e709d272d3c6538ca51cea0f9a652cb4b184a329474350c9972a34fc574519185ce144c8c8818d21e541ee6738caf22e93fae6a68c4d1fd52af655d8abd15ce2bb483d905c9c2f385c65d8ed71e4e39c47138e889c7738ec4ad8d10a277432489d51099cb6400c7cacc17190d2b266a28d68a0172b6c67990c6993b357c64e4d3996da34e2893c301224d439e5db8d7f1f5e2a7c720803f1f392f7e27a8bb91f5e2f7c6874c7f967631fc873903897232e446ed8ac9201542ee68e90baa017402c5718c4a96e329147ce4e4396e2390a743cc271d0d319659c8ad919e610746324dfb9bf638028e6ca310ece2ce46978ad9239a3e5459c8497221131965ab8f80a26b2ee427a8e489e932fec71e8f491f5e2e9c8f44e879d0e44d46328b851d253a1e89a8e871be23d8c0fe8b951a7e17f46668af7197237c47b18aaf1d922aa48eb4cb99996456465c8ec91c4e3b5c7384cb994ce32e47af8ae519ce3d52554cdf11ec62e5469f91352366456465e8ccd15523e1c72284b1155e3b248aa8ac71556471c78c850b04121ddc7298df11ec62e5469f91b322b232f43bb84b117fe225c58c8bf517e63872729ceef165a301c6468e5319e63ae46798d23165a1ddc104850b09622b1c56c8da51c7a2ee427a8e49001e337472b8fd71b6233a400587c523a63ff47ed81471f22018c81a82471dce2d6c8024eb99d7244f48f691451cb238f45318bb9200a133418f8c0b0e76392278ccdf11ec62e5469f91352366456465e8ccd15523e1c72284b1155e3b248aa8aad15562bdc5e28c6118c6418c6778f191dde2cb465d8e692026312c56f90b71ff232348f18e3c9ca72ab45e28e531895301e3bb8209096231846318d4b17f635e471e8bb9180e344c835889f153e357c8368cb2a3c72fec3018bb909ea478c7a48d0f113e358454f81cd1966008c6f44ff9965a3fe471e4f199be23d8c8d98aa91f0e39145ca8d3f22b232f45578ec9155a33348e38f19197639a48099187226a37c46668f6323662aa47c38e451e3204bc44b8b951a7e456465e8aaf1d92318463191c70c162bfc6468e3d1a52180c0978bff180a33bc2589155158e2b646328bb909ea3bb47d78de30e762a7c00781cd1cb23f046fb8eab1c1e4614775839b231a35648368ca8a30f3ae48c38b2b18a638f278ccf63199e2ab478c8a87178a312c70f8e68a30f461c6464f879c7a2ab46f88f63155e33345978ccf1e322a1c7c38cc3199a37c47b18b951a7e44d48d99159197a2ab45578ec9238e))) (q (q (ReplayFast.packedGroup 6 0x316a57dc22b18b52efe3b38c5a977b2ef45df8cd897c3441c5f0902c9f57309c8098fdb1d9e376c79b8e4497af2e2c5c48ee31aea3b1c8a285cf17ad45ce6bb860d19413f6e6138fda9c3f309c7418e271ec63a046638c270552387a830cc2718b61d9c556910122ae4182661cd2d00fe03b46724e1fa17a27346a38fac9a632ea472a518199de03b48c04bb3984e162433b90ae9a3b2ce468e516d99ee2b448b64cb7860232da869d0d31c892f0661390131bb62f047438d75176634c42858b909ffb35d47fe5085967a2da48424bb38d66420a6e9ca0f1776410a732cc271cc934ce6138d27167234cc8188dd29a7b34f45de8f2e9a7b309c6ff8d3d17632ec45d98d12a38f24e48e34c539c16385c20e916099533a242fe91049b9731746318dcd1b953e465af8e5e9bf7316c5188efd190a37bc6e64c619d1217f26e7cfa31bb63aa48dd86cf1c79316662c8c611b9d435662d88e121a92d3e62486cf172532de65b8e3ca1af34bc59d8f289d27435c7494b7b96f63a4a87fcb4f21fd31fe63f8e92a0e72d3c8394f259e4a3a4a58ecb1d1d25442e5a7910a9b9f2d3c6e74ed59daa3a4a6e5cdcb1d253bf65a78efca0eb41d47494c85969e321287bc07721ed34ce6938b392071438e31f90e29bcb1b842d08de517bd438e69990e2a05740ac26688531bf530be5dd8f9ca227083c88950779d2641dc6178c871de12e3662d876714ce2ab45c690131e1a376c7c88fa2a31b352c5fc8f74a30b180c5ff8faea0133a4472190089bc713d46414eed98b62b647af908b0736331c7ca83f49847308c8438c211f41429e5638c5a99172b64645908b1ebe331c1cd8f9507e92a9e6778cfb154e31c447f8ad9214d2bfe6f09106997f32fc18f8e3ca3cf2b548f3518795aa26246e450a5965e4292659c9cd208139965ca8d3f236639928f1ca951c792bf657e8b0519a53fe64c48e20a16f38942318e1a95bf019c6ea51458d6632828f6cb351c8940c68189038960335f409a8e4ea0632c048184cd798da32f2746cdf71f2e3a345e1850319ad44f68168be1194140165338dfd192e2fec7c8cd171c89394e05b8e52a1a72cd44c490d29fb7404c6ed8bc19d522f027fec27f1ca5474e27a8e4c99d32b541338f30998b2b5440691e69bbf38f46a58bff180a417c64187431c6225b48268f74a3731ddc6a18bb717fe32840048a971bfe33748dc8e7696532ca46248f9316763a9a8f9cd7f177231248f98dde98e3316c5188c70a20b39a462d814b1dae4412819cc5b02962cac6959032a1af02040b690d69ae335c40868e3e976b2ed45d88f9c9edf2e245c58f6e9923201c5dd8c90991332247ca914f185e321c74990771de13d565338bcf179a3d52767d01315763b3a745c62b0e1e376268fced718b6052c7348e951a3e382a8b0cc5b1462458268ecd1d03e23a2a88bcbc5198a445a75cc0b717212fce7558d109baf019c6eb504982ca2e4a836cd8b188e0524339906d1c5a41227abcf57126d38de600915d1c4a0bfc89c8e3c96072ffc3018d47176e02dc7208a9f1f5e38f25f3cbe7160638da729cbff19413c6655d8bb7197d471e31e8a0f212d39de1808d129d1b3e5c6fb8e8c970f0d8c5fe8b929b1335cc5fe8c4706c636246fe8743170e375419a8e3c984b2ee471e4e9999ee3a62743cd930b9e3312611cc231d0d47a661291e8957b309455e4cc9984a3322713cc251c4d44268848e869e9330947a44f69984a3da270bcc251c2d409e6129026a36730948d951e5984a479282ccc2520b1430661290c0a17b309485e4e5b9cb63a1a7f1cc251fc5400e8018e869d1330947444f79984a3de278ecc251e393e7e6128f9e9fdb30947f64c2b984a30aa7b5cc251ed5399e7338e869a7b309469e4f99984a3e62764cc251d913bbe6128eeea03b32ec73490ae9c9736c453b8e4b05b6326284dc4d902c235f4889501186c63a9a6f3cc4f0cd6379a5b6c7e309a63b9263ec50b1fad2f065ba8b90a2ab31346c291549ad32ef45e08d689baf31346498dd69f9730947e54dd3883a41725c0cb2d170242925cbc5c122d144465e7905319793f2e5e48bc71f953cee6128bcf179a3f2a76dc5851db52f968f98f36a1d730947b18a67155e43ac644915707363e52875c3f51d063a242fe8ed7183a3a748788e8121d6144c78850eb8b12299c723876722ae368454a90eb1c4236c42628edd023614c472a509199e6091c86d4f95970a3e52840cb4f16fe2de48404c89991241c2574ce47202642bc6ed8fa321ca3912815c853112e40aa55bc63d10b20cc40688bff1c9a3b1c55b8bb10e662a5c7cd8cdd177e34c282bd0151f4a3e8c82b8ae921212f8e65a8fa51d513d365728aeb20b92ade5ff8ab71e9a2f8c5f291111e752ade2f287611bfe2fc2706cc251c2d2fc661290c10c0612c47248bf11dc92aee26984571721421e8438e86956b2ad455d8abf1c1932b66128e45195a3a2455e8aaf156e2b0470650979c8a437c84b8b8d172e414c6e94c29979a2f1c739ce7321bd397e5b08e5f18b5322e6458e92a0bb41747548cb11d422dd65e78bcd1cc92df65be8b7518ba30a46e750b394ce41745748ea921652c965fe8f10a2f330946a190bd22f2420a5c0c14b18b53b3e6ed8e449ceb3e94722513b910639fa62dcb4f16962de45bf8c5b22752ba65e78bcd15d1) (ReplayFast.packedGroup 6 0x43f25f5cbeb162a310c0a1829f15613cc65df8f30993f3e3c64f4fe3984e3f8a7c0cf8118b5422e8458c5a9f173e2c62d4cc7998e3d8a786cc271e193dee6538f7a9efb329c7be4c6b994e31aa7d0cca71f413de66538c271ef13c766138ca71e393e7e6538c271f3d3fb66538c271fd930ae6538c2718553dae6138f6a9dbb3b747b14e819d023b0a7cccc271f313a866138ea0a027309c8095015984e4052850cc2721413bf66538efca1532bec8544f4395f63d0a642cca71909458e5df8f30961f2efc5874ef99d6e3be2781cafb1e0540f67c7903ca0773e3c81d50399e3640e281bcf1b206d334e5df8cd2a0df3e3c81a4f21a0de3c82817cf1b205d3b9e75b8ee69d9737747654ce395f6338a672cafb19c938e66ee8e389e7f458c79f4e33a2c638ca703cd011c0d3afe6808ebe9b932efc6e44df59a0237d28dbd1b714f12f6e5df8bda9c432efc7104add977e2b7262ccb4b1f29420665390811d4d37ee6538c5b1b8237ec62c801f21c52ae662d8af7178a299c55681611f0233bc6798ab89a37309c6538c3d188a3e7a5b8ce3d209a2dc25a1cc5b1d863a448848bc307ea453c5a14c47994e30f4623905a9e13329c7848e3c9ccb3adc6858d091dcd43263879154a2eb3c9c6464e2798ca316a764cc27194e18ac3878c2a998b2efc6624f639ec63b0e6138ec31d92389c5569175219239147328d1b1dde33243598af29993309c7618d1b1dde3b247138aad22ea43247228e651992173c5794d1b984e389c7618ec9155a45d48648e451a3646cc78d8c27172a34fc7618ec91c4e2ab48ba9159197a39946ca8dad22c239648648e45165e346c80e902f1a4632340c18af31a962c940bf91f517fa30bc3a18b8ea367312c65d8e68a193309c7618e652192389c5568ec31d9246ca864ceef016e04bc6644ec3955e3b0c86451b3984e316c6978dad165a45d48648cfb15b23ca2732cc5b1b5a389c5578cfb15b239947778d2f165a3ca2839cca720e620847534e65984e389c73291b31f06391483187771c7a2ee45ff8d7517de33246a191c521692fbe6138ca717fe1ddc71e8bb909622fbc58c8d131c3a225c39d8f85187a416a831cc271c4e46cc7c18e45155e3b245569063163645dc5f28c2718b6389c5568aaf1d92418c58d917715b233ec6d68b2d1e512f967778c0517fe2f9258dcc271c4e2abc7648aad1b5a2f1458d8c271c4e46cc7c18e451afe2c845ff8be496373bbc6388f0d197639a26efcca7184e2ffc71e8bb91a96090c6b98ddf113e2e9c689873b153e307c8b58f1c97cb329c62d8c271c7a389c8d98f831c8a2ee45578ec915b2399467d8dad21023ca45988b2b1d4e323462486cf1a962f92590cc2718b62bec8db8af51c4e33bc8d98f831c8a2abc7648ad9155a36b471e8b2116362c5c6978d0519763bbc73490af1ebe478c1cd8f431b622d846489109013a3c0c5838b050e1532465ff831f1922293477d4b25977e309c5e28dad1c4e2abc7648ad9155a2e647868cbb1cd13e0e7138f83178a36b45978aaf1d922d946138aad1f263c3465d8e6896cf30046248b9317ae0bfa7c9cbbf18b62b6467d8e3d1f662c3c7c0858d1a1a3e4a68dcc6518b53bee6808dc31c0e47d2579cc2718b636b47138aaf1d922ab471e90631e5632ec7344f8398b6389c56c8dad165e33ec5568aaf1d9245dc7944cbf994e309c3bb831f1a962fec6bc8cbf19061cec54f889f1f3a313478e4dad9c4e2abc76491d69677308c54f509f98b634bc59d909e993b355c64e4b198eee2c6280ecc27122e407283dcf1b205e349c5e14e27984e299c7134ec3984e07f42fe8ed71ce23b0c5618ec920f53b0e613901522ea3d6c7148ec897872de45bf907496f731746318b7a9d1f316c5688a1319e63a3a8d5cc271a96452a814cf5d1eb632bc7ed86b31aea350c7238bbb178a1ddc8e28bff216b46fc7368fbd1dca39dc5d2c609174a42d27dec73b001e3ef466e91ab2051362e6c58b791da93f766138ca718b6391c3598cb3217a299c55690131bb62eec6a389cd20863f746ba917f02ee45e40b88bc3026a2abc76187331b5a3e0c5788c1a9f070fd47418e890bfa3b5c7c18c8515e6303477d8d1b1b1637c45b38f251d4e2c948e04af3984e391c3598cb3217a299c5578ec923ad3e0e6138c5b1c8e2eec6a389cd0d66410c7ee8d75196645fc0bb917902e22f0c85e8a67155e3b0c6d6914f1df63b248eb4ccb9f2a309c72386b3196642f45338aaf07ea3a0c74485fd1dae3bd2606cc271bba2efc7b18ea91aea391c4e68d4717761acc8218ec31fba32cc8bf817722f205c45e18c0d083e46ec7228067041e36c43998bc9178e45646658aad1b5a2bd48578b4b1f2a396c1fa8c99101a26242478efb1d96380c6e18b27228945be5df8b3d02fe2c3a875cc5b14ce002c6d090f11ec63a0c6638e811b0e2c0a659cbbb1a8e32ca581cc2718b6299c55690131bb6391c8578c4b1a8e27345818fad21d639125cecb9d18b530be6bf8e3d209a31246174eb5a016316a6f4cd850e1e37a28e5cc591b9945ee62d8cfb167e2b5c79451f5994e42047535177967e45da739cc271ce533366138bc9178e3e625cdc83117352d9e62d8b670e6e3332837c38f18b534064708c5a9bbb26f462d4eb78536316a8b1c0d518b53c6e5188c5aa36f21c462d4f8f8296)) (q (ReplayFast.packedGroup 6 0x18ac84d908721a6203480b8e17167241cc8818cc497ef2fdc5e14ead9c063a028bacb39166a45d25fbcf5d1eb632bc6038fdb14ce404c6ed8e4515a233ec5fb8d2f1e51440e5859036a107420c7ae8f5b195e404c6ed8f111c8a3f6c5338ad11e1a365488150839eba3d6c6578fdb172230740b090830d762f0a5fbcf2720de32326a6cd4d189a2fda788cf11183a2e447ae8f5b195e3f6c7568d591afa3ebc60e8ead1eba3d6c6578fdb1722356465b909f21013ebe7408faf207e0fd27d7c3011c7a32dc3bb8bb71f5e38f427a8cb706021ddc5db8d43209a39048738499066a2c9c8fa90d51dba046c16a8e490e76003c70a8fc31d56369c78f8dd1186231dc6dd4faf953e3ebc7248b271dba47d486ac91b21aa3d141af8bc29c931c0c16a8e48a13f2d947ae8f5b195e3f6c533909f1a12431a65bc777196d3ab67888c1d17223ab471e8c1d17220c047ae8f5b195e3f6c3bb8d4323762e4460e8bb71eba3d6c6578fdb0eee0c0471e91af207e0fd46638f5d1eb632bc7ed8a6719ee431a8ddce8109ea1aec8dd8f2f066a34c2756cead1d023be464483f49df3364c7ae8f5b195e3f6c53390131df23a646e74ef99c7a3d747ad8caf1fb6299c74c8ef923760c7c38191f51dba3d1408e8b1d22113be671e8d931eba3d6c6578fdb14ce404c74c91bb1b9e36a438191f51df23b7265bccb7180630bc54f4ef99662435274cce3d1b6627346638e9917853ab671e83011eba3d6c6578fdb1a86299c27a9119237636cc20b83351d5a36c481f83f5198e33dc0058ef91dce34dc76a4bcf92364352756c4f50eee3cbc698c8931bfe3a7469891349e233d747ad8caf1fb638a474485fd1dae299c67d8ad923ae3c447938d2f16663ca284fcf5d1eb632bc7ed8a6715b233ec84f8b3722eb385c80b4c1d9eba3d6c6578f0d202638a474485fd1dae3e8c60e90171c2e31c47884c1d97223d747ad8e291d1230745db8d8f195e3f6c53390131f4633bc7868d291e8636c45538f2723ae2cac8ba86031c7a13d456c8eed22be3d7c15489cd1a8e118c74e839b1d5a3eb47678d87221201fc6c551759eba3d6c6578fdb14ce43c47404c1d9eba3d6c65790131f463c346ed8fdb14ce39145c68c1d239a45d257dcf5d1eb632bc8098ddb1c8a3f6c5338fa3171a2ecc58a8e47152a38827e4cd292339301e6958d2722e9446e6b98c011c7a312488d8e3d189235cc6a58c01180a0bfc2e68c071c4a3b8c7e48fcf15f62b848838bb9104e350288dd11b1e9e1d0c61c8daa980f24dc7168c071e2e360c7a585b11ef545966c28c451a9a300460291649a0334045e78bcd19ad340684b8bc9178e335a57dd027234d46f65dc91bc95bb3f6c5338add1d6a42ba811ccef1a5a108c7a14faba026376c7228bb91f553be667b8ef898eb17f476b8e709703348c5c04ef988b63be26eace3d20263cac7d1511b888a31245c98f4f0c12287488d8fa0980f35dc22289371c5a3c5c60385b11c7d45968b28b711ba945966bb8c011c7a3124399858f0b9a15b481691651e9e38fc63a9022a2c72b444b58dc898d73bac8b98c6aa29b0e6c8a64d8998020d8c62291a70e863b04712909300120bfc8168f4f18f236247d0509382da02047d04aff901a432a830cbf914ce2ab480a896715562b647c08d1519de33cc8a690b920c236e46ca8aff234d45de6978f2722ed437e7388ef521be425c8498ad502fe458a566c26d1b5540fe5a58f94973b2e747614f8f9f1e2b3481f4cc395f6330a8c0cafb2301347678d8d1ca2db45b462d50d3977e434a842cd01210934ce78d8d329bbb37745f350099ec63adc8044eed9dda3d8a74cceb71d31435e86b8c5aa0633c6c81850a59f1e42925cccbbf17313b3e6138ecea3cf2efc8f34ce9977e33a281acf8f206940165df900496532ca462d50f7a1ee316a8cecf8f23393fe65df8ff8a30f2efc8c351f3984e47ca55bcc27156d42ee78d90baa1bf309c86f4c29984e30a2574cc5b184e2ba25f8cc2717e1392e7258f62993332647b14f3b984e3cea67aceb719e945e661391789f97309c7e54f4d984e3d3282ecc2720b942be61390aea167309c8594def9e3637ba848d09118b5415e61390569a7334e462d4f5f9ebe316a87cceb721f137c66f88c5aa29b453462d4cfd99fa316a846d08d18b5453e8a78c5aa11f423c62d50c59a02431265cccb918b545067c79140a017402c62d4ca7994e309c8f450ff994e43fa867cc27219d3d266138ca71e912cde7c78b3698cb319462d4f87977e3e1a563cac718b547368e68c5a9f0b309c7c25027994e309c8134f459a023d128d0cc2723413ca67948c5a96af2d5c62d513f9f1e44fa8a5cc272295431e8638c5a9c3b309c70e51e5994e309c8f25059984e41625b1cf1b16c53c4e5df8f129a2f2efc68b4e03977e380a8a8cbbf22a1454e7b18bbf22a546666138bbf2331426661390989e57309c7958c5a962b455c62d50e5a1ca316a76ccf631db2316a8adcafb22b544065df9100a22b2efc88a4b479e362d1a770cbbf1dc146567c79194a2bf457c62d50efa1de316a878d0f118b53ece5df8fb2a217329c88550c1984e4302721ceb71c85440e5df9102a1b33c6c86c50cb977e432a7e7cc271f9d436e86d8c5a95a72b4c62d50fba1f6316a82dcca720b542f661390bca1db2bec87650fd9e36) (ReplayFast.packedGroup 6 0x3ad456e90ef189647d467c8d7f1776283c4038bfd189246ac8204fa99eba3d6c6578fdb12ce35e46a58abb063e2fec5dc8fa919061cec54f800f17563a6c66e8c9d22d632fa7a4cbfb0a26352c8b58f48a14f429c71e50cb9eba3d6c6578fdb14ce2b64747898915fe42ba853d0a71e222acc7ae8f5b195e3c347ed8a6715b2404c6ed8cfb21963c445598b91177635fc7ae8f5b195e3c347148e890bfa404c7ed8a67224e3e8c67790f11d0244a46b68d7b1786330c2b08e0b1cb2325c60e8f26a197391440689892196325c70b8d2f16723ca2894c4f517f6090c6a5912917522e9c80f8743071a3894826916b08c63e7462686e520fa3c72894c4f517f6090c6a58d0f22522a7c0e68c1f113e45ac615512797f6090c5dd8d791a86449c1808bab174e41a2559cd4b1eba3d6c6578fdb14ce2aac8098ddb178a312c6798e8f21ee436c7228fa3217236545fd84b117722acc6bc8d1320d61cec54f8f851abe45ac82d50a79e22429c70b8f43215247cc7408e3d192e2e445dd8f5d1eb632bc7ed8a672026376c7228ad11e1a2e346f58bfd22de47d26f5cd431af2299c5688d4b1bd635fc617904d23ea3e740bf9089219636547204deb8e863c8c84351f3a1523d747ad8caf2026376c7228f0d1c062cbc64b50a997223d747ad8caf1e1a3f6c80990a91f462edc5fd8f5d1eb632bc7ed82431d220fd45338e3d21e23a0427a91f317522e9c16a8edd1bd6325c71e8d7f1a963d747ad8caf2026376c7ed8c2f209a47d47ce8b31179e1b9486a8db91af643cc8024deb8e8637ac0c69086a3e738f427a8bb717f635fc6a591f317b2343c8fa8bc3183e435c72d4ca79a962a7c8b58ca6a1af0e6c8474f439a963d747ad8caf2026376c7ed8f4304862fec25890d71eba3d6c6578fdb17f6090c6a58a671c7a2ee48788e8117be3e1459d8c63194e227c84350d79f462acc10490d69e873d747ad8caf15ee404c6ed8fdb14ce39147a18e9107ea2b5a7a1cdd515d12d5e75a908b1d0225046634ad7992e3d747ad8caf1fb6299c5e28c4b15ae33cc6bc8f81165e38f475a8b571d02365476c50a79e223d747ad8caf2026376c7ed90a71e2236c474883f51eba3d6c65790131bb63f6c5338f431746331c0058e35239a39148548c4b19ea34ec8844f439b623d0a853d0a719be3c447ae8f5b195e404c6ed8fdb14ce2f146258c251c4e391266fcb9119be42a472250d79c7a2ee46898f851675337e7ae8f5b195e3f6c6978a6719f62b4459c8f28984b2fec6128cdea14f352c7ae8f5b195e404c6ed8fdb14ce33ec7d18c1d1c8e429c56c90f11c8a435c74086e117f647d427a85a11bca13d48f98c2f17520c346884de597222f7c6f2800f175e2fca60ecf5d1eb632bc8098fa3183a31c478651cd9eba3d6c657841d092e42ba71acf5d1eb632bc7ed8a671d220fd45d18cc715b234bc67d90131bb643ec62590a91c8a2ce479450a99c7a449c44f90869e873d747ad8caf20263e8c6928fdb14ce33bc7a18e3521513c467ae8f5b195e3f6c5338f11178a2bdc6258ad719e638f48e68c1b202e306c6d891cd1eba3d6c6578fdb14ce3c445e28c4b19e62b5c8098f8107363e2c7ae8f5b195e3f6c5338f11178a312c56b8cf31f020e6c60d8f5d1eb632bc7ed8a67218e422c7408941198e3e541fa4f8b9f4634a467180772211405e80b8e171f023e2c7ae8f5b195e3f6c5338bc52122312a7c5ce9107ea422c4098cc71f1638d45d1c941026a2d0a72bc623163a2da475f4c1b9eba3d6c6578fdb1e22306c7408a67178a402c6254c1b9e2238f460d91cd09ea3d747ad8caf1fb6180c2588a67178a312c6798ad720263e046d088131f16365489a800f19ba3aac72b8ba31caa3e8c61a90f7210d306e7ae8f5b195e404c6ed8e45239a3f6c5338f11178a312c6798ad71f023a3c1cd9108a39b38f47ae8f5b195e3f6c5338f11178a312c6798ad72026376c5c58b89239a431c7408c1b1eba3d6c6578fdb14ce3c445e28c4b19e638a474491011e4e32348638e811c7a473456b90131bb6058449c885918fa224c0bb8dff1d3a3e5c6fb8bf1216239148ba908b1f02457c6638da1180e0fd470d8e8b20ed306e7d190e51ebe3914767908b073612c43018bb9226a3bdc39d8a9f1f8237dc8588cc71f2a0fd2880cf5d1eb632bc7888bc5189638f48e68fdb14ce404c6ed91011c8a3b3c60d900b1d01306e5dc8f5d1eb632bc7ed84b1178a312c57b8b8b17122bc430191351dee1cec54f800f1f8237dc66e90b118fa38d487d8cc718360fd2880cf5d1eb632bc7ed8a671e222f146328c4aa39b3d747ad8caf1fb6299c4a98eb51d0130767ae8f5b195e3f6c5338bc518962cb48bd4f119c7a3d747ad8caf2026376c7888e4522ea3f6c5338c1d1e1a38a47448e031d0247348808f5d1eb632bc78690131bb63c447229175239a04846628c1d1fb6299c7018e8102c23ecc7568ad11b262e447148e8915e22d8c5cc8d0b1a3234246038da903b23d64841900911263a747d851019e4e323464f91011cb236546b78ed9207e0fd28e6cf5d1eb632bc7ed8f0d2026376c7888e4514ce38a474491cd1e4e475a756cf5d1eb632bc8098ddb1e2239148ba8f0d1d5a3d747ad8caf2026376c7888e4522ea36e47148e8917ee3d747ad8caf2026376c7888e45183a2e447868fdb0776)))) (q (q (q (ReplayFast.packedGroup 6 0x2fbc5c84e6d9eba3d6c6578fdb167a1ddc8538bff1d0e35d40e68e0f238239b47868b911a863ef2786cf5d1eb632bc8538b3d1d0e2fbc7ed4cf3967a41c48538cf323ea3c340e68c471c1e3ff2786ccf320e247d47ae8f5b195e3f6c59e90a717fe3a1c6ac8e3c99e733cc81f83f499e73d747ad8e83167a32bc8098ddb1c8a33cc5c88d431e1a364c8538fdb14ce45b476c8e3ca2db3a048b68e03198e2c9c5978c0d1fba391c6498bbb139a396c5d99116981b30347614ed9967a3d747ad8caf1fb6404c6ed8e4519e62e448538e8714ce44648458cc699e73d747ad8caf1fb6299c56890a7167a3a1c6ba9071178a142c6258cf31db2391c75a908b073640fc1fa8e8316ae331c7408d4502c23cd444981771d3a3e5c6fb90b11cb647d445990189db33d747ad8caf1fb6299c5688bc5189633cc75a839b1c7a3b647ca83f49db33d747ad8caf214e2cf47438d751fb6299c7418ed91d012cf67ae8f5b195e3f6c53390131bb62cf45c88af715d23d747ad8caf20263e8c8388fdb14ce47d47728f5d1eb632bc59e8c4b202643dc7d14ee59dca180c5ce8e8318b20fd2574ce451baa2ba26accbb90d9e3cda772cf5d1eb632bc7ed8b3d172212c4853812f17fe404c7d18ee50e7607347078c471936328444b8d589dcb299c7728b6d08de3a447428b9c988f2a7c8538a4d212630848434d599ab2311c70e4bb3a0e2442c8534b3d9eba3d6c65790131f46376c59e8f5d1eb632bc57a90af178a3f6c53390131f4633bc6c78bb3162a345c57d8b05211643c47818d2d1b423d747ad8caf1fb6299c57a90af1a2e429c83b8ec318b63d747ad8caf1fb6299c8ab839b15ea43ac7ca83f49b430fd47418e811eba3d6c6578fdb1b42429c6c590eb1d85362e6638d8b16063b0a59ece45167a41c485391f5010205b46044b3d9eba3d6c6578fdb14ce2bd48578b3d204645bc729846f1d023a0c81f83f49ca72edc85380b717fe3d747ad8caf1fb63cdc54f81cd1c1e394c6ac8c2ea2df41c48fa510b949a442c7534b3d976e429c05b907121fe2cf483890a7176e02dc5ff8f5d1eb632bc7ed8a671ab235dc83b8c8507ea3a9c741916f214e2ffc6178a9ea2df3cdc2378b9c967b394c0048dff23ea429c5ff8f5d1eb632bc7ed8f3714ce33bc2378b9d1d060fd456c8f8107363e52838cf5d1eb632bc7ed8a672026376c8388e45167a2bd48578ad122dd2cf67ae8f5b195e404c6ed90711c8a2cf47ed8a6722f6312a838d0a720e204bc75c5071a14e2ffc83883f51d063d747ad8caf1fb6299c8098e3d226a42bc6258af7238a3d747ad8caf226a312c8578e3d17723f6c8538c0517fe404c83883f514ce180c8c28a9f001e073460f917f19ba383c663800b1c82308c87c8b1d1aee35f48b98eeb1f46322c7b14b1d89ae188c58e8d391bba3b5407b90a31f45471674090f11f4635d43bb91c5205246e46a18dc3237e3d147368edd1f7a4152611cce7184539060e68e0f153e2ee45ff8c05100e39046ad8d631ca645ac7974c239cb6423c5e14ce79aee339c8b98eeb184544d671e8bb9214e2ffc83883f51d0630147ae8f5b195e3f6c533901315c63c342588bef1f4643c487b8e810c0644d427a873b153e003c60f8fc11bee3aac7788e3d14ce42c41548e5b210e0e6c173908f1ba218ac5e14ef1a116331a797c521084a3e82838caf120e1429e57890a71d0641c41fa4cf399e63e026e9c8071ba5436e67990da9afb350c6be86bb1e5d34d669a914ca14f2bc48538ef107ea3c447ae8f5b195e404c6ed8fdb14ce2e2c5c48e3d224e3e8c8788e810a262acc801895321ca3d747ad8caf1fb6299c80991271f4643c47408e3d214e2acc80189531e2238a47448ddb178a2eec5c68d7f1eba3d6c6578fdb0a262aec5fd8f191e922a7a5c6ce45171a2b1a872cb91189643947228ecf17f62ee42588bdf1dee1cec54f800f1f8237dc7a48e312162355c6fe8cc71b72008c8468e6695673c447ae8f5b195e3f6c5339013224e3e8c8788e810a2633bc71e8af1214e3bc47148e890bfa376c5598f0d172203b46bf8bbb225238f47ae8f5b195e3f6c53390cb158d44a672284f52252356c6ae8d191ada33941fa8db114ee03dc64c8cc710760aa44e68e551d3a3eb2672cce50ac239647058f2718e2325a563cac71e4e475a893ce3d15e2429c77883f51e22352c7ae8f5b1c523a242fe8caf2026376c7ed8a6712ce449c7888f5d1eb632bc7ed89671af238f457890a71de20fd48098ddb14ce3ea472291131eba3d6c65790131bb63c4471e8fa91c8a3f6c4b38d7915e2429c77883f514ce3d645c88c4b15ae319470b51139d0245b475a8cc72226312a893d00315663c345c891271c8a432c4068c971c2e2ce468e8cc51dc23c4c7058d8d16163a0476e86dd030640dc08d90731eda2ff461750a79e223d747ad8caf2026376c7ed8a67214e38f456e8f5d1eb632bc7ed8a671fae3d747ad8caf1fb638f45338e291d12404c6ed8f2b1e223d747ad8caf1fb6144c8538e3d12a6363c55d8bfb1f56378c44f8c869bc72ee45fd8de31aae329a795ce451e562b1c79391d69faf43c47404add9f4635e44b38fa91c8a2b4456e8f591722312c285893919e63f5c7848f81112605dc5bd800b1d3a3e5c6fb83f52162331a56ece811eba3d6c6578fdb14ce404c6ed8fa91c8a) (ReplayFast.packedGroup 6 0x38a474485fd2192360c86486bb09b2174c7478e5a971715b45c58e8318c21aec26c85d31d1e44225c5ce4f1b0e422c6634f73a0ea3a0c8598f731fea3f6c6578e291d1217f48678a6715b236e46bb8b8b1be20e6c5ad8e811ebe33d47278d872116331a5c5ce83157e3a8c8598e69207e35dc7b98ff51c1e3dbc8278fdb195e38a474485fd219e39cc71e8db914ce2e2c5c48c0516fa2ffc5dc91851ffa2aa47f58d951cb6436c86e8cb5211634a46779181198e338c7058d871c952df68598e831b72377c7228b2b2116331c6c38e4f0ba63a04701900aa30b3a0c71e8bff1bfe46146ac8e81088247d26efce83214e38a474485fd1bbd373677e8c6316fa373267ad0b31b621aec2e98cf51969360e7cf8dfd0e82393c7a58d830b623e826fed0a721923e7c1738d771d3a37f471d8007173e3f1c882861b1d3d402e56c856520162e147a04e8f9dda32d47d28e8f1c8943fe6c38b009bfb393c7a58d831b0a3e842d88fec96a341d433f860d18113f2674190a71fb638a474485fd1f9242cc74190491b72301471e8b511a962fe46b98dfd0e863b0471291c708c6370c87f8b3116d23d1476e8b711f363a043cd8b611c0d3f2676b8ef49f37144c08d85311ba12dc671e86e516e1412674190a71fb638a474485fd20923e6c7e48ed71de93e6e74190a71fb638a474485fd1bbe42cc7418a671c7a41245c58b891fb638a474485fd195e3e6c8248b2b23da370c87f8b6916c237d28f6ce831c7a3f6c7148e890bfa47b476b8e709f3739cc7cd8e451a3205dc845919d198e34246948ed7218e39c47409199213236540b08efe9f933a0c71e8a671fb638a474485fd195e2cac81a8e811f923a0c5338b2b206a3a043018e3d17fe04bc5ef8a9f039a383c68f8dc321fe2b9c67390749a3f429c6cc8c9b0c36347a7e4cf6f1bfe461413f8ed71ce23f2484c5035a18e342481a4ddf9dae3bd28f6ce83214e2cac5338d991fb638a474485fd23da34647408d1f0c36377c30d8b2b20ea299c56c83d316ea43341cd8b6b1d792dd654b8cab0e6600248648e9f1fd9377e812902d1b2a214c2e78c011bbe299c56c8b6916ea3f6c657918721ee2b8a5bad10907363af26efcce11d4d3a7e418805d1d3d33d667a8cc6a3db431c8058d09214247b481a4ae3a142391268ccd19233941266028e3d20922ee45ff8ae31a9635cc6ef8243025e3dbc760904f229630dc7f58b74a093429c7418a671fb638a474485fd16a241246e190ff1dae42147388ef51c8a2cc48bd90a0a0933a0c7ed8e291d1217f476b9049214e42cc77a8e7114ce38f45988bcf1dba2bb45fc8be100121ccc76091a7204e429c5f0800919023b0439987951dea39c46b98bf91a9638f45338c05187e3104866916b073605948308da7175e407a813d02720e92bb67b990971c1e441c6ca919896eb30f47f64ae3a14e3a0c7ed8e291d1217f476b8e94a38f00247b78be19ae62fe45f050499ae62fe46028bc31a9638f48fa8c4903ce37f43a18e25209a3e7417f904896e7352c71e8c4d14fa2dcc6fe90ed96e21d0a8b2c54522c92d4674190a71fb638a474485fd1dae3a5283acb7916fe41d26c4cd731b112afe7418abe9d473a8c741ce83216740fc1fa4ae58f7e328287ecc711eae43f28b1c497083a417282bc58920b92bae80a8f5b15d634047d18b2f15aa262457f916320ad2aae6028bb91552452c004512f97721b3c7e7912e961f4304399913c95832bac80a8f5b158135a66668bb51ad23e6a560cd0102fe2b546e48b0f15813d5e4e9905c97b717045ed50579eae415a87bd0f721b6415a560c67720b932ee65d8e68957f2afc2fe8ac11d112afe5758ed71ce12bae5758abf15562b948594abd957a40fc1fa8e8316a23a2255ec5fd1dad3a8e7518c2715792b9e5b486231d7d461e59a91869eaf43dc8594adf99262b7a622cc451926019c7ab8fb69e9b40547ad8a671e9a2b9c8b490f7216603b4876513b9a0238f48e3913a9f4740545f18fa51f462b8c5ba8ea095cf2b9c57690b29e7f3cfc2428e32a07b066481e502b980a38f48278feb02ca0f7c8154c3795c230dc80f4f7397122e2c7b94c61955a2abc630901496a72d4474485fd1dae39c45a990149fb73d6c7ed8ed70bfa3e5476b85fd169a3a247418c5907e93e567ca83f51d062d447444fdb9ce22d4c80a4c6198c239c259ece731c8933665de8f6b1ee62eb46a18cd89ebb25b437290b6990b24442d08c851d4d3ac6520915d1d6238ea85bd0b715c141c68b58fec9cd339a4853d0a720e23d7460091f49ebb3d747ad8caf214e2cf47ed8a6719e6404c6ed8b911c8a3a3c857880d15e22f045788b3d1eba3d6c65790a71aea3f6c5338cf32026376c5c88e451d1e312c6a190af101a3a1c5cf8f351b6226247fc8b0d21952f065e08db11312432c5868e2098c3318476b50cb9eba3d6c65790a7167a3f6c5338cf32026376c5c88e451d1e312c8658bbb1a8642bc4068d931d9638e46e18db3222d2bc67ae8f5b195e429c59e8d751fb6299c67990131bb62e447228e8f1896432c743907115e205dc1a48e0f228a43fc8bf8f7107ea43e466350cb9eba3d6c65790131bb62e447228cf32196391a5c8cf5d1eb632bc8538b3d1d0e3f6c5c88e6d1eba3d6c6578fdb167a1ddc8538bff1d0e35d46a18bb71cee38f45d28f369723)) (q (ReplayFast.packedGroup 6 0x32ec79385fd1eaa373476b8e711a0239a46b48e271d0205fc5fe8e3d22aa173489c91f497fb42045fe8e3d22720bfc2e68e251f3e14dc6d54f559fb638a48b485fd1dae3cea59ecfdb1c5245a42fe8ad915aa3d5459e4f3b9fb638a48b48cbb1e4e39c46808d691d0238f4713817f1d4e2ff489c82ff1c4a3cec8ae90571f45389e56a8b2d195e2e6482e8e27083a2f6c7514d69995e34041338ce915aa2e647518e2720b936168608d85189a35c46b48d811f4139a6714916919763c9c2fe8caf1a02382c7348d1d20b94126454904895fb2e147ed8e2922d217f457e8a6715b233ec7ed8caf1c5245a48bb8e0d165a3ca257eced71de9327e7a28edca19343c475a8cb4a09307946e54b85970a412483a51d39772474a824d0490cfe183460450499fb6412489d90c9193e2bf47d1914d17fe446c69e8e7aa29b3f6c82490c92276327c57e8fa3229a1a7474086bb16ba2d6c6dc8e3d1aee366471491690bfa3b5c8828de11ce2340456a8cd31b2a390c34e8e810d7636e4568908b19f2331c6c38b009c873a8c8528f311a1226240ec8e43198e361c6a28b009cf71a747404b019602001c2b68e7b1d1a00e479a514d9fb640f6595906f207a342c8a68ea295fb3d7c57e4c9f9fb6412489d8e3d2192327c5ff911b1b7234a47fe8d3d00123a047168441167d34a67ed913b223636e46bb8bff1c7a2ee46028fa31a522efc8ca8e811d4613d46778eed219a361c2e98e4f0e82001c74e904f1fd63fb4771911d194213046ca915b207d327e7ed9049227635dc8648e2922d217f464f8fdb209243246828e2922d217f46868ed71ce23402682cfa31c7a3f6c89d8d051b4a35dc6cc8e2922d217f476b8e711a022b546f08e7322a2454c76e8cb91802437c35d8db91c7a2df484587410ada331c74e8d871a8a44742de8e8ca1bf437c8404cb99fb639c46808e2922d217f47398cd31b2a44ec8a88db91c7a35dc7638009152e38b478b91211971327e7408bbf1f46327c7058ed7204a39c45cb9096a2372ffc81090351f4634f47404cb996fa437c8fa4de19aee40948824d059fb62cac5898e2922d217f476b8e711a022b548378d051e51409686085cf0c361ccc812513b9c5245a42fe8ed71de93d7e56c8f5e977f43c457ed1951d452cfe5a791f49a1b2b5459a8b131c5245a42fe8caf1a523b5c7388f291a1a2cfc82e85891e062efc57e503d965640f27afc39b1ebd40d65959035207a3a8a69ecd771ffa09fc19886bb00122a5c66e8d3ca04334a48ce4ad195a20e6c7c050c9a19241d2687ce3d1772352c37084f5186e1d0c1c68e251c622dc47dc8463001e37448108d0ea1933f6c8248f4f219219fc3068c08a19335dc5fc8d4b180a3f6c71491690bfa32bc5878e73219236e489d8e4522ca37847408fa31552047465c8f4d1dae39c265ccc0517f235dc58791651d02352c65c8c21223647d2864cfdb219224440f38e8119b247d2864cfdb195e38a48b485fd1aee2fe45878e731a9643247418fdb1c523a242fe8d7717f22c3c7398e3d180a3ac47d18bd91c8a3b5c82b50c99d0243247228cd91bc23e8c8438c21223647d2843d0871e9a3b5c7384aa99c7a2ee45878e2922d217f465790cd1dae39c47a6910915522aac0ce831f00121ccc7079089189e37fc7f3894d1c02443c7d0513b9fb638a48b485fd17f238f476b9057172e3e8c7588e80a2cb24445ec4de1a29237847fe4f4da1e227647a650879c7a2ee46bb8c05210e45948fa5087a10e41c45544abf957e44ea630ce8318c12d4e7418b529a032afc68050dfa1be429a734ce691d06314a70fd0b31c3d441688290a6995b3a0c656503fa07e3262706ce691d063832890d0b322413da67418c271ed1385e7418e171cd141667419058a2a742cc8a950b9957e42e2663d0b3198d31b655f8c6ca2d33a0c7444e959d2a429a76ed0b31db93a067418e809d473a8c55f91689c17382c7344ef59dea429a66cce831c523a242fe8ed7214e1e6c77a8b311f2143267418e291d1217f476b8b97a14e2afc7518caf1ce23bd45978ce922d2466675a8e0320b9415e7ed8caf1ce2415c669d0a7157e3a8c77a8b2f1ce22b5471e8fdb19a646645cb4bd99a9638f43708bb909ea2f645708743071a38945b890c922d63ee42318dd11f3e408649390209e9f3a0c8538e291d1217f476b8e94997335dc5878c0519722aa48434cb996aa00243998cb91c5a3fb468d8c3f1e9d415e33b90569f9331746318f24997342cc5aa80090e6641c47f68bf51b9a35a47538d871972331a838c00920e21cca7d1ce831c523a242fe8caf1f923e8a758c9111a9635dc602915d0d7629043a18ec11d5e3ac44498cd9176a31347b98c4d187a29046bc8f9f031a3d727b9c74322ba06346ec4fc99dae39c2824d0491f922d447b98e83214e41247e48b511b323f6c7148e890bfa2bdc09791850012326c30d8ed719523bd257bd0491f922d4483a8e831fb6299c6ef8e3d1b722bdc6f8839b16b6130c7408e8314ce2b647af8d771b323f6c7148e890bfa3b5c6308e71157233d45c58d7700121ccc54b8e9d19563f8478b8dfd1c9e3d2c71d8c2118c6355441d8bad175e3b7c30d8ca2971744f4600908095ef429c74190b31aee2bdc71e8a671fb638a474485fd219a3b5c77a8b2b20163a045c58e8314ce31846bb8d991fb6) (ReplayFast.packedGroup 6 0x331c6228dd90a6e2b32705ce0b22c244447d18d791b1d31161b18c449b1f2fec6c78883157e30dc8cc50bb97f62bf45968d271fb638a48b485fd195e42ec81890391c16365476b8d6d1ce243f482e8fa31bf6220c7188c33186e36e45af8b611bb237d4808519986c6376259ecb2d1a5e299c67d8ad91e51367e7ed8d9f1d022cf47399199157a39c259ecb2d1a5e299c67d8b3d1e5138964368c490e86389417f8b871f6e36f46188f9e9b3f2bf46f78d9f1fb638a48b485fd1a662cb46978a6719f62b647944d339ce634cc6e180f9003e3bf475385a11dae3cea699cafd1fb638a48b485fd195e34cc76b8e70982f2d2c60b4d359c7a453c7408bf9180a352c5338d3521f236e466391a705521d0c712904d05fe2d545e9919096ab2d548408f9f1a36052461f8e18a217442c6e64efda3963bf260bcc17238d30260b680811811471e7ed8e2922d217f476b8ef4982f3f6c7149169182e385c57e8fdb1c5245a42fe8ed71d2a471c73490cd1c7a370c6b98bf91a9630148f291631b862fe46c480230cd6469c712846323ea3e6c64f5163a2c647d47a28edd0a6237648c88f230dca43b2734ce691d01471e6b98bf91a963f6c71491690bfa3b5c7388a6718c2301457e8dc1238e3b047168fe9234e38f485c8bf9219a2e1285cce8121e242e453385651ae62fe456c8fdb195e3ad45978e031f0243246588ea119f2259c2e7850b1e163b1a85cd0b9186e417c0c18bab174e413c60c8c3f187a3c148bb914aa09f3a048278e3d180a299c57e8dc11fda31346168feb17720f7c864909717ae173c763872920963df43998a970702225c8158bed19ba302c5648e04982f32ec7a78f27182e3cbc7338e0720ae30146b98bf90dc2321c0c68c370e86430468750579d02415c8fa816d01023022703cc171ce6381c8fa816d01023022797cfdb1c5245a42fe8ed71ce2305c6028d7317f232bc7978a9f02ee1d0c6bd8bf91ae6305c79787431b862bf475f8e071d0232947394d7ba21635ec8019093194a3a047a68fa304fe220c5d88e3d17d62ee46a650939fb638a48b485fd1dae39c4739909300463f6c71491690bfa3b5c7388c1717f232bc7398b3d1c7a3134703910b1af6400c575898915fe457482e87430ef643ec56f5093a3323a02652c02319493cbe60c8dc31e5e424c8fa8b3122122d848624adf95be331a703cb2f1b862da40bf8b611c0d305e6b98bf91a963f6c71491690bfa3b5c7388c171d0246647398e0f15523e8a707cd7317f23ff413f888300122a5c7078dff19ba2ec28ccccaf19d22cbc8cc8ea2a0af2bf47c8cb310f3627f47c84c179ae62fe460b90570dc247d42d08ae11c4a0bfc5a78e3ca0af305c7ed8e2922d217f476b8bf91ae62c3c73991f50b42415c71b8fa2982f3f6c71491690bfa3b5c7388bf91ae62c3c6028c171cce2b045558c871ccd2b065988d7317f23f6c5608dc91f463654520910700123b0461b8c86955706346874dc9966239cc59e817f1b91305e5988c051ae62fe46a58afd1b82008c71e8c4d0cd6305c55584f523a62ee437090f5216e452c7e788ad06ee375c7a84c179c7a19ac62680231832305c5fc8d73161e30146a58fdb15823e8c520915d0e860e347608e25209a379c5da8fb91f7e3854449800908c63e747d08f991c2640b415f8165177a31ec63c8dd114a233046d14ac19fb632bc5604d7b982e321a87ac66b004613d437090f49cd3370c7348ebf96d22cc43cd89fd1d7d458e0b680811ef545de0b28dbc96cf05245b34e69a3ea05b40408c08970b35cc8f291c695fb3f6c89d8fdb1c5245a457e8b8519763c9c7348fdb1c5245a457e8b8519763c9c5998b13195e45dc56c8f289cd32e047514f6f9c5a3dba57ecfdb195e38a48b48b8522ee2bf47348f4f22c641d471491690bfa3b5c7388cbb1e4e44ec6bd8bfb1b8632bc59690fd1f46220c6838e31186602247aa9080a2c73f6c7149169170a39a465d8f2715fa370c7398e2922d217f476b8e71227632bc8b190d91c4e417456981d91c79341e5968d9520724364683905d15b63ca2718cec11c623abc449800f176139a65c28e1714ce2b6467d8fdb195e38a48b491770bfa3b5c77a8b2d1e513d565b48db912223afc3cd8e8095fb3f6c57e8f4f1eaa41d46708e689eaf23fc7ab4bb1976241e47b54e699cd2263c53e8dd89cd339a478b8e711fb638a48b485fd1dad3c5e5fd8d4b1fb638a48b48b8519763c9c65791770bfa3c5c6bd8fdb195e44447d1888322921d0c76090c111261d048d08d671b993c5e8b08f17165a32bc61490bf18ba318c8248dcb18fe37cc86c905c98ff3c6c63f50bf9c7a2ee471491690bfa45847058b2d1af62fec6a590bf0e860e347608e31209a430478087411b0a3e7c41885371c7e3d2c6b08d551b0e36c48b28f751736331c7408d9d135e40bc6838e6516ca01e459450bf995e2cb46bd8bfb229242fc5708fa31b2e1b846928c711d0241748788ced1d463c0c5b28b61159646da78bce0b1d4e38f45a78c49126e44bc78b8d611b0235c46044e699fb644ea6e6cb4b2211359e184863d1acd44466388f569eab3d5483a4c29820a22a481b4f5595fa3f6c7a78f55227539ce7ed8e2922d217f47228e73185244427aacfdb1c5245a45c28cbb1e4e17f47aa89111d0235a476b8e709eab35ec7ed8e2922d2))) (q (q (ReplayFast.packedGroup 6 0x17f47ad8c61156a433a6e9cc171a86374a697cd2f178b305c5e28e17217a33347548009153e2ab43598d431c7a2eec8208417227636cc5ff8ffd237a47046e083311e4a44fc7404db39b662d4c7ad4db39792305c5e38e3d1c2e42f45568d431d521acc5dd9041100e36cc6598d93197a2f148298ad520b2305c70b90bd1d522ab43598e3d1966422c6635059a0b23a8c0cc8ce9214a3cc48198d0b1a1226248f19008a27744ec74b8f5a955b3f6c5564e979dea3a5c76b9015158617f2556ce3d155a44ec70b8bc51d4646547d14aad97922bd460b8bc71c2e3aa465e90bd178a2ab455791690bfa433c7ad8be31ebe43c48458cc71c3e32cc6498d95016e1efc72d918720a5385e5e28e17182e38f453390c70d6635d46f88c171c7a431c3599119198e35d40b08f5914ce442460b8e3d17761aec6be911f11260d2430483351d3a386c6dc8ec9211a4332884d10919fa42346dc84c323ea2d445b35109a21243e483a4df19d0237c48458cc722fe32cc0bb9179026a429c89f8bc2a14f332c85350c7982e299c71e8aad155e45a42fe90cf218e299c6bb8ddf1f9630226efcaaf22d217f455690cf1eb6377c8458cc7182e35fc71e82a9139a351c5dd90751a5645048ce90811b723004624814917260bfc7168fcf1aca3eb2863ce8121e2431c8458fa51a12331c59b8e45016e2ffc8bf8a9f1ab247d2722caad155e45a42fe90cf1eb6377c7228b2b1c06402a6bbcc171c7a299c5568aaf22d217f48678f5b1aee37046ef908b198e351c4e68d870552174c7d68f39022e3fd46f48ded1c9e3fb46dc903d2199302660490809f97450483a4dc19b822d425e2cbc5182e35fc5e38bc91f96299c55791690bfa3a547b58e1717f235cc6268e81229e227c6a58a6721e23e1c8d3879b16d22cc483a89fd1cbd352e8408c171a9630bc3a18acca29f35fc6268e811ae62fe48a78b731bb13dae76b8ef49d2b299c55791690bfa3b5c74a4fcba17a33347e58cbd1ed63f8c0048a0700b21d0c3cc8ccf1d5235cc5fc8e3d17d62eec6a6918d184230dc627880f12da3dec7758d95016e1acc7098d41232630ec61c8da71dba32ec5e391151fb631b265dcfdb22753aa660b8ea919763c9c7b48ac3958645a2667ce95199e3d3c7ad901515863b5c8b485fca34f30846b98bf9131e469c1c68ec1001231aa7c3cc17155a2abc8b485fd219e365405b86b31f0e39d2626cc171afe35cc5fc8d4b1c7a2eec6268f230e8641345b88f9d12da4642626cd7f182e31346b98bf91a9638f45dd8a67190e41c4733839b1f92423c69a910b15ca400a7e4cbf91f9241d47cf89110e86469a8a7cc8720ea453c8668e671b123e448404d4d982e35fc5dd8bf91a9a463461e8f78989b305c6bf8e3d1776352c5fc8c4d0046469c3a1904d1f393f266bf8d4b1f9245ac488874321392f165e28c1695eb2bd460b4bc7978e305a6bfcd7f182d2f265e48c179fb644ec60b8afd1fb6367c5c08ea29b3f305c57e8b331a5e2c4c56c8f2895fb2bf460b8d2b1b823f6c71491691b3e39cc7538cbb1e4e39fc81d8ea31f1e3f6c81d8ea31ce63a9c714916919763c9c73f8b7922753e3e74087a7227e3e3c7238f3f0d9e36c44468423168540ee7ed8c1715fa40ec7ed8e2922d239cc7538cbb1e4e39fc602913aa0773a0489f913a9cff3f6c57e8c171a5639fc81d8b2b22753a9e70b8e731fb638a48b485fd1d4e300c76b8ef49d4f299c7398d9f1b86305c57e8dc119fa31847538b2b227e39fc8408e812042395c8848ab722f632d2753cfdb1c5245a42fe8ed71de939ce70b8e731d4e2dfc7ed8dde9ce739cc59a8e931cfd2cd660b8b3515fa34ac8374ea7982e2bf48a090809b3f2bf460b8d2b1b823f6c71491691b3e3a9c6cf8fdb1c5245a42fe8b6118063b5c77a4ea799763c9c7538d151d4640d47ed8ea71a2a3a8c5bc913aa06b3a043d390351f1e391c79f86cf1b62108c33e8b4389463e8c5a18edb198d2de660b8fdb232a30245bc8e4d1f4534567538afd182e34ac6e08fdb1a2a3a9c7ed8c052275345674087a7227e431c8788e471a2a33dc7d186cf1e42331c6d8867d1db62d0a602cc1715fa33f45ff8c051b323f6c71491690bfa30248668b791c9a3e8c7768e3d206644148368c49169e365c6b5912f0b9a081c5878d511f42260c7dd4e4d88de2ffc7268ffd17ea44ca753cfdb227633847534e7f982e2bf404f90809807305c57e8c03227e3a0470b860316f2302471e8e7f169e04bc7b74b619fb638a48b485fd16c233847534b619dae3bd2753cc1715fa2cac753809f16d22d846fa4d9f9fb638a48b48d9f16ca367c7ed8b7f1bbd2d9665d8f2716ca44ea749cb651fb644ea5b2cfdb1ce6305c57e8d2b214a2d947514b7f94ce2d9470b4b798f5622cc6ec4b659c7a3f6c71491690bfa305c57e8b2b1dae39c4600913f1a5636646578b6516f22dfc8bd8e93196242847228f93220a46748a88ea11ad636e48908f0f2279367e60b8afd2282420260bcc171b3e3f6c71491690bfa3b5c74a4d9f9b3e3f6c71491690bfa3b5c77a4d9f9c7a367c5fd8b3d2176370c57e8def003e372c07c8efd1d4e129c6e68e251fb638a48b485fd195e3b5c7388e0b1c7a367c5fd8b3d2176370c57e8def003e372c07c8efd1d4e129c6e68e251fb632bc6b68d8f1f463d5c638905d21f6) (ReplayFast.packedGroup 3 0x305a7f1c807182d350e6a18c16978f2c4c5e38bc91fc52c4e5998b131a5e299c56c8f28966733ec5998bc49a4733ec6918bc496272c4c67dcbc5182e33ec6668a9f2276333c85e8e3d17762bd46388fa31a86374c5fd8301110646f48204dd3982e2f1c5e48bc519f63f8c71e913b15ea31c47d18dd3199e245c5778b2d217a1d0465e8cad1ad22b5424b8b6302422e64740903723ce41ec6858d091a4e05fc8f181d9190a370c87f900899f734bc5e28a6715b233ec55791690bfa3b5c77a8b2d1e512bd657a8fda9f473e9c7d14fdb9fb638a4657916918ea41726b4cbc51fb638a46b4916918e932b65e38cad18da)) (q (ReplayFast.packedGroup 2 0x3a8a557d13b155e45a42fe8ed71ce22bd467d8fa31a8631847ad8d23168e2d8c6ca8bc91a022edc60b8e3d1fc6373257acb1315e93e8e5898fa299f733ec5538bc49a032c4c6804d23978a348c5999030970333ec5c08bc496c7348c5b18bc4968f33ec5a38bc4982f305c5e3904297931d245e24bb7976e) (ReplayFast.packedGroup 0 0x22762abc5a98f5b1702))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40040000000000000000840000020000400000000000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40040000000000000000840000020000400000000000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6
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
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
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
  have b53 : plus l z d 53 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 53 = true ↔ _s 52 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j6.mpr trivial)
  have b87 : plus l z d 87 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j2.mp) (eq.mp a))
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  exact peel_all [8,58,77,102,107,174,186] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b29,b38,b51,b53,b87,b93]) rfl
