import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 1138976170883411369896697168012)) (leaf 4309361)) (.fork (.fork (leaf 42682916941) (leaf 51129505521691)) (leaf 4555191))) (.fork (.fork (.fork (leaf 467537224469) (leaf 123709085556937)) (leaf 469282267927)) (.fork (leaf 16228415060087103611) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 1109252612881106658073752371264)) (leaf 67627146567723)) (.fork (leaf 4530727) (leaf 16223910910703919227))) (.fork (.fork (.fork (leaf 4456857) (leaf 4440501)) (leaf 56138415)) (.fork (leaf 55530505150469) (leaf 29140078338053))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 53385567)) (leaf 40134925950981)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 56924943)) (leaf 8246941245443))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 457335431929)) (leaf 30238650343447)) (.fork (leaf 58399683) (leaf 4555189)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 1143928535577249675704961974350)) (leaf 4456961)) (.fork (leaf 35737416622125) (leaf 124802288148579))) (.fork (.fork (.fork (leaf 4571585) (leaf 57629541)) (leaf 4571535)) (.fork (leaf 123710025162959) (leaf 432904823479))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4211043)) (leaf 99517413531813)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 458677773053)) (leaf 4276563))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 4292891)) (leaf 70927023743073)) (.fork (leaf 631) (leaf 62129856700463)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 40266702889)) (leaf 4587989)) (.fork (leaf 140204578660475) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 26940249612297)) (leaf 4456945)) (.fork (leaf 101716973658265) (leaf 137997233119339))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 70927023743041)) (leaf 98)) (.fork (leaf 4489679) (leaf 4235779))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 112706183602251)) (leaf 4571537)) (.fork (leaf 583) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1138976170440675999679115264076)) (leaf 58384685)) (.fork (leaf 66527500738601) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 58384705)) (leaf 57269049)) (.fork (leaf 792339658304644129070137081888) (leaf 54155709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4407683)) (leaf 68726792233005)) (.fork (.fork (leaf 123709622493337) (leaf 1188490447982663666200514658400)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 92919001325703)) (leaf 1188499817268446144018875940960)) (.fork (leaf 137997098901619) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 58384753)) (leaf 70926621139049)) (.fork (leaf 990414902064898750246514917392) (leaf 4374825))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 53332287234073)) (leaf 4440493)) (.fork (leaf 57039645) (leaf 99513654517813))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 1188499817268455151218130681952)) (leaf 129208120270947)) (.fork (.fork (leaf 62125695672361) (leaf 140204577906811)) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 56679153) (leaf 139104664461493)) (leaf 1049843277800734667185996464168)) (.fork (leaf 458543538941) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 4522453)) (leaf 45631544647683)) (.fork (leaf 443643552467) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 40132468775) (leaf 29139004465157)) (leaf 4506085)) (.fork (leaf 1129071441495703231432567619656) (leaf 85218258280459))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 72019286777859)) (leaf 4456887)) (.fork (.fork (leaf 51407077454) (leaf 473711993635)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 445120127705)) (leaf 53942691)) (.fork (leaf 141303956250817) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 1163730740281207899548793618518)) (leaf 114912455172233)) (.fork (leaf 53332689936415) (leaf 470356140827))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4268551)) (leaf 4227357)) (.fork (leaf 61026049810471) (leaf 124808731320451))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 441898509007)) (leaf 53332690001951)) (.fork (leaf 647) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4325715)) (leaf 467402990357)) (.fork (leaf 935920755438411884356153589818) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 119311307448473)) (leaf 454248047345)) (.fork (leaf 22541129293829) (leaf 18143619719177))) (.fork (.fork (.fork (leaf 4588021) (leaf 437468783299)) (leaf 54335955)) (.fork (leaf 55401045) (leaf 118210990497927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 13745036271621)) (leaf 39033266823171)) (.fork (.fork (leaf 57465681) (leaf 56515293)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 4555237)) (leaf 138004616012003)) (.fork (leaf 4325697) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 990405230067978467210733617168)) (leaf 45501833335)) (.fork (leaf 64328477483107) (leaf 4276579))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 112707257475149)) (leaf 53331750412365)) (.fork (leaf 593) (leaf 472235418401))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 141303956250849)) (leaf 4497955)) (.fork (.fork (leaf 4358513) (leaf 55531042086981)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 85221748859011)) (leaf 55056939)) (.fork (leaf 70927023611969) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 76424849481731)) (leaf 4325661)) (.fork (leaf 56187573) (leaf 57728185999369))) (.fork (.fork (.fork (leaf 4538769) (leaf 18144022454287)) (leaf 72018749874179)) (.fork (leaf 4342093) (leaf 467671458581))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4309289)) (leaf 54494462076)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 33538661785629)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 455724622579) (leaf 461630923525)) (leaf 55958169)) (.fork (leaf 68727597867061) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 911196409186092210183895384112)) (leaf 43432789811215)) (.fork (leaf 117111747322053) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 48453926946) (leaf 69823216607263)) (leaf 67626341195803)) (.fork (leaf 4440461) (leaf 226))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 55974555)) (leaf 124808194449539)) (.fork (leaf 4276505) (leaf 43085619283))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 990414902064898750246649167888)) (leaf 18144022437905)) (.fork (leaf 4424129) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 139105066770555) (leaf 22541666164743)) (leaf 4358525)) (.fork (leaf 128106594902153) (leaf 442032743119))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 135805726941411)) (leaf 4506089)) (.fork (leaf 138004481663099) (leaf 475188568873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4309323)) (leaf 5014110)) (.fork (.fork (leaf 16480603444543774819) (leaf 53332287348761)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 475054334761) (leaf 822053844696854088489839919116)) (leaf 62128917192777)) (.fork (leaf 4424133) (leaf 1267728283084220669928156954752)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 124807791796355)) (leaf 107211175518211)) (.fork (leaf 1049843277800734667185862017064) (leaf 72022508003331))) (.fork (.fork (.fork (leaf 43756789853) (leaf 86322064891931)) (leaf 455590388467)) (.fork (leaf 70926889525345) (leaf 133606166782051))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 127004935774343)) (leaf 137997233119347)) (.fork (.fork (leaf 124802288099427) (leaf 58384767)) (leaf 4342113))) (.fork (.fork (.fork (leaf 4563499) (leaf 141303956119769)) (leaf 95115071070253)) (.fork (leaf 53959077) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 55630449)) (leaf 4588001)) (.fork (leaf 4235779) (leaf 57730333745223))) (.fork (.fork (.fork (leaf 4407791) (leaf 737863646672391243276268879882)) (leaf 767577834835439091427274276886)) (.fork (leaf 56531679) (leaf 460154348287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 135805324288227)) (leaf 4506061)) (.fork (.fork (leaf 42334217707533) (leaf 138003542139035)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 53332287348821)) (leaf 99513654485013)) (.fork (leaf 4538777) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 44531361898505)) (leaf 123705863954577)) (.fork (leaf 911196409186092210184164016208) (leaf 16512158879041675419))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 53762445)) (leaf 87421577486363)) (.fork (leaf 455456154355) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 762606125262424593148619816980)) (leaf 911196408632676376074215096368)) (.fork (leaf 136905641205941) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 72018481422339)) (leaf 67627280851043)) (.fork (leaf 130) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 87421577420827)) (leaf 53330676293649)) (.fork (leaf 136904298930329) (leaf 4587979))) (.fork (.fork (.fork (leaf 53017886822) (leaf 57432909)) (leaf 70927023808625)) (.fork (leaf 615) (leaf 43433863553039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 123708011454623)) (leaf 122606352326811)) (.fork (.fork (leaf 53565813) (leaf 132507057823917)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 4358445)) (leaf 4342043)) (.fork (leaf 464449839883) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 55531042054213)) (leaf 138001394393243)) (.fork (leaf 464852542219) (leaf 56711925))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 53025075)) (leaf 136901614280857)) (.fork (leaf 4506001) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 53332555735117)) (leaf 569)) (.fork (.fork (leaf 53205321) (leaf 4489665)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 649)) (leaf 42336097181701)) (.fork (leaf 53332287348809) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 4489633)) (leaf 136904298930377)) (.fork (leaf 68727060930605) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 49796268086) (leaf 53332555702301)) (leaf 4301323)) (.fork (leaf 121509793341517) (leaf 911196409186092210184164016176))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 127008962797667)) (leaf 4301323)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 871577492225609516479219892256)) (leaf 140204578398331))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 53332287299657)) (leaf 136905372803301)) (.fork (leaf 437334549187) (leaf 102814874558491)))) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 52642485)) (leaf 127008023060679)) (.fork (leaf 4522451) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 4366867)) (leaf 40133315338247)) (.fork (leaf 665) (leaf 1247918824308831417896466317432))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 16084238292916330507)) (leaf 4440531)) (.fork (leaf 58203051) (leaf 4211015))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 1109271653573455062323789299776)) (leaf 123709890928845)) (.fork (leaf 4210975) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 123705863954585)) (leaf 130304007577645)) (.fork (leaf 641) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 18143082831881) (leaf 1158785629363652716749034913876)) (leaf 35737416605713)) (.fork (leaf 114912858284177) (leaf 136905775440055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4424137)) (leaf 44533509398537)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 123709085573321)) (leaf 4538755))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 130306155323469)) (leaf 114912858317001)) (.fork (leaf 1158785629363652716749034520660) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 139105067032699)) (leaf 4538785)) (.fork (leaf 137997233119323) (leaf 137997098901611))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 62125695688749)) (leaf 4473301)) (.fork (leaf 4432411) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 123709085573325)) (leaf 4210987)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4555257)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 40134926082057)) (leaf 841863303177095435342177665044)) (.fork (leaf 655) (leaf 16512123694669062235)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 66528037642341)) (leaf 46843117578)) (.fork (leaf 136905775308983) (leaf 135804653068439))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 47380054034)) (leaf 24740957888517)) (.fork (leaf 132507057627309) (leaf 48933703852041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 24, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 1158785629216065251710269030484)) (leaf 53778831)) (.fork (.fork (leaf 4473237) (leaf 585)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 58219437)) (leaf 473443525411)) (.fork (leaf 16516663028424859803) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 136904835670185)) (leaf 1138976170883411369896697167948)) (.fork (leaf 53008689) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 122) (leaf 643)) (leaf 16476099295160590435)) (.fork (leaf 52883652708) (leaf 128108474425541))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 57809787)) (leaf 52822711)) (.fork (leaf 55528894341157) (leaf 4555265))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 1049843277800703140339202981928)) (leaf 70926889394241)) (.fork (leaf 4424105) (leaf 4456855)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 4243741)) (leaf 110512261111943)) (.fork (leaf 53332555767837) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4440533) (leaf 66528305913909)) (leaf 476799378221)) (.fork (leaf 4522421) (leaf 53689057392))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 68725987057749)) (leaf 141304358772929)) (.fork (.fork (leaf 67626206978075) (leaf 124801751212099)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 460020114175) (leaf 42334217674757)) (leaf 461765157637)) (.fork (leaf 448207512287) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4473337)) (leaf 443509318355)) (.fork (leaf 54430859288579) (leaf 4358465))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 57219891)) (leaf 4456865)) (.fork (leaf 138003407855771) (leaf 51132995575837))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 138004750229731)) (leaf 464718308107)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 4456849)) (leaf 15935667331822084195))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 69826975031351)) (leaf 137996964552795)) (.fork (leaf 16079734143533146123) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 1257824460501553204927940493436)) (leaf 16480616639220310139)) (.fork (leaf 45636067449) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 4227337) (leaf 120406926254107)) (leaf 4309293)) (.fork (leaf 123709622493385) (leaf 26941189365801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 33, 113] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 137997233135739)) (leaf 457066963705)) (.fork (.fork (leaf 72022507954179) (leaf 53975463)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 2163392811492445440261135065858036871672676356)) (leaf 653)) (.fork (leaf 57416523) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 57072417)) (leaf 639)) (.fork (leaf 99516339658901) (leaf 4243789))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 123710025113807)) (leaf 4358451)) (.fork (leaf 473846227747) (leaf 140204578791547))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 101717107974297)) (leaf 4342025)) (.fork (leaf 457201197817) (leaf 53746059))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4358443)) (leaf 911196409186092209084383756336)) (.fork (leaf 123709085196433) (leaf 122609976631495)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 67626072694811)) (leaf 51944013910)) (.fork (leaf 4588017) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 633)) (leaf 56351433)) (.fork (leaf 940910596906454227163330347068) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 56695539)) (leaf 4407759)) (.fork (.fork (leaf 56548065) (leaf 85218258296859)) (leaf 54431396159491))) (.fork (.fork (.fork (leaf 4424189) (leaf 141304224686305)) (leaf 58383297)) (.fork (leaf 128108608643271) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 85222151577731)) (leaf 4440573)) (.fork (leaf 44) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 53926305) (leaf 1208304440598833875863278780520)) (leaf 31339772813337)) (.fork (leaf 16079778123998781467) (leaf 4243755))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 7147429601283)) (leaf 1247920940039705215139034103928)) (.fork (leaf 70927023349823) (leaf 475322802985))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 4407755)) (leaf 4325755)) (.fork (leaf 1030033819615609698666218127392) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 66524279136309)) (leaf 4276521)) (.fork (leaf 693292364427837485998026178580) (leaf 55990941))) (.fork (.fork (.fork (leaf 57056031) (leaf 137997098901595)) (leaf 435857973953)) (.fork (leaf 124802288083011) (leaf 679))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [57, 33, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 4440541)) (leaf 123705863938193)) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 4292895)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 15971647750865510403)) (leaf 52231030431771)) (.fork (leaf 57727649128457) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 35738356146207)) (leaf 106114751766673)) (.fork (leaf 57105189) (leaf 56498907))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 138005287166179)) (leaf 46440415236)) (.fork (leaf 635) (leaf 4972590))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 708149458509379421723259224078)) (leaf 57088803)) (.fork (leaf 57662313) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 4325659) (leaf 97318389293101)) (leaf 132506789159081)) (.fork (leaf 140204713140347) (leaf 1183547452611514839356069363806)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 4538849)) (leaf 822024830477183337389646970892)) (.fork (leaf 4374813) (leaf 4456897))) (.fork (.fork (.fork (leaf 118208171532423) (leaf 99517815234611)) (leaf 136904835915977)) (.fork (leaf 434515632827) (leaf 42951385169))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [24, 4, 52] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555249)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 31339772813353) (leaf 1129071441495734758279226654792)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 72019286745091)) (leaf 141304224555201)) (.fork (leaf 120406926319643) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 881482221023039860632889884708)) (leaf 56171187)) (.fork (leaf 34636696870935) (leaf 102814740209691))) (.fork (.fork (.fork (leaf 56367819) (leaf 5021876)) (leaf 26939175854089)) (.fork (leaf 4473315) (leaf 4538829))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 67627683438643)) (leaf 68725718556749)) (.fork (.fork (leaf 92918464454791) (leaf 47832447000599)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 4571575)) (leaf 1109271653573455062324326301760)) (.fork (leaf 11545476112387) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 62127843434573)) (leaf 99509896388659)) (.fork (leaf 4407767) (leaf 133))) (.fork (.fork (.fork (leaf 4391269) (leaf 22541666164741)) (leaf 54680061)) (.fork (leaf 437603017411) (leaf 53328528793617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4292929)) (leaf 58186665)) (.fork (.fork (leaf 7194383321030331514884) (leaf 106115288703129)) (leaf 172))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 16084304263614980227)) (leaf 85214231765019)) (.fork (leaf 110511187435657) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 109411541508227)) (leaf 69827243532351)) (.fork (leaf 95115071037453) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4571523) (leaf 106115557138605)) (leaf 470758843163)) (.fork (leaf 871577492225609516479488393248) (leaf 4211027))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 85214097530899)) (leaf 140204578857083)) (.fork (leaf 44535388905489) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 56875785)) (leaf 599)) (.fork (leaf 101716972740661) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4489713)) (leaf 72022507970563)) (.fork (leaf 53823291506) (leaf 44025258081))) (.fork (.fork (.fork (leaf 15940131898786537499) (leaf 34637770743847)) (leaf 141304224751809)) (.fork (leaf 54532587) (leaf 1143923699357457876775989264462))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4342045)) (leaf 16516627844052246619)) (.fork (.fork (leaf 107211712913411) (leaf 54499815)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 53221707)) (leaf 445254361817)) (.fork (leaf 58384693) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 26)) (leaf 136905775440087)) (.fork (leaf 4292907) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 141304358904033)) (leaf 34637770743823)) (.fork (leaf 48934106505241) (leaf 4505987))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 985452865374135659451705769998)) (leaf 54876693)) (.fork (.fork (leaf 4473321) (leaf 841863304062557166928214392852)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 123708011454617)) (leaf 250)) (.fork (leaf 136901614297269) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 127007486189767)) (leaf 133605897429091)) (.fork (leaf 1143928535577249675705230868558) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 4309347)) (leaf 55433817)) (.fork (leaf 69826572574767) (leaf 62129722662957))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 95118829920301)) (leaf 645)) (.fork (.fork (leaf 4473317) (leaf 44535120011273)) (leaf 5021748))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 53331750395921)) (leaf 134705544077493)) (.fork (leaf 76425118900227) (leaf 138004481400955)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 70926621089889)) (leaf 439079592649)) (.fork (leaf 4972718) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 58384741) (leaf 4260167)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4424149) (leaf 50467438656))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018271867) (leaf 1238016210762704572061983604852)) (leaf 139103322218701)) (.fork (leaf 53795217) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 1247920940039705221737177874552)) (leaf 53332287332425)) (.fork (leaf 4497955) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 4309257) (leaf 107212249784323)) (leaf 629)) (.fork (leaf 132503030833297) (leaf 39192829977))) (.fork (.fork (.fork (leaf 4424097) (leaf 112713163448397)) (leaf 62128917192781)) (.fork (leaf 24740152582149) (leaf 66527500738633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 132504104607917)) (leaf 66526426767385)) (.fork (.fork (leaf 22541129293831) (leaf 4260113)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 454113813233)) (leaf 4473241)) (.fork (leaf 129207986053219) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 451026428647)) (leaf 69823350956063)) (.fork (leaf 48051224604) (leaf 47245819920))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 88521357615247)) (leaf 140204444672231)) (.fork (leaf 4276533) (leaf 22541666230281))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 16223858129850556443)) (leaf 4587977)) (.fork (.fork (leaf 469013799703) (leaf 4407779)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4292893) (leaf 30239724216359)) (leaf 95111044505643)) (.fork (leaf 85214097530891) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4489645)) (leaf 136904835801289)) (.fork (leaf 138001260109979) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 55220799) (leaf 4506057)) (leaf 97318390243373)) (.fork (leaf 57449295) (leaf 48933972287513))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 132506252353741)) (leaf 136905372803303)) (.fork (.fork (leaf 58384665) (leaf 980510172086854270676569718796)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 673482905652448238364382052364)) (leaf 101717107974313)) (.fork (leaf 1228113899115946189564484649072) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 112705378295821)) (leaf 1084509830362490931464203714614)) (.fork (leaf 50601672770) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 443777786579)) (leaf 1267728283084220674327277207680)) (.fork (leaf 141302345244833) (leaf 4243797))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4260111)) (leaf 55253571)) (.fork (leaf 132506789404841) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 42145980485) (leaf 55040553)) (leaf 112713566560333)) (.fork (leaf 48856629288) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 97318390276241)) (leaf 121510330736837)) (.fork (leaf 439213826761) (leaf 4260175))) (.fork (.fork (.fork (leaf 44964896879) (leaf 118207768879239)) (leaf 123709622067353)) (.fork (leaf 4227373) (leaf 4571565))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 102814740275227)) (leaf 54303183)) (.fork (.fork (leaf 130307497500845) (leaf 70926889590881)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 4506029) (leaf 469148033815)) (leaf 4407799)) (.fork (leaf 52212482138) (leaf 4276531)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 4588003)) (leaf 4555181)) (.fork (leaf 58384725) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 4407775) (leaf 68726792429613)) (leaf 5218380)) (.fork (leaf 85214231748619) (leaf 54893079))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 478275953455)) (leaf 48934106603603)) (.fork (leaf 42686259806) (leaf 681))) (.fork (.fork (.fork (leaf 54696447) (leaf 4563499)) (leaf 1153833264669796396540917596242)) (.fork (leaf 4211023) (leaf 124801751228515)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 5218508)) (leaf 448073278175)) (.fork (leaf 4489725) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 132506252353737)) (leaf 110510650499207)) (.fork (leaf 4309265) (leaf 138001528610971))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 42280214599)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 4571573) (leaf 109410601984131)) (leaf 4227441))) (.fork (.fork (.fork (leaf 4506097) (leaf 70927023808609)) (leaf 4596271)) (.fork (leaf 1188499817268455153417153937504) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 45099130993)) (leaf 40134925950983)) (.fork (leaf 4571549) (leaf 4571545))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 4440525)) (leaf 125909315919971)) (.fork (leaf 4391263) (leaf 69825498701903))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 78624276406403)) (leaf 4522397)) (.fork (leaf 106113677861009) (leaf 4440451))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 138005018534011)) (leaf 15935627749403353115)) (.fork (leaf 4555177) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 46574649350)) (leaf 67627683438675)) (.fork (leaf 4432411) (leaf 466194883345))) (.fork (.fork (.fork (leaf 807196751205662003570263212038) (leaf 141303419248833)) (leaf 15976151900248694787)) (.fork (leaf 767577834835439090877182820374) (leaf 1084492905179650891422031331382))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 57596769)) (leaf 468879565591)) (.fork (.fork (leaf 88521357598865) (leaf 87421711769627)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 114912724066501)) (leaf 16228362279233740827)) (.fork (leaf 29138736029701) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 133605898084451)) (leaf 4260193)) (.fork (leaf 99515801968661) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 54352341) (leaf 35736342732825)) (leaf 671)) (.fork (leaf 101716973494325) (leaf 139104933028021))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 469416502039)) (leaf 99509627953173)) (.fork (.fork (leaf 53330676293661) (leaf 49259331630)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 141304358772959)) (leaf 990414901474535384244131266576)) (.fork (leaf 747768376060085868192602570766) (leaf 1178595087880760525202285363292)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 57990033)) (leaf 955748349207967563039883952259)) (.fork (leaf 15940171481205268579) (leaf 54483429))) (.fork (.fork (.fork (leaf 4506083) (leaf 4465183)) (leaf 58384669)) (.fork (leaf 68727329169461) (leaf 112706183602245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(incC true 25 50 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(incC true 25 50 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16084282273381965851) (leaf 54712833)) (leaf 62129453998121)) (.fork (.fork (leaf 4489697) (leaf 657)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4424089)) (leaf 88520954929301)) (.fork (leaf 121509793800269) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 35736342749209)) (leaf 62129454227497)) (.fork (leaf 70926889607261) (leaf 53401953))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 46173003905)) (leaf 106114751766697)) (.fork (leaf 35738356211759) (leaf 58384719))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 132506789388489)) (leaf 70926889607285)) (.fork (leaf 4334095) (leaf 55777923))) (.fork (.fork (.fork (leaf 51809779796) (leaf 133606435217507)) (leaf 91819355463811)) (.fork (leaf 56908557) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 57482067)) (leaf 1158785629363639204299945443412)) (.fork (leaf 31339638497305) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 70927023824991)) (leaf 812149115899509319876720771140)) (.fork (leaf 72019286728707) (leaf 4571553))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(monoC true 26 10 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 16476112489837125755)) (leaf 139100905971885)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 7129)) (leaf 56859399))) (.fork (.fork (.fork (leaf 4522401) (leaf 67627817787491)) (leaf 931005867666333555936184696888)) (.fork (leaf 48929945346057) (leaf 13745036271623)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4358523)) (leaf 58006419)) (.fork (leaf 1247920940039705221736103870584) (leaf 58384695))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 4473303)) (leaf 135805190037671)) (.fork (leaf 1163737994057491022556762914902) (leaf 47782756376))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4456951)) (leaf 132505178546321)) (.fork (.fork (leaf 461496689413) (leaf 4473257)) (leaf 138001260044443))) (.fork (.fork (.fork (leaf 4227393) (leaf 577)) (leaf 139105067163771)) (.fork (leaf 112711552868493) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 53286355050)) (leaf 4260161)) (.fork (leaf 58022805) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 125909316690019)) (leaf 41877512257)) (.fork (leaf 86322065793051) (leaf 1208304440340565946931072008296))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(limitC h true)⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 4391293)) (leaf 29140078370853)) (.fork (.fork (leaf 453979579121) (leaf 4227381)) (leaf 53002939))) (.fork (.fork (.fork (leaf 53598585) (leaf 4366867)) (leaf 653673446877058986333161201670)) (.fork (leaf 138004481728715) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 56154801)) (leaf 4530727)) (.fork (leaf 53330676293663) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4571561) (leaf 66524279119897)) (leaf 139104127393965)) (.fork (leaf 131407143526567) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 39058595863)) (leaf 35736342749201)) (.fork (leaf 4587981) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 57285435) (leaf 58384737)) (leaf 85218258313243)) (.fork (leaf 58384761) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4211019)) (leaf 436126442177)) (.fork (leaf 4522497) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 4587973) (leaf 1228113899115955198962762645616)) (leaf 141304358985919)) (.fork (leaf 69825364418591) (leaf 455858856691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 123709622395033)) (leaf 35737416605737)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 1105924)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 673) (leaf 625)) (leaf 4358463)) (.fork (leaf 123709085556881) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 1049828770395719859609753681960)) (leaf 1143928535060736335292688089166)) (.fork (leaf 127008828317795) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 476933612333) (leaf 12644987756547)) (leaf 473980461859)) (.fork (leaf 91818818592899) (leaf 38521659407))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4522393)) (leaf 46732801122309)) (.fork (.fork (leaf 141304224751841) (leaf 95115071037483)) (leaf 57730333745161))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 827006209981051255601953849414)) (leaf 4456953)) (.fork (leaf 132506789388457) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 61027123585067)) (leaf 120407194820635)) (.fork (leaf 113809185431687) (leaf 478410187567))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 464584073995)) (leaf 4268551)) (.fork (leaf 80823433846787) (leaf 70926084087873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 58384687)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 4292909) (leaf 1030033818471898054197563752480)) (leaf 4424117))) (.fork (.fork (.fork (leaf 42817151055) (leaf 985462537371051437238592258062)) (leaf 111610833232003)) (.fork (leaf 4227417) (leaf 4505999)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 66526963769429)) (leaf 35737953542169)) (.fork (leaf 1079557465668652625655670014100) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 58039191)) (leaf 136903762026697)) (.fork (leaf 1059748007188411278803332268172) (leaf 70926889607277))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 43891023967)) (leaf 134702322458677)) (.fork (leaf 4522423) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 137996964618331)) (leaf 112707257376845)) (.fork (leaf 55073325) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 1267728283084220674327277469824)) (leaf 87421443301511)) (.fork (leaf 57613155) (leaf 57826173))) (.fork (.fork (.fork (leaf 131406606491791) (leaf 110512261243017)) (leaf 124801348558915)) (.fork (leaf 1119166712108040132263515553860) (leaf 945862961526514563876414799934))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 29139004497941)) (leaf 53331750395977)) (.fork (.fork (leaf 4374801) (leaf 136904835899561)) (leaf 4309291))) (.fork (.fork (.fork (leaf 4538837) (leaf 62126769446957)) (leaf 66526426882133)) (.fork (leaf 95117218521101) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 55237185)) (leaf 61026049810447)) (.fork (leaf 4276565) (leaf 4440517))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 1010224360840251973481320742936)) (leaf 53582199)) (.fork (leaf 136905372803273) (leaf 132506252353681))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 48934106603545)) (leaf 58384717)) (.fork (leaf 141302345474209) (leaf 4522493))) (.fork (.fork (.fork (leaf 58384681) (leaf 70926084202601)) (leaf 4596271)) (.fork (leaf 473577759523) (leaf 113810124955783)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 438945358537)) (leaf 114912724066449)) (.fork (leaf 127007083520135) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 836910939368709853920291733522)) (leaf 122606218076311)) (.fork (leaf 80814775779332) (leaf 34638307647519))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 92919001391241)) (leaf 57645927)) (.fork (.fork (leaf 623) (leaf 112705378295877)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 470893077275) (leaf 136904835915945)) (leaf 56892171)) (.fork (leaf 132505178595533) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 443375084243)) (leaf 53332555767885)) (.fork (leaf 141304358969569) (leaf 4227345))) (.fork (.fork (.fork (leaf 4292987) (leaf 123705863938201)) (leaf 792339655980340863884071403552)) (.fork (leaf 35737953558581) (leaf 123709890863261))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 466060649233)) (leaf 123710025179351)) (.fork (leaf 575) (leaf 4473289))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 125908377215173)) (leaf 119309428007063)) (.fork (leaf 4555201) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 447939044063)) (leaf 141303419347153)) (.fork (leaf 4456905) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 55614063) (leaf 119311441666201)) (leaf 55827081)) (.fork (leaf 35736342732817) (leaf 66524816023605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2104122898518b2316c52e8a6318ad316e62d82b50e962104192824513aa020c5a584d498b703ec23a88a5183a296c47d8b45168e13544ea8637064a1d2a62cca5f14ca315e5078c1d11f631563e088a498a72af44ec4c5185ae0eb421f4c4f8a021f22626cc1f142e308c626844d05ae0d9c132818f187e1b3c09f8c3104fa163c1714c4596f22dfc6224c47886a227c2a4845316f22dfc0ad806b0be21f846234c4d8d0a14fc624803b04fa04fc2d18c3f087e0d9c1d6844d18970b8c609831a989322b42f0891b0f9230f2623ca2d006a181c622c61b152a0a2a621ca6114ce283c60e88fb00c622943e08c4187fa135261fc17708fa18fc2808c3d876a2f1c0fc4c3b848e019261cc983186930de3198c358eba1062619cc33152a2a741458b7513a930ce30d8b7316f60a2c54b89d49863300c6058c2f88522c7c3b84c2d96422c9c615c42918021dc2614cc2917aa300c46b8b23085130a61718af91642235c6028428984f30941718bd103f1309657c81f9179e235a611c9af184324d460fca170681307636185bc983717dc2a94c198aa61ccc0da4c178aa60fa40da4c158aa601cc0da4c138aa625ec0da4c118aa618940da4c0f8aa60a840da4c0d8aa61eb40da4c0b8aa6118c0da4c098aa603a40da4c078aa622540da4c058aa6155c0da4c038aa606e40da4c018aa60df40da4bff8aa602f43d44bfd8aa626f43d44bfb8aa619bc3d44bf98b6e188a5fbc21b0c452fd61ea862297e728143114bf18f520cdc2a94bef8f5221342a94bed8f5214242a94beb8b2e1ea25f4c3b70f512f9e02287a897cb27a43d44be3863a1ea25f0c8390f512f7e3da87a897bb03bc3d44bdb8e021ea25ecc7a9110e11825ebc7a9035a11825eac7a912ce11825e9c7a9051e11825e8c7a90f3211825e7c7a908a211825e6c7a913ae11825e5c7a90d1e11825e4c7a9061611825e3c7a9104a11825e2c55303a603925e1c553071a03925e0c553003203925dfc553147203925dec7a90f620de25ddc7a908d20de25dcc7a901da0de25dbc7a911320de25dac9a30c452ece07286570aa52ec607282cb0aa52ebe07287db0aa52eb607284850aa52eae17986229753202c3114ba7897a188a5d2c1430c452e8e47586229743169c3114b9f875e188a5cec623007e0a725cdc62310660a725ccc62309ca0a725cbc62302c20a725cac6230b960a725c9c5df01c92e4620280e4971f262c0724b8d8c7a03925c5c0e501a2224a5c4c0e5139a224a5c3c0e50d06224a5c2c0e50606224a5c1c0e51036224a5c0c0e5099e224a5bfc0e5029e224a5bec0e511f2224a5bdc0e50b72224a5bcc0e50e4a224a5bbc0e507ae224a5bac0e500be224a5b9c0e5140e224a5b8c0e50f6e0de25b7c0e501e20de25b6c0e5113a0de25b5c6e70c452da61ab862296cf0de429780e496cb0de44a480e496c70de430280e496c303e41bc4b5f91460de25aec56706f12d6e0ea837896b30e3c1bc4b5780360de25aaca3b06f12d4e37b837896a321ec1bc4b4f86f223cc0004b4d86f2084c0004b4b86f20f3c0004b4986f201640004b4786f21adc0004b4586f20ccc0004b43894606d25a0c12103692cfe4f381b4967b1a740da4b3b854e06d259cc7af03692cde23381b4966b06d45288552966706d4383855296630dc40da4b2f836a15342a94b2d836a25bc2a94b2b836a0a542a94b29836a1e842a94b27836a11642a94b25836a27742a94b23836a1a542a94b21836a0c442a94b1f836a20b42a94b1d836a210c2304b1b836a13ec2304b19836a245c2304b1788220a7258ac09505392c4e4cd829c9623192c14e4b0f858a0a72586c7d305392c2e230848103692c26230810903692c1e230857903692c1614484609607118426987a8960311842dd87a895ff08842304afd88c20f743d44afb88c228343d44af988c21b043d44af788c217bc3d44af588c209643d44af388c21d6c3d44af1836a05144494aef836a23b44494aed836a16a44494aeb836a08344494ae988c218740004ae788c20a340004ae594520a72571c17b05392b8648f829c95bf179414e4add84a20a7256dc75305392b66207829c95af265414e4ad58c8e0a72569c2c105392b463e6829c959f0a7403a8622959b0a744be86229597189c14e4ac9853a0a8c3114ac7853a15643114ac5853a06ec3114ac3853a001c3114ac1853a293c3114abf853a152c3114abd853a036c3114abb886e0a7255cc53d11252ade0d28892956b0a0c4494ab38196224a558c9c911252abe33e8892955b28044494aab9126024c0724aa9912626640724aa78c92224a552c8930fa20392551c893020e0392550c8930aee039254fc8930736039254ec893004a039254dc893143a039254cc8930696039254bc89310c6039254ac8930a460392549c89309a20002548c89302a60002547c29d063e188a546c16905392a2e486829c9513175414e4a8784720a72542c73f05392a0e1f9829c95030004316889294ff10240004a7d8116000253dc98f000129e6320800094ef1b440004a7586860002539c85d000129c6000849906f129be00088c906f129b6000803d06f129ae000869906f129a6000883106f1299e00084e306f12996000890306f1298e00085c906f12986000822d06f1297e00083e706f12976000807106f1296e000897906f1) (q (ReplayFast.packedGroup 6 0x1a9c1e1859f13721dfc3748c329b3b1a4c0d74d9b8566366646d8c349b2f2d245a68c609b2b256c0e44d93919a14ec0544d9186e6295a6c7c7ed137536361ca841c9b17256c1bf4d898a7615826c3c693100136163de8c349b070bfc6c0c7ed03e935fe0fa87ed0a9d35f633f8d7b86e600426bcc385096e002a633cb4f169a27545348a9d18b2135463383fd1866244c3748d730d4d35de6b883f115f635d6023873d113e1524229815b00d617c41dc82ab16922d345a78c6103520914168835916f22dfc635828b0efe319c2cf8a9d13e22752635ca95152e186c4ea86e918d535ce4dc859e9ae3072c4b580d90b86284c3b08d71188a355424681a89ae3315c298848d035135ae4ea8c611adf27c41224c5d835222fc0ce8c5c9897312c6b787a9043211826b7cd6f0aa613340da4d6f88c219340da4c4b989635bc23082c7036935be2a988170369312e3d485b508c131de63b8c4b1ace10fc1048c771ad2355c0ff80af10d222dc3ac8a09103a258c6b788d717922f3c5eb8c1706362c946af8c710a7e1a141ec85ed09061b743bb812905562bdc6b54c4b98962f5460b82e3165a0c6a625c8d715f22cbc6254d6f83fe02bc43488b70eb2282440e896315e62bec5918b2f0636301c21485f5092e28c44e083cb189214fc34283d90bda120c36e877702520aac6b6cbcd17a635ae1da81f9123604026b4cd69181a305c3b88b2b063535a646b8b29165e1dc4607831a9acf359c377849715f22ca463c82d7075a30a417185f5181635826b3c8d717aa30146068d671aae1dc458f8b271ac9359e377849704ca17d416b83ad1851359621482e3183e358e16b83ac9ac3355c3b84c7783fe02bc43488b70eb228244e7853f18ee235c5798afb187e0d9c22683d90bda120c36e877702520aac627cbcd17a6313a63bc1ff015e21a445b87591412273c29f8bcf17ae31dc5e78bc915ee313a63bc2ab02521ddc36e84830bda0f64226836718ee11f26afc26505ae0eb421f83cb0b46270446b8a31180a357624b8d5b8bea10a26acc1ff015e21a445b87591412273c29f85e118de11f41b3844d07b217b424186dd0eee04a41558af71891355e50b86ce983f307c0c74c219842029a6aac87118b9315e05c8c5698b7237c62d4d538d8624b261ac25b1869354605089a69a9f196c1664d4d8fba12226a5c10f117535262c381ea9a8f0e940184d45944e1b8a6a1c35510dd350629681989a7f25143014d3d84e21dea69dc433016934e64da86689a6f0b943fe4d35895a04ba699c3bd009134c64f686a29a5f0c8441d4d2d89e605aa695c90f0bad34a611f87429a4f0fe40404d2581ee2282691c56303a134861c480149a3f28d43794d1d86c221da68dc9570c21346613f878e9a2f11140624d158a6630e2689c19f187134464a88c389a1f182461c4d0d84f230e2685c7871871342636187369a0f1b0c1f74d059872105c3114d03987202743114bb5976a30e2680c585187133fe0f38c3899fb0e8461c4cfb805a30e267cca23187133de36f8c3899eb0d4c61c4cf390da30e2678c52b187133be0ca8c3899db0abc61c4ceb98721ee461b4ce9987211bc61b4ce7987203d461b4ce59872073c61b4ce398720e1c61b4ce19872004c61b4cdf98721da43114cdd987210843114cdb8d8601f266cc62b1871335e1568c3899ab1b0c5154cd38d86131c1bc4cd18e2230da667c3c7186d33360278c36999727d461b4cc98d5630da663c329186d331661b803305392b965728c36998730dc372829c998326dc61b4cbf8cd630da65ec2e7186d32ee3ff8c36997312bc61b4cb7826230da65ac8dd186d32ce2ce8c369963080c61b4caf877e30da656cc390dea30da655cc3906c630da654c879186d329e61b85391871329661b86131871328e61b87911871328661c8447186d327e61b80c71871327661b86771871326e61b84c31871326661b89fd1871325e61b82750539325661b878105392aee55d8c36992730dc1438c389923113c61b4c8f81aa30da646c9d1186d322e3438c3699130c1c61b4c87903e30da642c9b50cd2037a641c6670a5216043ac8257116e059c43488f1190310b403c4c7f988e04da63ec8d90fee1ddc15586dd15ee120c62683d90bd931e660f8a1704ca1b3c0c78b23165230aa634c3730a15308e6118c1f142e00ec2c782d705c609940c786cf185930ee3e78c3715ca2b8461d4c6786b22d3c5a68b4918ce1dfc4ea859f14d231643538c6909a931ee6118bd917ae2f4c5e68c7b0d0a14fc6378bd917a62f342d1843f18f2307c50b8c2317b22f4c132818f18da1b3c18d8c2d089a0b8c1b3858f08fa09f409f8c7698f30b5c01d83ad04fa0b8c09f8c7898f7235c5798af9165e0ed40fc82e30636163c226827d06ce239c423863e98f32bd4627c3b5189e07e263bc50103f131be4568bd318dd31d6138877b17722ef44584c73849607e2638c8ad18df246c0fc4c6d983e285c5958b2504ca063c3678c2a98d726e42cf89f098d3244c1fe4a7d94fa08a2633cc5706b202e43bf86e90b3e186c4f88b7d048a3182632c5e10b4610fc57a803b075a09f4171813f17a214040fc4c6392ae18441484c61930a318452d8a5d11f61354041847498c3307445280fb0f82020c47d8a6309a9317e60f8a1704ca063c3678c3098bb19b462bc20518b7) (ReplayFast.packedGroup 6 0x13b424181670dba09b403c82a9120207e42528e51102a0bfc17d89c712ba26ec3ca88009cd72b9455485b107d6379a72bcd5f05c6300c72b8de29cd3357c1718c271806395e2d18e570851399e3c487f49ccb03fc3fa4e638a1a059a730c2d10dd138066098e0105c538ae28684829c5f17b424186dd0eee23645858ac114c2296c71787f500ba38f40fd8aff1a7a38aa5c4ccdf1a2a219c6f94b85815e21a445b8759141220745c08b8517122f045e18c07181e305c214877111ae355c2fa84970dde10fc2d18c490a7e21fc342804307b217b44948e0f0906059c1d981f50dba0bec4e3826d102206042c6872d00f224040338a11075600e466c809716be334a72fc6dd1c2d36ce44f854908a6056c0358dbb18b636cc3cb4e5d8502272a72dcbc3180e303c60b8e5308521dc446b8c491cb3355c2d18e578bea10fc24b86ee9c57308c5608deb1a8e38ac0d44e559a7a38aa728c0af10d222dc3ac8a09139e0d9c37d844d00860f642f689290906059c36e826d1ca1394e0578869116e1d64504881d0a7e21fc342804307b217b44948e0f0906059c0fa86dd138e09b417f8e5180f20aa47214e4f8e2a1d42726c43f0b45392e6a3842b1c93220c66480ac9c4738dc415815d008601e4010826d089a388a6d9cc411b660daa620ccdd188138f669a805d1c7a03fa6f8cc230c1a37c2723cbf51a9602bc43488b71252059c2f684830dba09b403c82a91406205417f867f05f6271c2248a4b03ea238c707805317fe2fbc5ed4e4580d617c2721c901042d39060ad8e3f80d624c261bcd27186d38f659f894e9c77273c5044c39977a2ee45db86670a52160404c86bd153614fc5c5831b060a273c43f8a0900861d6412b88b702ce21a4705842d03ea01e44e389011c59386629f868507b217b424186dd177a2ee45db80af1c1e09b443481f500f222dc4e3875905fe282410b881d1202386261bc3fb0e8a30dc0a38c389c73290471bc2bd1c6b05dc6b3cd6704fa308e01d8c2318be0b5a719ccaf0b7d38ae13e8d6716162b04715847d0bc214040fc8bcf11ae31942d182d71842183460f87f5085237ac07f8d0517f238c646a8d5110c202b468588cd093a271c2a780e119f633fc68087b306d61e5c2788e0518b538be2f684830dba02bc707826d10d207d403c88b7138e057449482ff02ce0aa410b4e2d85fe085a622c46b06de1e6c41383e3030e26ac5168c449c5702bc43488b70eb228244e783670df6113402183d90bda120c36e826d00f2240402d881505fe0bec4e380eb03ea37ec707c0af10d2383c45b4e298bda04a42418e278dba1dda622c4350c0e00d46224e2598ca11f270ec0af10d222dc3ac8a09139e0d9c37d844d00860f642f689290906059c36e8e1c9c471b741ec8e218bda120a70fc8690a7e22dc342875907b228242f68929103a120c0b3887f0dba010c70ec26d079a01e270dcc711c3321fc0214e1784da01e270ac3ad184202b2709c9cf0df6010a708c95b1005383e2f689290906059c36e8e0b04da0aa403c4e0d8a761aea705c9e519d61a6a704c79b104d381e1b58e05937211ac1b7879b104e0f8c28982d106b21ba43bf8c449c07114c0ad806a9c03301c60b842918a3235c60f8c510b4537fe0ad806b1b6537f65e88c1318be0c6c16b89cf007614fc3068df118e137ee5b88bbd17862ffc0de4df98202258a6fbc76101b2170c5094df58f9214fa6b3c209027e359c21f4df380f6280c6ed873a9be30f2c2d18d670f11372654a81cb12d603645bf85c30c36284c6aa8761091937be5818c230c1a2bd440e89631bde20744b181dd1606308c3068af5049637246b38de10f1237b26f7cc2503f237245e3875102020ed26f6c1010796246a6e4c5a30e2a31243c4853f0dde273c24b831b180e303c6e44deb9a9611e26f4c8db0b362b9455488f50e6a379e10a898915953176363841b18b9379650788fa984f378c6b3843f0412309c17185010f9237826f1cbd51896235a6f0caf515f20ed45e488d69bbf22dc4344ddd8a7606da6c1cd831405376e3f682fe9bb30dcc4714dd7896e04ea6eaccab196e0dac66e888e9b3b2da46ce4dd39a8e32540c9826b127e01e43fa80ad0dfe2c3466488829ba333740d84dcf83620daa6e6cbd303f1372e6048c111b9310a43b88d570be935ae3a08159023d311e6238a5f1b76167c5c18b871ad5371e59983ec9b871a1429f88ad0ea21c544e08a31092e370c3b88d571abe17d42f0842908fa301c1b3844d063537164548ac70571370e6008c0f08520c6c60f844d05ae0d9c1d6847d087e168c2f04dc188d61c140e24dbf80a61fd25a9c55116a60a62619cae5191a271410a4c479b76167c6238137113e1524229815b00d617c41688c331226283c5c18b8718b235aa6decd6f13a936ee44f854908a6056c03585f105a20d644dc877f0dd231126dccb4509a936de2cf877f051536d62988d5518ae31126d9c931091a14c46aa8c57188935ee6bd8a569b5f330c64a8b0b160e2a0c6d74db19a760aa44788cd902c536561bd8d95035d36be56f8aca9b5b271c37e86189b5736444714da992b61e0a6d3ccdf1a2e0bc4338836b00f22e8467b80290c52369614c807b0e161fb439d4da381660e541ba4da186fe056447e4c4199fa223a62cca69188231626cfccc3056e1f3c1f04c3386b2))) (q (q (ReplayFast.packedGroup 6 0x208457f4be3856630d446d8ae515522a6c0f285830ce229d45398d17192a2f8c5798af91ca52f8e0578869116e1d6450482b3186a236c54d81e50b0629d45398c9517c6291c1598c3511b62b945548a9503ca22e42c1880905e219c468d8d1914ea29cc68b8c9514ba296c55e89d908aa1e74149861f05b226c421282670b6228dc31d886b13661bac31086890aba0854619842f1a82183c4b08eb115ea2c6458e8b27195232ac70c8d6715ea312461285010f922c9c6f085a3087e1bbc6e58496984b2c9c61285a3087e1bbc6e584969d630acc61a88db1536298452f8c8516623ac46f88e01063638bc54d8e0106360acc61a88db1caa06a471c8285043a060c164802b0bfe1fdc6f88eaf1d4e359c0578869116e1d6450489cf0df611f428081f9179e235c63282d7183e30242144ea797ea010c6b38ea708fa14040fc8bcf11ae319416b8c1f181210a2753ceb30852307c16b8c1505c60eb421f85a31832235a757cc2314c2296c7574e5594c22bfa717c2ab17722ef463d83d91c5d3ac65308eb10352308c2f0847d06ce034c10e8183059200ac2ff87f7015e21a445b875914122a6c5308a5b1caa14fc45687c90ea23a9c5f68bf917ee2fd446b8429076a31c438a8c1f17a20b5c17183ad17161e24757831a9d4f02bc43488b70eb2282472a853f115a246c3a885e108fa1bec0218c6f1d4e07e45e78ead18462f4417185e108fa0d9c069821d03060b2401585ff0fee2a6c54a8a6114b62e2c18d8d590ba611ac1b7879b061a01ac6048429183e0b5c1d687891d56352c71e4eab8fea02bc43488b70bc211f41b3844d07b224a40b385ed09061b741368079055224043b98a03102a0bfc17d89c701d607d424e8e0f1bf634f475585e108fa0d9c22683d90bda120c36e826d00f202bc43488b71252059c1548a03019a256c1bd867f0892238c5e882e3179e10a460f8b7f170e0b5c30d83ad1cda35543c48b97173612346df893117d2373a5f1cbe31bce14747408e5714ea07945398c950b062a6c5f180af10d222dc3ac8a09056630d446d8de71d02147475d8eb90636273c29f8c71179e2f4446b82e30e2a270451884971812356a75dc751115a14fc72a4e5396162c8c5948c4b1bce2b2c171851d0b9a099c26482151866394a75ccc071826305c75bc42905c6235c2fa87151d6b125c72dca3113812e166b38af5187e0d9c22683d90bda120c36e826d00f224040578869116e24a40b38c49164e2e241da87c90a0230942d1843f0dde372c24b4e19815e21a445b875914122aa454d853f1c32273c18d8b851cb5376e4668a031bb61272714c3d91c513ace0578869116e0d9c22683d91252059c2f684830dba09b403c82a912023414745891d1a26233408e849d05f6271c07582ff0e5a37ec728876d00cd3ac61558c6f1c313abe71e87f49d5b1c5446b4e559536273c5c5831a9c7b01746f58e3d1a8e34bc72a81fa9d57341448e8d1311993aa64ba8e8f00b53a9e5308afe9d4b21a42164ea386ce1bec226804307b2084449481669d4338ec74f4de795ca2aa46f34e3d9a9638f274fc1ff0ba631145308a5f1d3e16641dc873d19063a7274fc2ab16922d3c6cb8c4713aa091439e89f1008e12cc64187969d3b36ec62d87969d3730fc6248e1d1cb20c6a74cc905134a0f2270fce1f015d379e2e384e11bcd3a5e64a8a7314ea39ac16c88211a7e2b945548a7714c23a5c6b380af10d222dc3ac8a09103a258c64a8a7314ea2f8c5728aa915363a645798b071652312c61f8e7b15960b8c4fc85cd09c20bbc133835f0992231c6198e1d0636301c6078e9508513a6664a8a7314ea39ac16c882117c62b945308e99015e21a445b875914122aa454d8a7314c2173427082670a3a13241328c3305ae2bfc5c5831b1c3a273c23e853f0bc231946af8c269d332b2c58a8afe9d2f34ec3c68215029613242128267053e17345298acb19a22c1c57f4e958ee23a4e42d876a9d232c6458d80049d1f03340ac837a9d1b0c142c086bd01313a2e6828759125228240b389cf1c16344c37d85950086112448e82db119938b633385290b02026435e83050a7e21fc4e7804314121d6412b88b7021a059c43482311c1610b47164e89889a0f62743c9eb1d0b34e46fd4dff913e15242298dfe9d070dcc33f4e59964e2be46038c0f182e10a43b88e5911ad3a0640e896315ea39ec5938af91cf214fc4e7831b180e303c60b84290ee2235c73fc85b0e2a39f63b589c1118e21d273dc1dd0ea2092c0808c3c9cf330b424b86ef087e147457c8af51892357c73bc5a3184d30b628e84230bea216c6164e2d83ea01e44e38a151c592f8e5728aa9162e183c73acacb042a17343a784c89ca735047298c49079639d44e04e53815e21a445b8759141220744b181dd0a7e21fc34289cf00860f6418d85ed12522f0c6038c0f0906059c7298e0f08521dc436e81f510b609b44e3876b00f20bfc46382a912020d7c50182ef17c639ca73aca31092e30ae21185f510b630aa739c9f9049607e26f9ccdf1be539c669987229cdf38dc71a80af10d222dc3ac8a09139e008437d844d0c7e0f641da85ed1252120c0b386dd04da01e40368b8992fe2e2266ac373132d2d8e5b18cd49cdb02bc43488b70eb228244e7853f115a34d42f0891b08fa0d9c37d844d00860f6439385ed1252) (ReplayFast.packedGroup 6 0x360c2c9849f1ba607e45e788d718ca0b5c60f8c090851374e71c8e351c6e19c470f8a9b10122e2c18d8e1d08fa1784734851d112227846ab8df10c7e0a1410e80af10d222dc5728a61076a2f245e58bcd17ee235c17182ab0352168c21f83ad05ae308460f8429180234443b88dd31a2206a45308bcd05562fdc572880905e219c473181290ba62e146888d0517ee337c10880770f2e2fb462d87f51c0a24741b588cd069e197c758807a970b059c28684830dba09b403c880f098a2e126e9c043004211341ec85ed1252120c0b386dd0eee09b409480790ba623c42d78b849713298457f4d69980e35a47498428967f35143708b3f03d12e163cb80ad18b636ec702890b1b4e38626c1cabd152a346452e8a5b085e276443585cf0f3938663d9819107c1398e0c182c900561ddc4a086dd00f2120c1e68e6297c72b9455481e50b0629d45398c9517c61e3410a84c904ce17345b88a7503ca2aa45398ae517c61e3410a85c7015e21a445b875914122a6c7298b15162e3a045308a75155229cc57282150b620b644108afe96e32c1c5858aca9d5f116c4ef4e5394ea07945548a7315ca0854264826700a217342d882d911ee115454d88b90b0629dc64a8a6114ba2b2c27e8abd13b234cc3fc872297c70acc61a88db15ca2aa454d81e50b0619c453a8a731a2e32545f18af315f22c1c7294be39ace2f8c3fc80af10d222dc3ac8a09056630d446d8ae515522a6c0f288b90b0620243388d1b14ea29cc68b8c951d5e2dc457a8b19163a2c9c7408def187e171c18988911bce0d9c10a8c3319522b0424f8d41195638646248e590636273c22686fb07b2010c2f687d90462360c5fa8b8496e30acc61a88db03ca160c53a8a73192a29845b88ac1162a39ac16c882115fd2dc671b8d6717c61fe40578869116e1d6450482b3186a236c5728aa91536079445c858310120bc43388a7514e6345c64a8a611d4e2dc46f88e010636273c29f8e690a3a171c0d988911bce085424f8d4117122c046e98e39015e21a445b875914122a6c700831b139e14fc734851d112206cc6ab8285043a060c164802b0bfe37c440482f10ce229dc68b8c951b9e2f3c5e88bd311ae0b8c0d485a318fa10fc1d682d71842307c2148c011a0a2fe43b88e311c722fe46828285043a352c711891d1c922fe46828183015e21a432a87d90dba1434136816700f2344c15487731bb5392611880cf1c922c047254e498e26168447189c70892127433f88cd1a26059c28684830dba09b475d80789c631fd46f580ff1a8e38c26e7cd67015e21a445b875914122a6c700831b139e14fc734851d112237c43388d1703f2140423e8367089a0f642f687d90462360c5fa8d67015e21a445b8a9b1c020c6c0fc850108fa0d9c22683d91252059c33885ed09061b74136807905521f6411888550eb228244e7853f1cd214740d98a771a2e32546e785a3087e392460f84291d6634e47454e498dde02bc43488b71252059c2f684830dba09b403c82a916020b5c1d6865d05c62ffc70781f5138e0bfc5018d47073e39226e9c04300421bec226847d07b214042f6892903f2120c3ec8167179e2f4c36e823111ae0aac0d4877704da3194094807905ae30842e982a90a2a234c60f821708520bfc0668d0517f2344c4e3895b03ea12741bd8db102c623343cb8ce319ce354462d8e0506d6374c14c8ba51cc92e266b38a9b1c020c6c6f880af10d20acc61a88db14c2297c24f8b891c6e38d40578869116e1d6450489cf1be2008437d844d0c7e0f641da85ed12522f2c5fb84830fb2059c17186dd046201dc68a8d5f04da39bc28e80790fea224428a8deb1a8e37ca5c4c04317122f3c5e88aff187e235c171882113a6168c62682d904ce10fc1ec863b12e20eb42f68c8505ae1f6460f8231085239b45fc8eb29713359c0578869116e1d645048a9b1c020c6c4e7853f1be20acc61a88db14c22bfc61f81f910420d9c28082d9089a1f2431d83d9076a24a45c48d1502cd2dc65f187f903ca19c468d8d1715360acc61a88db015e21a445b85e108fa30941b3875914122aa468c8b8b0636273c226853f0df60f646378c71008617b45e884830fb21b74118826d10aa01e44698e51102a0bfc33f82fb138e1124408841d01d60b0c0fa88c5044e383c5b88d39037a34f41e087e3118228440338b6717ca0eac669839703fa27ac01c4eaf95ca2aa454d8a7514ee29cc5308a5d162e183c75782149d77234c02d4d83815e21a445b892902ce17b424186dd04da01e415488550fea39b46f58d391a8e360c7074dcf9832235a736c0af10d222dc49481670bda120c36e826d00f20aa442a87f51bd603fc6a38d511406205417f867f05f6271c22480eb03ea089c7078067078237ea71ec2e31d57235c1d68e4c97db34446828cdf1a9637ac07f8d471aa201ec466823306e60b6a5c4cbf7015e21a445b85ed1252120c3ec81670dba08c403b826d10aa01e45c48df30fea351c6f54ea795522a6c53b8a7314c2297461989c51d5f16c426482d904ce23dc0288e7109f939561e980fe9c5f112c6ee89749bc335442d54c2586ce1d645048bbf0636273c22686fb07b2010c494856502cd3ac625b85d097c702bc43488b70eb228241598c3511b62a6c0f2858314ea29cc64a8a6117c62b045838b17162a39ac6f382d91d02)) (q (ReplayFast.packedGroup 6 0xbc43388d171d16357c5938d5718221dc26afcd5f184e168c21f86ef1b96125a626c0430df621fc4e78e7914120c4c3ac8ca9116e04346558869046210b403c82a90a2a313c15585990e7a311c6dd8b470246316c10b8797102a0bfc4e58cd905f6271c14080eb03ea213c6264b8582ce06a46b38a9b17c62e2c18d8af5187e0d9c22683d9125222dc4348b1d16320acc61a88db15ca2024178867114ea345c64a8a611b9231f463383f1148e0dac6ba87f919ba199c216852900f2160408682570462282428a89cf1d0214fc37d8313189e010c65482ab1956166439e8c47170a048c2808e6f03f130ae28e8c2a9d632c5c3078e52985314741e58d5f0b46270446b8c2910ea303474ace95118d35b657a8d6c989f359c57a8c4e9d1737241f88d7515362e2c18d8a6118723a2a74dcaf515362e2c18d82b3186a236c6248c5d0a7e291c4e787f9141206a46e48e9b07e2059c7588d749d372a6c5c5831b14c2372474d83f1008639246ba4b89856630d446d81e50b0629d45398c9514c22e245608b151cd60b644108afe971306a45c48e1f05ae307c60484289b9f2704716ca3105c5376e5e68bd717b20ed446b82e3020228c43a889c10e29319e0ff85d308d60dbc3cd882707c6144c6ff8e0505a21cf42cf85990556365c6b78c66989b382c04b89eb037938be7178a029d5338640564b8995362f8c5c5831b1b920fc46ba86670a52160404c86bd060a31f452387f91ca627146a082b3186a236c40482f10ce2345c53085e1171211f415585990e7a311c6dd8dff18b60dac3cb8cdd19fa3aa44048be314c2345c33882b3186a236c7298d41138a37241f88d7517120aac2cc873d1b76316c3cb82f11bfe0dac67e8cdd188e2a6c5c5831b0bc211f41b3844d07b2199c294858118fa291c3fc8c4d10122f8c5308d170ce20acc61a88db1ca635044e28dc907e235d45c482ab0b321cf46dd8c5b0f2e0bc46ff836b19fa3374623823718fa291c3fc8ddb16022a6c5c5831b15ca07942c18a7514ee29cc64a8cd9181238b421488ad18e2307c3a88bcf17a2216446b82e31ba61c543d989c11462125c32e85f50a3a27840d98de70b260f842df8d51194632ec44180ad1a8e343c6e78974989b059c4948257116e043450488690462273c21688550a7e01e463881231cdd3aa6021887f0df631c44e7885914121d6445b810d10d208c421680ab00f214540c98ea89cdf064c02d88591c5d373e0708003096e1c226edce53138a2f8c40482f10ce2345c6ed89c51a82373c70f82d7183e30242144ddb808606a46b38a9b17160c6c1598c3511b6372463e83f1148e35d43fc86670a5216046ed816704ae28244e78c3f0df53a2e7168eb38556392e2cc873c9d3737241f88d7515362e2c18d8a6117120aac2cc873d1d3638b26edcdc907e235d454d8b8b063629847248e1f05ae307c60484289c93199c294858101321af4182887f0bc231bc23e87c905561bec1da8599139e2fdc03b8d150e7a28246ff875906d622dc0868869046210b403c85151c6300a46f94e659aa224747324c7d83fe174c235836f0f3629841868d8300d61cf42f8859905a20aac5a78d97048a2dfc6354e1f982a306471e4dcf97160acc61a88db14c2317452387f91b9e387c0234dcf8bc22a6c18d873d1b9e1cf454d831b1d3638b40d44dcf82ce2e140d44eb18cce095c2c08528970b11f41b3844d07b224a445b88691b92311c6dd8dff07e2316c1b58d750f2e337467e8667085a14a403c8581021a240412b82311412048c4e7853f0f920ed45fb86290052085c6f989cb019a33ac140895b109e0dec04b8b5d12e936c66828bf91a2623346d882db06e616526e9ccfd12a62e84329888f109e3a5e25b80029aff33f43d98e1907c202b46a88d0f116a03846bf8db09c5b14fc4e78a090eb222dc4348dc9188e36ec6ff83f118b60dac6ba87970cce10b467e8cd90a5201e40868901055208c40918e2d042e34e440a89cb05f60a04075884f1bf627ac04b4e9b8bc21f240d483b51b7637fc66f80771a2a316c1b5879719fa33640b1811f12b61d045d68bb119d9317662e8a6111fe03644b581cb07e235d46c1873d1c3f16641558b8998de30e26c1ca95113e15242298b7f09b6186c5098d550ec212340d44d7594c235d25f1cae5155207942c18a7514ee29cc64a8be31a7e360c69d878d042a16c40a584c905b210941338821053e17342aa8a53163633445b88b889b07359c5f180af10d222dc3ac8a09103a258c1598c3511b62b945548a9b03ca160c3388a7514e632546c18af315f22c1c5858b2318f2312c61f8e7b1bce2b2c16b82e313f217341d682ef04ce10fc1af84c9118e30cc70f8e1d18920c6c2d18d689b072f8c69f80af10d222dc3ac8a09056630d446d8a9b03ca22e42c1867114ea29cc64a8d8315822c5c4c48de91cd6379c4d882d90a3a3a04243800916622cfc70f8b8b1cd20c6c2f0847d1c39360e6b38be3153619c4729860f138a387c6c18af51d35360e6b3867117c6394c4e28e1f0c1e35041598c3511b62a6c0f288b90b0629d45398c951b06359c3388a9b0c1e2f8c4e282b3186a236c0f2858314c229743fc8e97157a276414984250d122bfc5c5831b1c3a11f428081f9179e235c63282d7183e30242144d8397160c6c70e847d0bc21404734851d1bce) (ReplayFast.packedGroup 6 0x387a642c759021939be0ff890b046e311c2cc8b490555309e6a1821713fe203c3be4e339c661eca6afc42d0cf201e2626cc490a7d3a6e16c800916613926456853e9c670e9c7194c299b96125a5c2c8db0b36346c5728aa90e62171c745c92b03ae08526c2c59b1b09369616b87711aae0992688cc091a22387a6c9cd2b12a622025f1cbe30b360acc61a4e53976e2ee438f4de3986210fc1e585a31382378c46b8e5305c537ce3148df29a272bd461f83670d0a113429f831b1cb231225fccd3b14a53a7628e8e57186220744b181dd01121e2474e8c071826305c21482e311ae17d402a84971b593a7618d89cf0a7e32064568c710ea22f3c7564dad946202fa70ccaff16621a242e281be9d5314ec0e04da798de14fa714ce29055530166a687669d5717b43ec82309843308432e8c1f18be10a41718c051d55393672688d69a0b27ec4a985109cd714446d0cda10c312b060568429183e197273bc3cb13821bbc518843f1ced2fb603383ab142134462148c1f05ad37ce68686db1be5370e3a08cec979711341b38e351c7a0ed416b8c2117922f2c3148c1f11ae0b8c2148dc31a2237cc6a386db10ce02b43fa85f91b89379e2f684830dba09b403c80af14421ce443488b71252383c0b385950552112405d8b9c9ae30b7c02d4d678b2a0dcc05d4eb58ee20b8c46b885b0e2a108c75a4e539462303424b877110b6108a618c51d04ca0b5c37783ad092e0b8c21185f510b630c271ec47d1c6a17841da8bc9179638f275cce570bc211f41b38685089a14fc18d88ad1d721d42718c2a9076a2fdc68a8e30973b12d45ce813897c7079445c8a77151232345728aa917c61e3410a84c904ce01447298b07161213f2729ca61191a07945548a8915ca2f8c3c682150b620b644108e53162a29dc0a58425053e2bfc748cd3b1d2138de71b80209847308c3064c3f9ace30fa71cce39050938d671a863e9d63359c2804c779ace31da5c4c57d05312f8e54d8be317160c6c1598c3511b607942c188090ce229d45398c9517123ac45798af916162c8c5948c4b1ae2379c17183f11856125c51889c10796312429f89cf0352282474f4eb19d622e245f181e5101219c45398bed1cca06a25f6c1a9171234fc54d8be317160c6c1598c3511b6079445c8583101219c453a8a73192a372462e83f10f2e35d474f8a09139e2fb456089891bd239ac6f389b105b2147424380091cae2cc42f08b3f08fa3a8a5f6ce351ace2a6c5f18b8b063619c44048b891b920fc474f8a09139e35d45308c6718ba1e5c63e8a470ff22fb40b382b3186a236c57281e51172160c53a8a73192a394c7538d411d4611f431f85e10a02395c28e8de70b26127c68281f9179e235c63282d7183e30242144d059c6e395c28e889113c2355c6f882f106d619c453083b517922f2c5e68bf711ae0b8c15585a30b3210fc11b83ad05ae308460f8429180234443b88d050086008422683d9125222dc434842d00f2369c33c8ea89ccb359c57a8c3f15362e2c18d8aa91b9231741f887971aea3a7c50489cf1d023a8c2e38c329a0b341467e85eb05f2399405688cd1c3212746958ba11b593a8e37d8ea3008622dc407886919012fb60d48b891a7e2a6c5f18b8b06360acc61a88db03ca22e42c188090ce229d45398c9514c237241f88e9f1412273c5f68ac1131237a47358de713620b6428e84870012395c5988b3f1d392fb671a8d6705e229845f18c6706d6202462e879719fa05241088cdd18fa291c3fc8dc9056630d446d8ae503ca22e42c18a7514ee29cc68b8c951ca63a9c6a08e9d1be2395c28e8d5713c206cc6f38593093e010c37d847d0c7e14045f68b0103f22f3c5e988d7055631942cc82d718421cf411b8c1f015a311c2148cc910b230046828bf91a26220c3b88d4711aa38644ba87f502f2364c0db4bed9cae14744488df119ba0ed45e48bcb17ee01dc68a88d705c6168c21f83ad05ae307c2148bed0fea2e941a78da498bb07fc2e98c4514c2297c62d84b31b761cf42cc82ab169e36f46cb4e9d8a7e1784637847d05561bec2cc80430e7a084474e4b8995362f8c5c5831b056630d446d8ae5155207942c1880905e219c453a8a731a2e32545c48af315f22c1c5858b231652312c6bb8de715960b8c33385cd0a52099c2c084c90132085461986bd1a820c146158497146227041e58c4918ba14fc43f8a47139e010c3fc8a0904ae059c74581a897133ac454d8be317160c6c1598c3511b62b9455481e50b062024178867114ea29cc68b8c9514c22e2457a8b19163a2c9c5c28ac11312379c10a8e81185a052c5048497084a1d64377838b116e10fc6548869195630a40d48dc918fa0fc45238d750ff2199c216852900f21604086823104ae059c7248a9b17160c6c6e483f11aea199c294858101321af41828963056630d446d851505522984633836b19ba2aa468d8e9b1a8a35b415585990e7a311c6dd812318b6085c3cb867f1396033466c84490502256c462884f06f6194c04b8b5d171a223c5d0835c9d370acc61a88db1d3615940214b859712394c4e28b851ca606a46b38d170ce20bc44048be3171235044e28e9b15ea30fc58e8b1b16322c0c54d8b8b06360acc61a88db15ca29d464a8a611b9231f41f88a471aea1fe433385290b02026435e8305189a27146a08b271012)))) (q (q (q (ReplayFast.packedGroup 6 0x19c4178880915362e2c18d8e8b1a420ffc3a681a914c2319c1b58c5d0f2e37241f88d751cde1ecc6238c7d174233f466e8de9111e21646384e798a3a39e475b4e99960e2c245b88e9909f93a7e7508cd91ba5396e456891b0ea207e45e78bd111ae0b8c72d8714984331743cb8dc907e22a6c5c5831b191a34fc7508d3b18423a7c17c8e131411357e23e8eb103f139563fa8b111ca93a7e69f8dc907e235d462e8797191a1d6474f88b7184221a46af4de994c2372473787b3176a295c2248a45175e220263ec6670a52160404c86bd060a2ed45d08cfd19ba14fc43f89cf008628243ac88b710d210b403c880f175e3b0c6c94c219d22294c6108ccb01593a2e1598c3511b6166c54d8b8b06362f8c40482f10ce2345c68d8a89191a2b945548c9514c23a2c02385990cce0aac2948bb717722f4c5eb85810352026463e8c6718ba1af4523836b0f2e0c1456a8cdd19fa258c5c28de91d8a31cc5858d6d11ae125c38a8c2d186210fc3c485a318de14fc72189cf019a28244ad875906f622dc434842d00f22e2461c81a89713085447a89b1141624ac0c487f5174a2e22745c2b3186a2f8c5448c8d192a1cf46c18a4715aa2e146f48b0b1d1622b43a88e33163e2c8475a4e339d1622b43a8873d1b06291c56a8c8d15122f8c1598c35192a37a45858b850a3a39e475b4dd3999e294a745cbe3056630d42cd873d1b06291c56a8ec515ca32345448e8b14c206a46e48e6f1ba634ac7198a9b17160c6c1f88d750cce14a42c080990d7a0c144b181dd0112202462e879705e2319c1b58cfd188e32546f48b0b170a227c3388d171a362aa454a853f10fe273c5048759116e0434434842d00f2010c7638b1f1642183c10a88f51362282c495811503123af41188e7f11b624046d24e7f8c3635542468761175e2ec46088c151832284c3b882e311ae170c42d805501b2108c4458497038a28c40c686a10ff602fc05987f5072a2e941ba8db29d8f19c40d48dc907e235d454d8b8b063614fc4e78a090eb222dc434842d00f20acc61a88db0cce14a42c080990d7a0c1443f8be30b361cf46c18a4715aa3b1402182571ba6258c4048c5d0f2e0bc45308c6706d639bc6468a891d1632546f48b0b170a346c7638ba51cfe203c5728aa90d7e282c16c89b1001223d410a8d410f1a059c6048d7f085139fe49581890fea0774044851d1812304460a8c190852235c2fa80551cfe125c71680be9d8f19c40d48dc907e235d454d8b8b063614fc4e78a090eb222dc434842d00f2199c294858104ae026435e830510fe2b9439e8d83148e2b546468a8917c60acc61a8e8b14c239bc6e98d2b1c66258c4048c5d0f2e0bc4633836b188e32546f48b0b170a147444f88db0b36345c68d8aa91d8e22dc434842d00f2199c294810d19fa2b5446d859b15ca2aa454a8d37022a24cc0eb8ebd0462010c10a85b105b200247518d2b19fa2b9454d8d55091a1d845d78bb11812304460c8a130852235c2e18e7f01b22cc44458111038a16fc0c686a10ff6368c6ea4ec79256282c76389b108fa38d447a85e1042a30cc72b878d00862bd47328167120238c2763cdc907e235d454d8b8b063614fc4e78a090eb222dc434842d00f2199c294858104ae026435e830515ca2984737896318ba1e5c633836b1512323455486bf14160b644d8800911ea08546198d410f1a3a840b38c091afe10a2762cd1b15122aa44998c33125623d42e78a0a9d47186c6d2c8e51b4935fe28e85f51a5607740448ae51536304460a8c1911ae015473f82ef16620b8c0888d7f0fd20d7a6e9c73d191a2a245f182b3186a360c5238ad5170a32546f48b0b1ba622b43a88ea3163e2c8475a4ea39ba622b43a8873d191a2a245f182b3186a360c5238ad5170a147464a8de9161639e475b4eb59822305460c8eb49d4335d462e87971d463a8275bcc09182a306475b4dd385e229840d48c6706d6372473787b317422ed454d8b8b06360fc46ba86670a52160404c86bd060a202462e879719fa337439e8c471b06291c56a82b3186a236c2cd8be30ce2345c68d8a890a7e21fc4e78a090eb222dc434842d00f2374c47a89b1141624ac499804312a6203c5d78ec31101374e6e483f11aea2a6c5c5831b0a7e273c5048759116e21a421680790cce14a42c0825701321af4182887f18ba1e5c5308c6706d633f466e8a89191a2b94554821518661e340218e9f02ce254c66c82a90ca6374c4278b610502272c7214ec3948a11242858a57133e2d744474da5901e236c2cd84ef0ebe04cc4cf8927109e0bec140841d13961f8c2b582169d17236c2cd8d1b15ca2aa426b83091362099c47a83db1d15390e33385290b02026435e83050a7e21fc4e7804314121d6445b8869085a01e44078e42987335043c68c3898e731cc0ee4c399b920fc46ba8a9b17160c6c29f8ea11871387e6088c4f18de344470f8b1f1b493b0624b84230bea216c6174d6d97ae235c5ec8bd303ba1bbc21f85a31ad939fe57a8b271cf639fc3b84e7595ea2c9c6248dcb092e39da629cd1b151232345728aa9192a29743de8c350b36236c6f48c5308aa0b6435f85b11d1537a646d859b1a362b945548de91362282c49581d70ade39d26b6cd6d05c628c40fc89c11d7f1c541254ebd8cce14a445b810d10d208c4216812300f1356e6088e6d9b4a) (ReplayFast.packedGroup 6 0x21a445b87591412378c5f18b85056630d273dcaf918960b8c40e896315e639ec4fc82ef06be231c5948b231856125c51889c107961c54624853f139e35a418d4be79d1619c4761807904da1b7424185ed07b22a6c2f0847d06ce11345c5831a9d872e2c76188db056630d273cc37311193b0e6468aa915122b9454d8e8b015e21a445b875914123a647618de30b8e08546a088911be239e418d8e3703520bc43388d1714c22f9c5668ad515c62b7c20a87bd0f6630d42cd860f0f1a3a246df836b1bfe242c63b85a3087e30246274be7991a2a2454d8e8b015e21a445b875914123a647618de317c62e141598c349b7f1fd45fa815d19ba15f414c837514ae0dec17d844912b6292c47180cd1b7e387c02d8e5317de35245f38bdb11ae391c5818c5f07b20b5c2268bcb1c4a0d9a606cc01181630342148c5105c53b0e7618bed1a823a647578e5b092e3a2c0578869116e2a6c18d85e108fa0d9c22683d9125239e43ac8a09139e1bec0218d591c6e2f8c68d8a89191a3944307878d0402075c0b38d8318a62e14495851d1d3a30ac39485f5126e10a41248db11aa2247472a4e518b360acc61a4bed91b60acc61a4ec39d323abc6468aa915122b9410a85c7115a1d447618b1f1d6937be63e8cdd031204543fa8231174a0a641bd895b019a37ba612c74f061137666ec888c9bdf3aec6384d8395aa2b7c3d9890b1b06291a761c51d1d3222b475b87509d5f2bd46244e7995360c6c74c8e8b015e21a445b875914122a245548e791bc6171c619859b056630d273cce3717c6356473c8ec515aa2b7c3d9890b1b06291a71bcb8b1d323a2c3388a9b063638dc74c8e751d5e3b0c74580af10d222dc3ac8a0915360c6c4e785e108fa1bec021880f12a63a646408def115a1d445f188090ce229dc68b8d1b151232345728aa914c2297c4808c25015e21a445b87591412273c37d804312020d9c22683d91252203c4a98d410f1a059c1548c5d124e0604285884f05f6271c224828101d607d411389cb1c162fb47288d390eda37ea612c2150b6223d40a585c705b226c4212851d1d0230c43d18a0b053e396c3c484970bea30945668e6b08522c7c75a4c25925606243fa8ba91a0a39ac6124eaf91b60acc61a4e3780f209b436e84830bda0f64226836708fa39d42f04e8991e2203c0b38043125238dc7444c25984a15942148ccf14a6001469c8eae9bdf166c1598c349a270aa462e8a031cba213a627cc770852307c16b83ad189e0aac09487770dba120c2f683d9089a344c1b38e3d08f9313e5ec8c4f05c5373623e8eb11b9936865e88c709a0b254c6958bb513f636846824dfd8f120eb46fe82e3164e37ba761ca9b06363a6445687511d1602bc43488b70eb228245f1867114ee2a246468ae51552298452d8d451d862a2455485c71866166c1598c349d8714747408c311bc6396c2f0849708fa17d41b3844d07b217b449484830dba09b403c8ec301863ada761c2150b6223d426482d91362099c332835b090e014464087891cf23b144998ac715c6100c75387f51a6a3ad458f8b3f0f763b0c0178167167a24e421d8d2f03f5306e22984da9d8710a431a842902f236c273cc59b056630d2721c48d1aaa186a6b5cd6b19d939a66348a449bc714747408de3163e39a270fc0290c52280a75dc1931d75319657a8c3e9c7b319471e4e6b9a562ed428184731cd531f60c98c709cdb2a6c7408d4519ba3a7473687f511c615f42248a5705313a6674580af10d222dc3ac8a09153614fc4e78b8b063535d61598c349c03346c69b890112561ce45058b170c1e26c435684029827064c6b84c17982e235c60985a31c0210fa736ca9b1d022cc474e87bb0fea00bc0ae857d17ea35441954e8196423a02720c4531c820daa73acc111cea2c7c5908e6c9cdf0e540594e01981e380262eccd911e2194a700ce01163e2c843b882e31aae39661d6826505ad380672c8e009ceb39d46884e0f91e2383a745c80905e219c453b8d1715122b9464a8a6117160acc61a859b11b63a2c1ff89a1155a026c0d48dc918ce31741f88e6f06d61e5c6ba87b319fa2e8474c8c7d0b320aac5db8bb91c3e2a6c18d83ff0f662ed43a68d211c8619fc2248a45175e220263ecd170ce20bc44048a9b17160c6c7458d2107fe1d340d48a6118ce0dac62e87971b920fc46ba8e6f0f661cf46238c7d115a1d4473c8b1f16423ad41598c350b36345c33882f110123a2c69083ff0e9a06a45308c6706d631743cb8dc91cde1ecc6238ba119fa33745568a7705361c347618b1714c2372473787b318ce0dac5d08c5d0f2e33f466e83f115362e2c18d8c8d1a7e306c52284490a16295c447885916ba357c74f825498372c8458f8a611b9239bc3d98bb507e22a6c5c5831b15ca18644408d511836371c3b88ccf199a355c750826505ae38f2761cec3176a2e8467e8baf110139e668b867105e2202454d8b8b06363a2c69083ff0e9a06a45308c6706d631743cb8dc907e235d473787b30e7a311c63e88ad0ea239e468b867105e2202454d8b8b06363a2c69083ff0e9a06a45308c6706d631743cb8dc907e235d473787b30e7a311c63e8bb5174233f466e8aad14ee0a6c6f48e77184229846e48e6f0f662ed452b8449148a2ebc4404c21911e21645ae8d5f1842267c2858449148a2ebc4404de99a2e)) (q (ReplayFast.packedGroup 6 0x372c18d8497060a28c44b189c11bd930f65798c3c95133a2c0578869116e1d645048a8915ca2a6c64a8e99134238145b88e7a9c0b2e2c74580af10d222dc3ac8a090ce22a6c18d89cf0a7e381474c874d1a2e19c417888091d1606a469083ff155a3abc72a804315360c6c0578869116e1d6450489cf0a7e381c6ff8e8b15360c6c0578869116e1d6450489cf0a7e31c473a8d5898e33a6468b867105e2202474581a91caa02bc43488b70eb2282454d831b139e14fc73a8869116e1d645048a9b0636273c29f8c71121636ec62d87971d86236c1598c349bff0dac73a8dfe9c0b01e413686dd090617b41ec844d06ce11f473a85e096e313845b84e5b92161eca6d0c2650cb937fe6ff8869116e1d645048a9b0636273c29f88ad0ea22c8458f8ae51b42396c6ac8c8105c6174c485846b1c0a1ecc1b78c5b176a1e6c3cb882707c6144c16882b3186a166c46d890116fe2e0c5c38baf18223ad463587710e1a09146ab8c6104ca0b5c32e83ad0f12378c0d38369148a0dfc17d844912b6066c285867f11fa267c288885116be0c9c6134de39666354435989fb015a1fd46638b0f07d9381e74c874d14ee19c417888091d1606a45568eaf1caa010c54d831b191a298440783cd0f2e316c7038d3f015e21a445b87591412273c29f8e39043a35646f1829b1ba63872703c5d31c0e06a44048e990e9a345c1788e8b1caa010c407879718b636ec0578869116e1d645048a9b0636273c29f890b1aaa31c663e8c709cab02bc43488b70eb2282454d831b139e14fc37d847d1cea17826fec19310b225d26aac7591412273c73a853e9d6f11f47588bcf03f137365da861902aa2202757cb8b15363a2c0578869116e1d64504831b139e14fc7578e751ab1398e5db8bb9042d387670e8e631b9a04a41554eaf9d1602bc43488b70eb2282454d831b139e14fc74c809b134206a440482f10ce2345c73a8eae9b270bec5258bda9d5f174c235836f0f36209c1f180af10d222dc3ac8a0915360c6c4e7853f115a1d443a683ff1a422a542f08eaf1902246c23e8e5b06ce1bec24b844d00860f642f684830dba09b403c8d9318fa31c44858dbb18b61e5c76188db056630d26c9c36b1bfe3814289890b18b60b443d98797176a203c6c98ba9056630d42cd88db12022dfc5c18b87175e302475b8dcb0c3631ac214851d1aaa091460f8891091a318416b89311bfa01ac3fa830d1622291c72a83d31aa211e40d38d47148a11240fc867f1ae1364e54d831b139e178423e86fb0086364c46d82b31869364e7028c5b0f2e203c5da846b06de1e6c41383e30a260b4448082b3186a166c5bf8b83170e2ebc5d98c6b1b26091437e8a4518c2271c22485910a1619fc4cf865316be339c10b86a913e62e7a638ccdd0e9a010c1ff87b317420a6452b8449148a2ebc63c4ec38e9a010c63e8cdd07fe34841598c350b363b0c407890118fa0dd452b800306f60bec224828112b6066c113884f019a267c501805b18e20c9c2528ebb0a2228446a18b93128e02da761c29912ea2e843d9890b188e21646384e9983523a2c0578869116e1d64504880905e219c468b8a8915ca2aa454d8c951d321e5c7618b23165239ec2e384e11b5e2dc45668ad50f7a30d42cd8c33170a02bc43488b70eb228244e78c490a7e39dc6e58496970b2e2c18d4ec390123a643cb8e8b015e21a445b875914120bc43388a89191a2b945548a9b1d862b1c5668ad515c62b7c20a87bd186a166c5c28b1f1642183c10a85c71d4e273c29f88ad1d6a1d42753cb8b06352e165c587bd186a236c2cd81a918b602bc43488b70eb2282468b8a9b0636273c29f8b85015e21a445b87591412273c29f8d1715122aa454d8c33138a3a9c2d888f50b8e0b644d8851d1d02378c00484871d7235641ec85d30bda3814241836b0dba39b470b4b859cea3122761cb8b17c63a2c0578869116e1d645048a89191a2a6c18d89cf0a7e3b0c6f18b85056630d2761c6711d16178423e8367089a0f642f684830dba09b403c80af144221a43ec82f110123a643cb8c5b035235642e98e0506d622dc3ac8a09139e14fc7618b210df632045f18a771a2e346c5448c8d15ca2aa476280431c020acc61a859b170a183c61882150f1223d40a589b1084a282c14f892b1bde34fc1e68dd31c3931260578869116e1d6450489cf0a7e316c6dd85e11ab211f42e9890b06ce1bec70287b3089a010c1b583d919ba17b424186dd04da01e463e829914ae11245228baf18f13b165f18ec50b360acc61a4ec397163b0a61fc18713553b0e54d831b1d1602bc43488b70eb228244e7853f17c62a246468ec31bc62e141598c349d873a2c0578869116e1d645048a9b0636273c29f8be3151232347578e5b092e302421485f50a3a2e141598c3498f334ac5da88810756150a74cce8b015e21a445b8759141219c45448c8d15ca2aa454d8c951d322bcc57c8c7918960b5c17183ad087e39ec2e384e1042a2dc46a08ad50f7a30d42cd8c330f1a3b0c56a87bd186a236c5718acd187e02bc43488b70eb228244e78e1d0a7e1bec62480431be2168c3fa8c771c4634146c14ec397160c6a74cce9914c23a2c3388ec300f209b436e84830bda0f645f38c1718f60aac54d831b1c7208740c182c9005625040948e371b053a665f38e8b15363a646468a89015e) (ReplayFast.packedGroup 6 0x31526b5cd3b1ad6058a6becd311af93a666928e989caf351472b4e1f9a62387a6f9cd3116022fdc6f94e75961e2c042538ccd1ce9317668f8c5c9ba734ec6e94ecb9a760012764cd4b13ed38c66a587129ccb352c3574da39aa2083a6eacd45067534d669a848e9d4734d43f14e2d9a421bb26bfcd1b0a8d369668d89689cff346c4444ebd9a8e1942763cd3f049938ce693812c9873348401c4b899a9e145a637cd3b09cd340e68181da9adb353c3d24e139a7620d2610cd3b062937a66a286c49d4335144284e9f9a3e025a6afcd450a2134f669e88b09a5f34f40ef4e6b9a620f426fdcd31140536c669882169d3b34c402d4c539a3e194a728cd310b652fb6693816c98a3353c0704e259a4228ba5e5cd2106b9317e6a28a249c8f347c16e4c4f9a8a07a26dfcd4507453a2665688729ad3352c07f4c2b9a9615b271bcd5111dd31ee6a88718982f35143704be79a8a00ba6c1cd310bcd388e6a587c498ef2c044414df19a3624aa555caab10f92cd659a87ee9bdf34d44a74e019a6a1e12762ccdf00f5385e698871e9cdb352c0294eb99a2e14da662cd1b035d30f66618c3c96db2d9468c88529b5f2ed46d74db39a5636ca70ecae51c393b0e6928ec29ca734c47294e639a62398a6e6cd2b1b9930ee6958c3a9c1734ec7054e059a9e3812613cd1f184d336e5b68cda9b8f33146e34dc59a963712620cba3188134466ad8d109cf739ec1ef4e819d023ae407283350aa53ae675c81b50826154a75cc893073a0392740ce811d72224c01380e49d7306d43aa85529d03039435c85529d4f2ed467c8dae9cef352c1954e99957632f474c4c4382ce24a445b4c3d9a56019412e85be9c7b336471e4a679a4e1fea6b7cbab0d262da46314c1f9a4e12aa632c3730ef130b645e8ad31bd9379627688b70e4e1d62531ccd3072a20426dcc637056a11d46dc8a6314ba37926dccdb9185930fe3cd882707c630fa71cc21d1c72034c1b38c6505ae307c23e8d6f0bc136d60d481cb12d603642e18a130ec212346da4e4b86ce11326e4cdc9179e0cb4725840703f137261968dc90112299c2b88e4b080e30f26e4cdc90d62235a6e4c98d1c9530be35e8c45813229be2c08a6b8a5230763338b449adf2cb418d4e4b8722299e30b81510d7a02642c085290cce2d160d48b4507e2072c4b580d90b86284c3b0848d1b692d16023873d07722d12623cc470e7a16645a78a670555311e0d48b47188d2d165a281a914c2283c6234b459aae0aaa618c6ef1862125a5a6cb4d1c962d125a6cb4d1ade0aaa5a2c1a9168a311a62acc55183929b65368a6794c2299c53583de9adf298453380629ab335646b78a6f14ba32026acca691cf62752640ca0f18c139ee73d8c8101ca248c1bc4c819902224c43280e49903000449e83789cf739ec64080010bf60de2640c893069a039273dc0e502fe0de2639c8d705c628c44e087150dde10fc2d18b8b16fe2de46398963103a28243ac88b710d202bc0ff85d308d60dbc3cd882707c6061c73d8a711aae316439e859f19020c6c54d8aa103520a2c30d89ab1ab139ee40e8a090eb222dc43480af17162e0c73d81ff0ba631140d44e7b826e29b415585990e7a39ec1f883b90cce14a42c080990d7a0c1418d8a9b154230ba73dc1a91b9239ea6acc0350efd29b65358a6d1ab2310a624cd4705f2203c3eb4b859a9e0a5a62ccd97048a2d3c5a686a713e2244c62c89d49867351c4ce4daf9a5618626c3cbbb176e361a72bc7c3126600ba71ecd3b177a2edc0a48d0f10693ade5e98bcd1aed319623e8e3518ca3adc7588c3d1c7a235a596cb2f165a2cac5928e5698af315c1454c2f985e2de41454ebb9a3e09526d9ccc302222b4c1124c679692283c53082ab0b321cf468f81a918ce36cc488836a9ae30f4c23c4c7d95a6330c43083d30f8a0894612cc25080130be44f854908a6056c03585f116fe30bc30d4d559c22072270ecaa90429356e5918b21163e356a613c75719c6267a6f1caf115d62c442a284fc98d727c42ee4e559202395439d87ed0c520bfc5aa4eb593621cd45654e8d810e171426e4ddb9a4e17626accd591225320602385991902199c15585291bb6258c7464d7795e60ed46bb81f8986b1d6445b4ec3957608a270ace1505c5377e05787591bbd3ab669a8bb917760b4a620cd251881361e5fa8d869903011c33385290b02026435e830512c62bdc640853f139e28243ac88b710d202bc2cc82ab17a62f5c7568c729b77227c2a4845302b601ac2f88a99153e2de45bf828b185e186a6acc3c313a936a65cf88011b52126a73acc97036629dc4414c2d81f611d445288fb14b63072606caf515e6395e72b8c0d1ac130c66168c3098e31d3c1ed4dff8b3208da703ca130ec1380e70185f096ab34c45018b550b6539f6214877110b639f272accdf0c5201ea617cc570dd20b440d44d63976a34ac4404c6d965a31b46b182e29aaf2d2462381a8983f303c6038265183e355c6174e7b839625ac06c8b790b860a2c50987611cf53abe25b83849cf7315c298848d0351310641f8c409aeb166c6ba4e0588ba33944b94ded9a56330c6f64e9994fa270c1114ded914e32e42df4dcb99ba223c6bd8c629afb398c6be8c6294f7347c53d82dc9b331ef46cc4d779aee199c294858101321af457c8c4b05c62cbc5948b231716))) (q (q (ReplayFast.packedGroup 6 0x34427e2cb7f16f22a5c54e8fc39eda36da7e0cc1118123b027dfcb7f16f23ece7b98fb29f7b33fc5a94fbb96fe3ee65bc8fb79c863dc454a8c569f6b3b547018f7316fe2de47d9cc5b1b763c4a5fecc1117622ebc68086791d3a0b7c5b087f116be3a7c5338ceb17fa35b27d8cb7f16f229b461f8faf9da628b47b68a951b913eb652f8a65141e2d8a63fcc7f18d6297c5074fa99daa380c7b98b7f16f235cc6db8dbb952a398263fcb8718c22e0c63f8dbb14be36e26ddcb8718c22e0c6dd8c7f1d9a29946dc4fab982a30446048c191f5630546088c19163e2c845918d611c9e39647334fab9f5635746b08b27165235947d44fab9dba305460c86ef1b5a399c57c8e4e9f53399c7274c2f971630ba7d3c8d51f193e965bf8f6c9b8f183c6e34fa399a23e327d0c3991e013b0628e8ec09f3f2bd47cecf631bf13e6e6ae8b271ac12ffe6cc804d1b092f0e5ff8bc29a7b1fc469e4f999ee62a8454d8f1318b62dcc7304b4b98b23c42600cc011ac92d1e6d08ac1180330046b04c6b98d62d1c34586a702e12d1e5a38b4b18c13e5e67b8f78954705d45648918954b2a945518e7b1aa7088c6a94b7596ea2a8c5508a9b1ee639845be8b7b16e632046db8dbc96eb2a8c54d8d7318ae2dde5bb8b751b7a3202580cb690d96318a689cd3111e2344a717cd3119ba38ba6a9ca0f00c6354a6e5cba31a4a372a72acbf716023952682cba91a8a3412767c06309aa23ec4ea83c31d9d3b3603184d511f61a2c0258ecc9f2b330c69583a70b7d304e27a8d311825326664c85c50e361ad27c9cc99134a16b435a4abd957a26944b689d89a072aa42af82bb1a053e4664c866100ae1ad27c7cabd0cc211544ec4c77992e070c63b4f8d992e06cc63b4e89957a0a4c4ec4bfb97f607c47444f8b97f600dc7444c05955211ec6814d779aee30646394de38eca2a2c6f14d959746349467f8b6919ba346c35284df116a365414c4dfd99ba349427a8dfc96df2dbc68e812697fb2ff46024d4d97fa35340c54a7d9576349453e4d9f95c234ac6cf4af19a862f0405b4e7195e239c2694cd2901453e266618d2b0e553e1e6618d2b00c93e166618d2b07c13e0e6618d2b04493e066618d2b0b7d2fbe6a48bef003d2f0e69c8bc30ab53dfe6958bb50a853df66958bb512c93dee6958bb5034d2d9668c8b65125d3de666e8d25111d37466928dd09eef3374692897496a7349466e8b529eeb349466e82989837349466e85509b3b2eac68d8d9c952735045df8240978b2efc6a087469a672eec6998bc50f292ba65748d391526277a66dcc9306e608d466d4b6380c6135447d86a71d9d2a3e54787ed07522d8a684cd2d176e3422683cd2d176e341a62aca0f11f6261462a4ec5960205644848ec49c7f2c0425b85d11d893b46523836b1da238fa722ca471da23912703ca471836381a704c36b1c120f8c2894e618352398430d4e439c8606a261fcc3f03513dce0d482d106b13dc60d4848d0a613dbe0e2889f111537fe14587970c0e12ca62dc28b0f2e1dfc62d4dc98516181c09b4e9385c610a405687711d26372408c85349b93201c6e44dad85c636b43fa4e599cb20b8a642c2e306be0bba725c3b500861f2443f4e35876a0c6c71a8e4a9beb37d41da4df99bf20ed2622c31b09da31144e780609c730c6c23e8e4a9c7738ec18d4c2f985e0c1418d4a6f94de095c0b34e2b82ce38e47154a6b846232145354db585561ecc6ff8db49c4f0aac71381289edb00d430d4f6b885202b42fa87e89d2b3a542144da19b4202b27b4c72709d93d9e39c8a21015d307660e83510e713a9603c8ea516893afe46b8ebf03f1308e46b87f51846168a727ce4f11ad3d9646b805501113d8e48d81f89d633ac40fc4f61808611f437d4f5f808622b443f4aff8e9e274c57f4acb8e9e17345654f5d8e9e20627adc74f01e53d663a784009eaf1d3c4144ca98b8a0e2c6544f558b8a18827a9c5c504d1370e0ac8dc2973f056424d8b9e9ea3056433a4f4f82b229527a6c1590c012f6e25b81c717b53d2e25b811b173d334e25b879319a53d2625b85e89e8f12dc0204f45896e1cba7a1c4b708713d061b9838317b53cfe1b980c919a53cf61b982529c3b035c17e8e1c9e77035c3484f3981ae087a598c9a5112e2cc26e3c9a509d2371a79bc9a50d1933b62af823b19d93cd62af87eb173d3cce2af81a319a53cc62af87e69e5f157c2e04f2d8abe250a795c3950a353ca61ca81d89e4f0e540cd4f25872a03aa791c66110422bfa555c66106ca2aaa790c66106b53c7e33087a29e3b173c00b8ca89e37173c47a8e1c9e33173c3d54f178f2e09cc1754f158f2e10d42594f138f2e26e462d4db993aa1a2c1e1817098d727543458c6b1b713c463f6800f17b53c3e3f6898119d93c363f68591173d3c2e3f6867b19a53c263f6883c9e0f1fb42324f058fda1a7a59aca5916693c0e41b8dc69e031c346e34eff8aba2cc277ec31319513bee1178aca9df313845654ef7947a2aaa77ac01d15553bce0a58e1c9de3204c70e4eef8b623872776c5c71c392a9e4908aa69dd705f45534ee98a0a2a9a773c89b17b53b963178cec9dc70fd46764ee191962e7a76fc61519a53b764fc87509db707744b14ed990d202ba76bc46b06dd3b5644f85489da710d409b4ed18f360c32766c4f71d993b3e4898ecd87fa) (ReplayFast.packedGroup 6 0x2a1454c8a97169e2d246f88be314f140fe75b8bd7207e39346ad86eea00f183c80550158c1612e48144f67973a3d9a80dcc591ee640cc1038f14a07f2de46d38f9f207e369c5ec8feb1fca3e7c6e78b791a7e355c62c8d4520362efc6a08b7f1d0240cc71d8c351db207fc2e98ed7187e2ebc6048c111f8225dc80a8e5b174e09ec8148991011a3f5c5648db71eda401c54f8ed903fe174c62c8ed7187e3f1480c50079c1233dc352900717722edc00586fd1cba3c246d884df1525401e7bf8d5117ce18c46b08da1200e22d4802503f9fde0db430581a1097240d481c4ccf8886333c7805039a066380c7408bd91fd63f946e78d5718b22e2c5d98bad181230447e08e3b13c230d476c81ff0ba6396c76b8c3f205232e481c903b207e32e471d8c351db207fc2e98bd91fd63f946e78d3f177a2edc20587cb07263fdc6228e0b11a2047c7a18f4f207a3e1c81b8d51201a2b4c61e8f951ac237048078da0a01b40346cc503f9fae40fc71d8c351db207fc2e98ed71c0640245698ad9207a3664704827716d22fd466e8f34a01332e471d8c351db207fc2e98d3f177a2edc7c38c3d1aa235846ae80231b420e7c80482ff019a36047088f4f1c1639dc7028ff717ea217c6cc8c451f2a0b546e0503fa06e2b84733503d9fd63f945698ae11b32399c806cb69201940ee6088c09203d40de5ec8feb1fca40dc6e75035897240cc74081a10c160db45ec8feb1fca373c69f8d5718b22efc6a0825f1c7630d476c81ff0ba6396c76b8c3f205232e45d98bad181230447e089e1178a3f5c3e58ff70aca366460e8c2d1eda36dc805cc87151a3bb25e2d0391dae2ee45db8bc519c2402c81c8ed717b23fac7f28dcf206a358458f8c3d03222b645608cff1c1140d66708ed71c062f647f58fe51b9e39646ae81e10046399c6d0839f19ea33fc8048dc11c12112c56c8f952069402e7c38ad315b240d4704844b20152f165ec8feb1fca373c5e28bd91fd63f946e78cdd0d4a398c2258ddd1eea22d42be903515a63e1c61e8d611cb236840828e66978b382456c8f87187a358472c8d5d03c2008c7338da1073e402417f80cd1e1238447a78e7718a22fd46878bc4a0732f647f58fe51b9e2b345d590379f0e30f46b08e591aba078473350359b322ffc5b48f34a0572c5c780501991d2270c1114ac9990e40746ba501593c2404c80a8f6d1b6e2b247c28f89158a40966508eeca037406c0ff8ed9186a369c7408b8b1c7540866078c07203f359472c501b9f3e2f6480d8e59181230446b2501b8ba63b5c61f8bd91fd63f947cf8dcf1b4e2de469f8c59177a2edc5c58e8120362e9c09e827b2052040c0468ff71c1612847548baf181230447e0901f1aa23dfc67d902ca03f2e9c76b8c3f145a351469f8c59177a2edc0af8891203e3dcc7b68a9d152a2a7c6ff8baf020626447fb8fd71c162344250811f1e8639747548f512012351c8108d992046382467b90070afa409280dcb8b0ba63b5c61f8bd91fd63f947cf8dcf16f2355c62c8e5b16fe30246088fc113c2404c80d8bd91fd63f947cf8dcf202627846d38d3f177a2edc80a80e71fee382c4688f43202e36646c28b690ce6361c6ae8e672032358280dcf6d203636da6b2d02b1ac940ce62c902f1ae540c67408b8b1c7540be7308a951f8d40b65608da120572c7c6b05029945a37fc78a9027952a3db2812ce371efd408e5688e98a04340246a38feb1fca2eec5db8b6909be361c73188011cce1a945678e0915ba30aa80fce3b186a34fc62c8bbd17762edc78a8db7020626446438ff71fae382c4688f43203a307426f8b9ca03b2a344e28eeca0372b247c28f89158a2b4c6508eed138a3612564d01313c22b24809897713c22a344e28eed17ce329c6508b431f0e35845638fdf1ab92b266c28ad302223e1c6b08ca3194235740618eed15923c0280cc48b1b3d405e56988bd1f094056809897713c22f9c3188ab91ac23e147c48d5d158e328c78050138aea0d24808cd611ab9303675b8bd71fde393461889e11fd62f4c5e68ae1187a3e1c0f08c0d1d62392a807ccf505aa343c5c24ffd97a62f347fe500d97762edc5fa8800a0171a946d8500997722edc73584b11ca1401e5dc8bb70d4a22d473550059d1e3dd2801ce3b1bbf377c0ff4a7994f23b3a800cbbb176e2fd441588009fff2d3c6cb8b491d9b36e452f8a6514d23b327fecaf51ff73ac46fa4ff99cba345c7314ff794de3fd67408e3a9fe71c5c7674ff195aa04ac6f84f9f9fd62f4c5e68f9e9fdf3fac5e98f631ebd3fb656e842718553fae7408c2e9fd32d3c5a48e47191205047674fe7953e2a744538cb9191629ec06082229fcb3b6c75b8bd317ae3afa71fcbf700ee38fa7f1cbc71be93f8650780631cf63cca7efc6730aea3c025bbcf1516ee316a7eecbd11d613f6e1d38f82965b17845968af31d622f1c71a4dd998a2376473b4fd99676110c7c188bd1b093f5e7528c35171638ea78fcc19182a3f047e84ec797f23b2c763845b065e3c7c5744fd59ede2ebc5d88fb50d42299a763cbf91d96116c7634b4596f22dfc62bce6118ad320e6418b449fa73a546424fd19b9e393a7e7cc3514d6048c7524fcd901e08447e5cc431d493ad63188dbe960f2c1c5858eb49f9336447704fc79ee636da7cdcb7f16f211dc1ff8fc29ab730446048d5b1f36)) (q (ReplayFast.packedGroup 6 0x33f45d29048a01f40c45bc8db720ae34448078fee97831a141ec8bb917762d2461a8eab1c762f045b68ea297c7410c81f8fff20823fac7f28c5917b22e2c5bc8be31f8e36dc7408dcf1eda38ec7e08c350e623b640ff85d31dae411a818cd571cb607fc76c9031186940fe8208a2d16f23722564cc872039365e0ae8c06a0873adc6d38ffd1a21301e2be9005a00a394a747ce8f1c2d3fce5a78b491fe53e966ab8fa51536301c8218d971702415c5648d9720863e94554903f1a6e182c0d084b9206a40e2564cbd91fd63f946e79043180e3e9455490411aae316475b8fc11592365c76c903118692b260ff8e5b1a2209ec7f78ac920512e065c0813d1bbd365e75b8da71ffa3442821d0571f4a40fc8218b7f152a2a5c8208eb7169e365c7b68ed31b7234447f789331ae9410e8218bd91fd63f946e78c071f4a2aa454a8a97153640fc69b8d3f2082355c62c8b4f177a2edc6cb8e631eda3b4c7e08db9150a3fe476c903118693fe60ff8b8b1cb638ec4a98c352052321c7768d410faa3f5c7fc8f0911a22e74705878d14dd398e5c088051bbf38ec6ef8e5aa0873adc6888da6980f415c6ba8c0703fe174c76b8fa51536410c5c58e3b207e398c6b38fef032e2ffc5ec8feb1fca373c5548d370b1229ac5c68fc113c240746508f8715a639125c6cd3f17722eec819901b171a2e445c78a191d4631141308cd518e9301e7d28a9b208640fc7318d671fde24947eb81970d0a0f647108bff17b23fac7f28dcf155234dc69f904118b22ee45de8bbb176e3b6461a8e3b17022efc6038c0f20423b044f08f67177a2edc6508c8f1f0e40f46214f67a03a3d9c6f380bb02063a0c81481351b61359e75b8d109cc7410c5ff8d2b1f4a2aa481f8d370c1612e481a9038a0873adc6888da6a02b410480a8c5897ff3e945548a97207e2d3c6cb8bff208636e47318fa51536359c5ec8feb1fca373c81f8b8b1c762aa482190591fae2a5c6cb8b4f1b7234dc69f8d6b1f4a2a6c6b38bd91fd63f946e7903f171638ec554904320b23f5c54b8d97169e36e46958d371a7e062408a8a6b209e40ec73390251ff2045c61c4e639fde24cc6ba4d6b986a30745428fc119263c245ce4c939a8215947768c8f14dd40966088c0917622eb47e089e117162a1456f8d37176e366c0eb8bf5204a3bb46498ca1191e30f47fb8d611aba008c6d08d011a1e0e7c6a885651ad62e546ec504f97722eec5db8b91171e413a82cc7d5207d410e820904297ff3adc6884d679d6e34446d3502593c22b7c54290251f0d3c265dc8bb71e113e96740903f16f241045168dc91f4a31647e390571ace2ffc82c8b79208228b46e48fa520ae2ffc6d381a11cc541667f789251b4e2f646db8d3f1aae3f5c82c8bff1b4e40c282ccc351db207fc72d813d04f63db46ff8a9d153e40ec6ba8c351db207fc2e98ed71fd63f942f98e6720b22e9c67b86a52011416680c8e0897ff415c75b8d10a0af3adc5eb90569acf3a045c58d671b4e31645bc8fc717b23fac7f28dcf1f8227846959041145a37247d2903f1a6e38ec61a8ed903fe174c76b8e631fde065c5ff903f032e30d476c81ff0ba63b5c8208a2d16f237247d28c591b6e3f1c1038f6d202e39125ffcdff19723e1c5668ad315b236647048bb3175a2dfc81c8b6919ba38b45ff8f4b022d398e8208a2d16f237247d2903f1a6e182c25c90352071363e6c7872c9acf3adc688503da07a359c70550419d6e2f5c8208f9f1ab61bbc7264fa59d6e2f5c82b8c591f4a2de46db8d571cc641647318da71db240c461a505983fe396c6ba90411ffe40fc499900f1fdd415e7cf8e4d1ab61bba731ceb71a213c2678480ba9f4b3adc5eb8fa51f3e39346ad86ee9f4b41045168fa516f237227d2cc5916f23f1c6db8fa51b4e398c7d28da71db230d47408b8b1c75398e0ff8e810ba62dfc76b8bd91fd63f946e78fc113c23ffc56f90411a5640fc69b8d3f1eda3024608903b1a2e1f548258fd71c12398c2258f31187233f48248ba51aea0624733505583c24042829cbad17662eec5db88e1173e1e0a7d2ceb71a21413e75182611e133a0c68b8db0973b2eec5db8b9d18393d9e5dd8bb71ecd40fe81f8be31e1241048278a9520a23e94769505197b23fac7f28be31b9e3ffc56f8a790e623f02827cb79207e2f8c8208a2d17b23fac7f28dcf18b23f1c6db8fc10e6237247ff904f16f231646db8be320823adc76c8c3517162dfc6888f6d1b4e2a8471d504f83fe174c76b8b7f208e3db2826c8090e2e088a825ca9f153a2d3c5a4820b05e23b3a824cbd91fd63f946e78a930afa22d481b8cbb2059410675b8e81187e3b5c2e98b8b1a2207fc6d38ed91c7630d2784cbd91fd63f945bc903f17c6373c69f8d571d6e3c247e08731208207fc74085d31cb63b5c61f90431ffe34446d39049152e2a6453c8acd15b62b8c81d8e091cce33dc68b904520123f5a824cb79207e2f8c784904103fe174c76b8c3f20863ffc5ec8feb1fca373c7e0873118b236dc5bf8f6d208f35d47228a871fe141162d286710445410e5168ed31b922a547d250419db230d48188be31d6e34446d350098afa2a4a807cc59169e2d2440289531eda40a454e8a9f1fe720247f9500d8a420e644598b4695272ee45db90051cd53c265bc8b7f20652f8e75b8bd71f3e39346ad86ee94f3) (ReplayFast.packedGroup 6 0x391a637ce811fad2bb67048a9393de2a4a6b2cad9196e30f272cce590c8a178c6b24a7998b23b4c53c8db6981b0ac45f34aa79b923ffa7aacf55154d2e066648f8ca03724cc7ff4c018ff237c26dfcf6d1da5363e3398b171436363a828ceb71b4e3ff46884d8f998e3c027d2ccc71f4929e67ff8ae3031229e26c3cb691056361c6c78dd4968f3ffc1318c3aa0872a348214c3b9ffe2b5453dca791ffd40560f78b64966b26a41fb8b349f4b1b5c7804bbb8f3e2eac74cc80f15730c8c6be4c05980a3962681cea91a06338c6d74c05881a140c6b2504d953a2a7c8264c079c1233dc6034f4396d61efc8008f4318092f0667b8dae952715f44078a9297c73fac7f28eb717b22f8c5e08aa91572415c6e78d111f823a6481881a117763fbc643901d1ae9355e290839918513a6674c8feb1fca2f645e08a9b1572355c82b903b1cce373c7e089e104563adc688900315322a5c5f18fa515c240546438cb9203229ec61d8f87187a345c70482231fde04140f08ba301820db45a390511fad40565e090571d6e34445548be3202a3fbc6df8d74a0a333fc8284dbf97822f647f58fe520ae373c8098fc112ee278474c8fa5203a27146538ca11b7e30ec7c48f871cce2d0c5638e591fbe30026abcab91d322f045548a9b17c63e947f58fe51aae40cc80d84b9170232e46068d75190e40745768c310f9e399a606ceb717ae3fbc6068c2295733adc6d38ffd1a213a666ba8fa517823a646438a9715322f647f58fe520ae373c7e0822b20323adc55c8d111536400c5f18bab152a31646b98bbd176e4074805878d1fde35041b681a1097240c47308cb91c1229ec68b822301823f5c2be90051ca6338c67282ff1b0231bc5c58ff695db32e46438a95138a2a347788e1d1e363cdc57689a50a1d2bb604f83bb0ede3fcc7c48c171b7e391c5a1858915da290c6944aed9a862bb411e4e999aea2f0455c8aa917c6406c5dd903117b23fac7f290571b9e405475b8d111fde404c7e089e11536400c80e8ca11f0e2b4c7224ff597163fd255cceb71b4e3ff46884bbba082316409e827b20512f065f18fa5208228b47f58fe518b23adc5ec8bc116f23f1c6db90571b9e34447e0897711220ddc5dd8fef157240c45d3813d04f63a047b68dff1d32400c7048cdd19ee2f145c58e3b186a3024608903b1cce40d481c8fd70d4a3f9c6c28c1d15ae2da426f9053200a2b3c6a388b51c460f4c6b08d5d1b4233046638b889fcf40d42f98fe6a0732a7c54e81410182088a81ac521073240427f3cc5f182e18c43399010978b31645bc8fc7208236dc5f18bc1157240c409e8f6d145a09ec6ff8e991d02400c7048a9f153a40dc7eb81410182088a6d4c08f02f20cc481650039dae174c5c590029d332a7c54e9018a06f115c5d38cf7206d3fa654f8a9d028203041114ab9a08231645bc8db715722dfc7b650378d4a301a55ccaa1178231645bc8fc715722b4c5c58e3b186a3b640ff85d31dae391255cceb720ae34445dd8fef17b23fac7f28dcf1f8225dc4f08fa515722f647f58fe520ae373c7e089e12026405a55ccd991b0a404c7c28ab918be075c6df4bbba0ae2f045f18feb1fca2f640d09031177640dc570903b1ccd40de5bc8bc117c62f647f58fe520ae373c7e09015034240c45dd89e11972302460890369c1736041e685651c152ad654f8a9d028203041114bbb97c631645bc8bd91fd63f9482b8dcf1f82278480a8bc1034240c48208db709723db46168d9916d22a7c54e8cb91d020db4115903f1f4a2ee45db8bbb1aa2061412f8f8920022ad405d8fe91d06345c6d88fd6977731645bc8fc717b23fac7f290571b9e3f044f08be3202a2f040d09031208236dc25c8f6d185a36645fa8bab16d232e4740836d045640fc7d28bbb176e2e2c5d98bad1812304471d8c351db207fc2e98ed71d322b647048cdd1b5202942b28bc51fee3f9c7eb4e9997b23fac7f290571b9e3f044f08c2d1b322fd454f8a9d197208ac5dc8bb71bda3a6455a8e771fd2238c68b8fd71d06385a74ccd47153e2a7465c8bd91fd63f9482b8dcf1f8227840af822b1bda3a6455a8e091fd215f47eb4ff59fea29aa751c1571e6e196462f8c170c6219cc74d4bc19d6e369c7fe8d109fe72b4c65c8f86a0a322d48024e2598f23892824cc8d1dd92f8e5f18d74a0273024608901297c72dfc5f15043991e1e347764be397c62aa454c8a95152e410c8208c591d6e3db47698fff20ae34448248be3152a31648208f6d1da63ffc5548a99152e410c8288ff31536098c7eb8eb720ae34444998fef03122f647f58fe51b9e17ac812903b1ccd3fce7f99028a09340c482489331fde254c7f99028a0932a5462c8bd91fd63f9482b8dcf1f821cc48208f6d1da62aa454c8a9714f22b348248bd91fd63f9482b8dcf1f8225dc75b8d111f4a254c67c8fef203a27146478c17167e35445c58ff7175e30246088f7f1ac21bf46ae8d8114362f02824cff320512f0671e8da097c72dfc5f1500f897e2fe25f1d043207e3ffc8208c591d6e2f8c499900f208640fc7ff8be304c6062408a89331a6e41045168feb1fca316475b8bd917722edc56f90571b9e34447e08fef13c22de47e38db71d023db47eb8a9d153e345c7f9904b1bfe17ac6d8844b102a3cbc6c68c0917823b640ff85d31dae304481d8e091cce))))) (q (q (q (ReplayFast.packedGroup 6 0x35446d48d8f185218c45768c5f18de34fc55c4fe9a0523fa480c8ca6982f3db46db89c5201640a47538d511b52305c69f86431bbd329e63790371c11355e5ec905116f240ec62c90411b7e22444bb87a716d63fac7f28dcf1b361a4c36584df1cce3fd46378d57194e36dc7b682b118be2f9c3398961185201746e286d91bdd329e6ab8b1112ee271480e8be7194e1eec7d08c2894f33fac7f28eb717b2344481d8e6716222b5c3908a791bd536fe4488e1d16d62e9c5ec8feb1fca373c8288be31d6e2de474090332006344481d8fef1b3639145b4830f1b0e399c5888dbf177e002c7578d1718c52efe70e8be3175e3df26c3cd9b061e2da48288e81200640cc7228c592082057c70e8ba7176a2f8c5168bd316922f344fd8bf51b0e2efc2b28ff7208636dc7b68a9d153e2ebc5d98f7d00163aa47578dd71e8a3d247a584d91b4a3b2473b8cdd16ca07bc6a38e091d42408c6248dfe9cc7357c7318dd49ca71a947294a799fd62f4c5e681251f3936fe56b8feb17a62f346a886b3081a140c615902d11aa3e725b5d02716d636fc7ff89331ae9409e5bf90269b7f2dfc6ba9051204e3ffc5438bd91fd63f946e78b791d0240cc6df90031c8936fe8138fff208231647e087311b7e3fc47e14c058a42340e1e98d6895db190c49d8c5e96d72dfc75b8b6b1a223fba5b5cbd91fd63f946e78fc11aea2dac8138fff15da3fac7f28bd9031240ec7334b6b9b362bb470e89fb16d52bb65bf8d751b363adc5768bd91fd63f946e78fc120a2409c7ff8e1d20823fac7f28bd90e62340c6028b7913f63a048198e67200629e48238f6c95db34447f74b6b9a6e41448138fff1c3a410462c8eb716d638745d49051204e3ffc8208a2d18b23adc5508a9520062de48198d111fde28cc637904d15d92dae7b68d111fde2dac7408db7150a324c6ba81d704c6402c6378f1519f2203c6824d0397b23fac7f28dcf1a0641448138fff208231643988b791d0240cc801903b1cce2b8c53d8db7208e3db2681cfc120a22dac740900320661cc472290271ffe410462c8dbf1b6e3db47f88a871ae92dae70e8ba917c62dac3df8d0304ee4002813d0411da6409c81f4c3b9cba002a576cdff209633e45764dbfa0822a546df8c3a9c3b35d475b8bd71c3a2c845938f9f1c9a30a43774e1d9c3a3cbc828903120a625dc4f087311e5e2f647f58fe51b9e2de482890312082316480a8d991f8e2a6c54a901d138a400c6538ca1190e40ec8098b7f1cce3e1c7c490331eda40a45638acd15b23b4c7ef8e091b7230a467e883f1686365c5f3841f18dd38765ec8feb1fca3f046e74a8d951a2b4c7c38f85194632840888e1d1dde3a6c58b8f029b73406c6dc4fc7a02a2de462c8fc720a23a048018e44a02b27847978bd91fd63f946e7905120622b4c80a901d1942404c7c3501593c23cbc5ec8feb1fca373c5bf9014968f35bc6aacd551ced405662c8b791b6e414481890411eda404c80b4f2f97b23fac7f28dcf1f823cbc5ec8feb1fca373c828903113c240545888ae1168e414480a903115c22c444f08bd91fd63f946e78cab173a3e1c7c28dc7022230a2655c9e116f231646db8b7f19552d1e6cc81d711562d1c7768b9d1b912d1e5bc8c591b6e2dfc828903115c227848208f6d173a3e1c7c28ca309163c046144dc999423e1a655d051206241047b68b9d202d405680a89e11e5e2f647f58fe520a240c45f18eb715a632ac688903b1fde399c6e48a9b151a2dfc5a38d9b03ae324c7768d8719423f325a3cbd91fd63f946e790511b92410c54a90310e622de434283d9208231647b68ed31ffe2d1c6378d9b03ae402c812902899572de45bf9032a02b2dfc80a4fcd9aa23e1a812cfcd2049372669b8b79208228b462c8db71b9232ac7ff8b7f175641448188ad313c241047408f6d200622f47c08cb71c12366c5fa8ab4995741441318c6f16fe41045168b791b9231646db905120622b4c4f08e811eda400c45e8c2d1f0240a48258cab1c122e945494f2f97b23fac7f28dcf1f823cbc5bf905116f23a0481990031c89371e3078a8d194632846e38ef0993f32e47c04f2f9e5e2f647f58fe51b9e2dfc64f4d67894e3e7264fc89113c241448188ae116222de4661904118b22e7480b8f851f0e35a47b68c9f119e36dc5468ef8973b07844308c289e5f2f647f58fe51b9e3f045bf8f2e9e131e346478f1a978b2ee45db8bc49ff335ec7bc4f2f97b23fac7f28dcf16f2414475b8e812066400c688903b1fde399c7978e449cc711fc5784db99ffe2b7c53d4ab599ba2da454a8b7920a22f8c8208a2d18b22ecc5d68b9f0392318c41f86a51bfe2ad46375015a0a22de474090031c8a40ca797cb7920a23a044f0873120622f8c8208c5915a6366c7978bf520a240c45698b791d02400c81989e10e622f8c8208a2d18b22a5482388bd185a37247ff8f811bfe2eac5b48cb71c12337441f8d6f149a2ecc5d68f0c9e5f3db47698db7151a30ec6498d871aa221244c98f851f0e044465d8d611b41324e5df8e3b1925361e5b48bab17ea20ac5a490011b0e09dc3c18d891e5e38446d290151d91377e55c8c6e9983137c80250538be61f3c5708b1117b23fac7f28dcf13c222447c38f851ad2328c5a08fdf185130763528d7c9fcf07844308e9aa0732ee45db8901178b203c6d84d299ea6) (q (ReplayFast.packedGroup 6 0x3a5c6348ebb1ef129ee6da8edd117a29ec6618cfd185e3b6c35f872914163cdc5838fff1f0a3d947b78fe70d4206346d68a67174a350c1374a7b9d9237c47e78d37126606247308a7b101e324a53dcc19181239f47e08c151db637f453d8c19182a2bcc57a8c7294f735dc0148fd316a63d945d28dac9a0b2d346238fad190229847598ed51c0e3eea649cddd1d27112c74e8c13167f00a47734d3d926637c26a1ce971bfa2d4c72bc02917b52f0e71d8a6f1aea12fc00582a501223dfc5e18d511cae350c2388d3d18893c6664184bf1e72027c5058f191a7e19e45fc8b3f1ba63a4a826ce9f1697337442781811d2e3c3c7bc8d1510b22d2a7a0cd630016291474b8dfd16a600a47a04dd59d3e213c0c08dd51cba05cc78f4dd599ba213c0c08e5d1e96245478f4ef59a3a27ac3508c451ede11c43ef8ef49fa72c8c5948af91fa539867698e609597055c1848f8f159531266fe8e1aa04711dc7c04ea194ba29847598fb51f6220246354aa19daa380c5508b4496cb30446e24ec9822a12a46f84bbf99e62efa7a4cd3f0cf22fe4665902c9e8b008c8084ebb96ba3aea5dfc6a11d7537be23b8ff09ab7150469f8e469b8b30646048dc515da356a6e2c3cb0dde37147264ddf99ee2d4a6e2caf91896373a760cad71d82224481a85191b89329e3e1874d1f85386656a8ec111221b3481a8dc5985637145878b0d07a6386255cccb112963b0a62bc247056e315a76ec47707fe315a794c5eb179539f65908b271cfa3b6c57a8af91d7e393c7944fd39fa63b72576cb23165240427f4cb8b1d0238ea5fdcbfb1e1d2fbe07e80851f853ab67b689871b6d410657a8e4a9f2b0e9c8208f9498433a146104f699a7e30d41ec83450ae63da462189eb19b23a7a749cccb1d2536f671385d29f5b3eb45348dbc9ce73c345fb8f109dbb3b6c76e8e731e532f1c6fc4f1f89ea387c6098b4a9f6307fc2e98ed71f523ec47594e25918a29147128d62a097412c5948f1e9ff32da426f86a51ff233126e6ccf71b9a3e5a6c6cf791b9b0ba460d4c1797ea3c3273fcbf51c6d2f8e13d8be31cfd39867af8e6115ea3c7a6abcb69061e182c631501996d209ec81c8be39d5e33e40058d629d4f07844308c28a08b35740118da09d9f12ec2208ecea073137c631504b982a30446048edd1e3e32145918e9496ab23c41548b549d8b2fdc3148ec49b0f15fc5af8e9c9e2f3c5c5368eb31f6939866188c191c9a392a7a1c1e118513fae5078ece99af33641088c52954f2fd419f8e769da72bcc7254fff995e3e52725cf5f0bc23d8c5e38e4a96332c6458e8efca07f3e04820c70f1f053eb67d68dbc98d73eb46354bc59aea2dac5e29041155240fc3788ffea0832dac8208c591da62dac8208a2d152a15a45534ed39eda3b4c6db86391ffd2f165b5904118b23adc8138fff178a335c8138fff1b362dac69090411fd63f9462c8d7317b23d0c7308d9b19ae409c7ff8f4316d634848208feb1fca31645ec8aa108ee400c8188b79206640a467c90572076373c7338fc116222b8c0c488911b0e31bc68b904b120240e4704844b174240147548d47180e36ba730cf6d1cc23c5482b903b1b9e399c7e08b1115c606244488b791d0236dc8018a9715320ffc8188cf9208a31bc4808d17151240e4111844b04163aa47048ba1200a3a9c6a38c06978b2f145b58eb717ae1f0c7f78e4d1ab61bba5e2cf6d20ae34447f7874d16f236da603cd5118553d0e5b58d21208231644158f4310562dac23b90311752301c6c38c6e9e873db478a8f431b6e0ffc81889fb17523a9c0058e5d208a31bc68b8bc49e872dac6908f4299af3adc6d38ffd1a213d0e66b8f42980f409c5b58aa108ee2de480190312066345c8258c06a08b31645bc8db7152e2a64822500b8fe640de58a8f8c9b0f2a7c54e90449b7f0bd47764b6ba0ae2dfc5b55051907e3dd270ecb151f452dae6ba8b6b17b23fac7f28dcf1c3a41448208c591d6e36fc5bc8e812066400c6888fc12076361c7f785f3108a107c7338c6f206e382480590511b7e3adc6888d871fde107c6378bd920763fac7f285f31cce38745b58ba717c633e419190191d5e35bc6cd501980162ebc6b1500ba052402c6db8f6d153a2a7c80c4d8797b23fac7f28b792066414481d8e81200636fc69b8e1d16d62e9c5f1904118b2361c733876518de355c8148c1720a236fc5ec903b1fd63f946c38e6711863fd43b28c6f1c3a2dac5d38be30d4a37340058eaf1602366a6e6cb6b1b9a2da46cd4dcd97c62dac70e8ba71b7e34dc8288bd920763fac7f28d871cce1d9463788c31fea2f4c67b86a51b5e37346318d7d0e06044c6c68f2917de3ab260bce09182e3db46db8a971532406260bca9f153a40626abc323101e35f45b48d9a9b0f2f647f58fe51b9e2de47e08d8716d536fe5ec8feb1fca373c6df8fc09f3b3fac5e98bcd024a3e726dfd05117b23fac7f28dcf1b7e2de474090331d6e344481d8d571cce305c8018e44982f2c444488feb17a62f3456b8c05185219cc7d08f63199a37e26abcb6b17c6366c6ab800b1d5e345c6b74d5796d6366c5b48d5716f236fc4bb8e1d174e2f647f58fe51b9e41445f1904118b2305c5b58d9b16d2355c8288b7920663a048018c59208236fc70e8a9d153e3fa44bb8e1d16d62e9c5ec8feb1fca373c8288be31d4e) (ReplayFast.packedGroup 6 0x311c7d68c610e922e2c71d8eb31daa35d47518b8b1c76366c69b88bd15a61a4c3658d9e9d473a8c530827b1b6a3acc6cd860b04f634847dd8c1518122ec45d68c1917661d2476a8b691e6e390466e8cfd20021c2c6ee8f2f1e1a19e4478810b17ee2fea751cfd7083e11047208cfd1d4634fc1a28573188a29bc4f58cd920993e167c88db515a622f47c28fbb1bee306460a8c09175a2ecc3a48b8b1c763b5474d88bd185e3b6c7b28c850e92319c5cb8bab1b3636b418784411fae203c6d88d011cc635fc00881c91b1231a47418f5109b23dac53d4db1962232dc56987491a3e30bc4078e8d1afe1c0c0088e6f18d23a0c66b8a7b14de2d745af800d1faa3a746d8894b1a8e2f7c7618c7d1bf23cec7ab8eff199a31da633ccb715a630bc7908cf31ede252c6c384411fad3a6e7208cdd174633f474d8bc3002207246c88c6720a2366c42c8b691aee2f745cf4f859cc2315c6828f85181a3b547018b79185e398462b88bd15a6302460c8e7d182a3f4c76d8f65190a34147c283091eb2055c7e0904b1c7611047eb8da31b5a2eac60a8c2f1db630647b28d691daa380c5bc8c571e6e366a606ce41174633f46068ba3182a35a47009000981b3f5c20f8ea31a7e0d142b98c4514de27ac66c8b4b184d368e5308f229d370c3c6cd4e019b2200445e14f6b9bc22d7c6af83271b61398e407830f0e922d5c5ad82cf184e213c19c89271c1a39747a88f2709b236c46f083271cc53a3658887491a3e2d5c5ad8b59059e309c535884f06721c844618e5d1e9a3a747ea8d4712963b0c7468dea9b0f34043a480dd101e2f0c0088c691d0629ec5af8d871b62351c6968bdf1d8637e479d8b1518ee33246668f6a9e4332dc5698c2f1e421d2468f80dd101e2f0c38180111cde31a47418cd714f629bc5ae8b5f001a3f5474e8db11296351c5ef8ec31bf23cec58a8cd118ed3c862208fd69f232ebc3a48cf9174e358c0058e971f223c845d387492032366a790c4411fad3e466338d9b16b22da45f14f23962217cc61584a71e4534161a485751d293cde5b488bd15a6330c7dd8df7185e3b6c60c8f650e92347c65b8f8102ae0c2426b8f371a0a3d5c32c8f911e4234641678a6b0b120ac45f389610ce638040a68e9a9f2333143818011039239bc7958c691d0639e47088f5114ea3e446988c151812351c5aa8bfd14de368c25f8c0d14d63f3c5538e171b5a18a42538df89f232ae47b78cf31f7637dc60a8c9514be3dbc7c88fd51e3a348c0378cad1d8635dc6a38ec4981b16246064d699a6e22f4569845707ca367e6d68a6b1622367c3e78721184a35a2555cb8b14c23acc5508e3b185e3b547018b4d188e3ec47d68c610d0a0f647108e270ba63b5c61f8a2d1e722d946ba8f171912345c06089c31fae2ebc60c8c09182a2d147dd8e7d1bee39045d18fd315563f5c7e08c2f1832302473e8fd31e722e8c68b8b8b1c763acc5b28d751a423d4c79c8ba3185e30646048e7d1f8230545d88baf1fae2d9467b81a11a86398413790011b2200445838cb31ede06345338b571ff2366a7a9cdb5197230b44118f531c5a30b40ab88bd1a4230bc1b68c709c5b38b46ad8b691b35356e6398ba3182a30646ad8ce519e23dbc2a08e471a7e3cbc6e888591b3639546bb4d5b974630545d88c19175e350c800826f1bba36440088cc516ae2d6c5ac8a671d26356c7b74e2d9a4230545bc8c19185e2d947168e61022e3cc474b8f191ded2aae7a08db51972229c61688bd02ae208c7a98aab185a055c45e88a7185e03746384aab978600446c48d9115563bda7a0ccf71e812aae7eb8d171c7634fc18b8e931f9e1fc40588c4500fe2aaa639cc15032631ca797cba31bba3644749801116b63312694c5411c8d3bde6c68e470a823dba638ce611a0a31c2583cfd71c762c1c5b48d9a960f34845d18b07198a2e8c67b8d4304de34645ab8b5b16b20b3c5338dcd14d63dbc6ee82b10fbe15047498ef71a7e34a278ccd3f14323c62800cc1516a637f4639c0291aed2c1e26f8d9a9fa730546048af31fa537562f98c2a98e30f9463882b114d53c6662287f11d253bd65e88e1a98e3055c69b83e51d4629ac18b80b115552f0e6318b691b3536360c68cf11b193aee1378c7f9cba3a72750cba70bb633dc6cd90390392362c5d78d629e733ce47508ed91fd230d2750cea114c23acc7d88e8b18fd3ce679c8ed91fd230d279ccb4d188e32047d88fac94f705bc4078c269d433a8476c8fe9186934161a485751d35313e2388939189d383e76c8c431c42383c72f4ea1969a311c7d88fad190229747508c6b1a0a2d346238fb11f5a32045308eb3154230bc60c8c091cfa3eec6fb8ed51c062d147e08c1517622de45d78b8b1c7635d45458c9518c22d9456a812b1a2e0bc43388a7714ea39047eb8cfd14f62d346238fad190229847598ed51f76390467e8fd702562b5460a8c19175e30bc6ba8a8b18c22d945d08d430016358c63c8d211cc234f46178b4d188e3eb46408a611d663b547208ba119fa2ebc0058c791cc2358c7eb8c61171635d479c809f1d763364085852717853aee76a8e41174233f45d78b4d188e3eb46308ebb18e23b547208ba11fae04ac6178c19181239f46fb8c15175a2ecc5c58e3b169a311c7d68c611a42254c73089331dea3c646cd8cfd1ba93aee6b1800b148a))) (q (q (ReplayFast.packedGroup 6 0x3d7c8208ed29ce7372c63188591ce62932769cfab1d4e3b4a74acd2104f636d4794cad31ffd395e67e8d1f1ede392c0c6826f18833a5c6204e4b9ede06347ea4f2d85361a5c6348e83152a34745af8bed1d3a327469f8bf8952b29ec54a4fcf94ce39bc7e7826f1cde3cb472e89271fa229ec7698e4b20593f3e4938c5d14dd35368168dac9c67347c69386a11c663f54613806f13fe3532821ccb715a2330c68f8ed51c063eec6fb8a8b192a27840af8e7d1ffe3e045a28f6f191a410c7768cf314de26246898ef91a8e278c7615019974e4062535ca611d663b547018c19151632544f08d2104f6182c6da8cc31cfa32dc6b28b45191a3bb480e8b190c1e30a47694fd7986a3b647d88a5d18d63f5c61a8ed91f6229746358ad514c23acc76a8e03170e2e0c7d68c611f7637dc60a8c0917622de460c8baf15160a6c4f087311a6205bc1788e4119fa29ac7598ed51c06348476e8f411b6929ae6008a6b1f9e29dc53a8e8b0a2a2d147f8893303ae395c67e816f186a3b647598f2919fa05bc69889531d2a31246418c929e5336d47ff8f6f0d4206345338e6f1e5a07cc7948e929caf3d046da8fff1ede1a840c68a6704de3a5c6fe8e571eed3f5e3388ea49e832e847a04f179fd230d476c8a611d663b5434283d91c423a046178fbb1c4e174c76b8c3f145a35d45508b651e2e03047eb8e0714c230d476c8eb31daa380c5c38b831f623eb46308fbb1bee29744f0880918d62da42ed84df1d4230d476c8fb114ba29847598ed51c06202463584df170e2e0c7d68c610bb632247dd8df7182a30245d68c1917662ebc64a89e11a42270c7208ae51746348426f8b8717063ec47d68c610bb62da47598c15176230645d789e1045630b46da81a119ee350c137800b05ee3dfc6ca8b5716b23de45338f2f1ede34fc6944d959746337426f8b6918122eb45d98cc51b2a293460b8e3695cb2d14572901d200e410c53782a918e62e8c66e84df0bb62da40d08cf71892350c3858f2f00160bdc78685af1cfe3dfa639cdb519722c645698c191ffe30f47b78c2919e206346398ed3079a38ba750c9c31c822e8c7508c631b6a00445698c2d1b222d146c689871ffe3dba659c987168934a66598d289af72da45d190391af631227a2d02d19763e1c61e8f449f47287c49f8f109c97392c58a82e11f4539f65688cb7117a3e0254aced31e92309a74ace9119fa05bc4a98ed318923d246494a9b8896176c22b857d1d26059470b4c0195aa04546004aa1990a2a8454d8c2f1d2a2a5460c8c091cf92a565508a951c86298479c8fe9186a3b647598ed51c0d3a565c38b831fd23a546304c85970e2e0c7f48e9519013f4e7d68c809d2b30d47d68ed91f613ce679c8e950e922a8454d8c2f1db62a547218c8d1aea2a2c5308b65176630645d68c09182a3fa47e08fd3186a3d9476c8c851d663b547018d051f2236d45548e611b362da41878d571e722d945508a9b185e35d45458c8d18123f4c60a8c191db63d946428a611fd230d476c8eb31daa380c54a8e431d2a34147c88db51552398428e8fc12096366c1878b6915a61d246fb8cb71e422eac6d684411fae203c7b5880f061e398c6808e8c9ed735fc00881c91b1231a47418f5109b229ec7e88f6a9aaf390466e8ba319fa372c6ab88591aee2932790cad3185e3c8465b8cf31ede11044a58d871fad2aa65548a9b138a2a32682cc1518322a6c6178edb1fa63d946428c091a4209ec3058db51cc234144e28f1a951b315c6828f1b9e36135c5464e959fd22a8454a8e430d0a0f647108a611c4e174c76b8c3f145a3ce461a8ed91d663c5c76a8e071d2a305460c8a9b185e3b6c7e98f65190a298461a8ed91d663b547e08c09175e32346ba8a8b192a297c5b28ef5186a3b640428aab1b353bd67308d9b16d20c3c77a8ba7138639041218cf71af22f0a77acdb5130e3bd26bccd791ac53a565308c351db23acc76a8e071a42305460c8a9b185e3b6c7e98f65190a298461a8ed91d663b547e08c09191a35d45458c9514be2d946cd8b69155639840d0836d1b6a3bd677a8dad17562fd474a89c3018239047eb8243175a2ecc54584d713863c247208a6f19ba31cc15483cd173e03346fd4e9595a632e45728c3d1fe63ffc74a860f166e3bcc64c8ca89deb2b4c54d8b111dea055c18484d71fce3d6478d860f03ae340c74a4aab982a306454d8c2f1db63f4c7b28c851f8230245308eb3191a35d454589c51e36030426b8fd71556137c2ed8b691daa2eb45d98ba71386390466e8c7319ee40043858ddd1b223c3422580110d5238ea555cdb51a0a3fca71dccc516b6385a77acad3197230f477a8ff295432a8476c8fe918693fb658887651fd93f4633c8df3184e3b9c5af85fd1d393bd60f08e94967f00446c48d911ba2064c59f4aa1954229847598ed51c0e3eea6bbcd7717ee3c32769ced31ebe3bd47e84aa194c23acc5508c2f1db62e2c71d8ed51c062d346238fb11f5a318479c851d16ca35d4555874918322eb45bc8bb1181230547e08b451f763f4c73e8f65209632147c28c2f1812306473e8c151fa63b6c7b28c8520963eec7e08a611d663b5479c8b651aea348413d860b1b6a39845698d05202e055c1848f591d462e8c5d58e411e4636b2751ca6104f636d46909017185e3b6c60c8f651f7630545d88bad169a) (ReplayFast.packedGroup 6 0x2ac456c8cb71576330c75b8bd917a62f3482b8d111b9e359c7e0815f11223b0c6ba8e4516222d3c5ec90571b9e3f044f089e3173a3e0a5a7cef911562e746155027a04e31645a78b4918de2de45bf8b631d9e2a6454f8f7d9eda36da75ecdc51b4d2d1e5d58bf5168d35f66be8ebd1756345c5b58d21175e2de45bf8dc51efa002c7578d6f1b353af68188dc51b4d2fce58a8bf29efb2dac6908c5917a6358c7be8cf913f640a45f78e1a9afb2ac46be8ebd1b362da45dc4ebda06237146d34bb99b8a369c5bf8b79175e345c5b58d2118b2318c5dc81c918de362c4aa8d6319f240a26becba7206237146d34bb99a2e2dac6908bb917a62edc5e68c631afa00447418f3d1c2e132c75e4b8b97162bd471c8fdd1d622f3c80f8b2c9daf2e2c5964fc3987e3f0a5f7cc3f17dd3ebe61f8fae9acf359c6174e1b9c3630ba823ced7208d3fde5c58ff6a05330fc8144e35971638d2727ce671c9d3db661f8f6c9c133b5c7044dbd971638e26ffcdbd1bfd3e6e61f8f9a9da33b5c7684e459dae39126e7cdcf1c9d38567278dcf1b52399c72c8e14966730fc62c8b7920512abe5578b33182240b2557cc0915812ac676b8e0916fe2de48194ead987e2dac7568c589c3b292470e4fe592a63f927b2ce6b120e341a71fcd151c7d3fa65fa8fe89f4b2c3c7d24bf399920b841c08f8c95732b4455c4d0d9a1a2fcc6ec4dbf8e9a36fa5f3cd1517cd3b6e6ce8d9a955b06846d74b19901a2fe2821ccd1161a2214535c1251f19392e37f8fa69faf0e0464884bf19a22fe278bca491e2d2f965f28e049e2f38ac72f4b6599fa3dd2807cc91001a332c457900e9be7176c6f94aa199fe37f25a8c2df1d3936966d28b5118c52f865c28be118a13eee0608fb2989b09ec66c8b298e92314a57ec1ab206d2bee3a4860b17853e9e5868cc91f4d2bce56882e115713f9667d86b31b5d31ae6ac8c6a965b38e42f08b2d1c9937e66178e49190a2f346fc4e4f8796393c5e78c2f1fca32147b18e489c9f30bc7f28c851c920f2c5798e4e96c729947e2cc3f1f8936f65168c3f9dae30fa617cc2f2007400c6de81b503c6224a6decdbd01ca141c4494dbd8aa61a040da5003a00636f42a98301036936f6072884b1125400e0da857b1125409e8138c849daf29a41ec8e211dae400c6e28da6a0073a048014ed794e236f476b4a699b8a17847408b8b1c7137166088dc494cb299452f8a0f14d22d8a538caf714e232147248afb15fa2ca46888bc70bc237d2594cafb15fa34447b14b2398962c8c5948c2898972be46258af31b9e0f2a579caf31d6e31346424e8f969a311c7e94dcd85be13d46e681931d1d3d7e66f8bf71e953a4673589071d392ade5e38eb097cf33647874fc3856e091c7e14ccf962e333a82acae1187a41547c34ead914e3ab27a1cae1187a3d0c7c3500793c232e45698c2d1eda36dc4c39007187a30a27e4cfc91ba13f6e6578fda9c5f3ddc3858bad1d2a38bc35489f31e192b8e57190351be22adc5f34ec79d223b1a642cc1119093e566578f94990b2dfc6424f1f94f624044078f1e9fd320ac73b4f1f909e060472e8f1e990b32147f48d9a9da7306406e84571da63d7a61acb151df13fa65308fe9186a3b647598ed51d023eec5508b651aea3c5c7eb8e069d2b2eb45d9891502e63c327ebcb87170630d476c8fb11f5a31845308eb31daa30bc7dd8df7182a2eb460c8bb3175e27847eb874916d23a546178fd716d22e1c5c18c351db23ec47d68c610e92347c5308eb31daa3eec6fb8c1518322ebc4f084df203236d47258a75186a3b645308baf185e3f5c5c38b831f623eb46308749203236d47598ed51c062de426f8a6b2086315c65b8ad119863eec6fb8c1518122ec460c8c9513c220bc0af8b19155a305464a8c351db229845d78b8717063ec47d68c610e9240646da8cb719862c6481d8eb309be30bc535904318323b6c5458ad116e23d947dd8df718122ec44f08697105e057c5588aaf15663e0c7e88bab17da34046798f6f12962ae41a38c3712be12446a64bed93c232dc5688f83192a330c58c8c2f1db62a2c5b88f651a62347c5308c351db23acc14d8697105e057c53b8bed1db61a847e78ad1105e057c691806f1d860d1c4af8e671d7d2fb67b7894b15722fb41a38c371a8e327459e895f0922344c6b08dad14de35747ec8ec69fa3137c5b48749182a2ec460c8baf18c61c0c00881c91b1239bc7958c691d0638447e88e331aa22b4460a8c090d2e20bc0af894b15720d1c61b8d471a92257c2488e651a9938ce7b78cf31c652ab65a28aad152a34046798f6f12962ae41d38a771a8e3e0c68c80111d063cb45aa8a6e9a332ebc3a4901909be2da46048d6f1afe346473183471ebe257c7d54a95992a30d476c8a610e9240646da8cb719862c6476d8a8b15a22dc47b284df16d2347c759829b13c220bc0af8a77152a137c5b487490d423ffc38180111b1239bc7958c691d063f447194fff9afe2d647e74a959ede252c55c83a71a8e3e0c6898a6f1e5a00446b78d7f1a322d5c5ad8347152a257c4278dad1cba3d2474e4e4b95a639045d18cfd1a86213c1378e4b195e3ffc7ca8d211af6372c5ae8a7a9d2b3a942208e4119ba2e8c67e8e571d2a39cc67e8ba30e92358c5f1800b16b23102739cdb515a632bc1d38f951f0639cc60c830f0d26)) (q (ReplayFast.packedGroup 6 0x2abe5578c4aa0ab41546254f459e8a312a576cc4b16062bb47604f499e92312a70ccc4b16062bb470c502da05a312a614cc291895404e8098c4aa06b40d46254da99b52312a81dcb0320752b065608c4a95ff2c0c57f4b3196062cc27e0cfc118953bfe5818efe9b4336846254ac9810a2b2275ac6311d6a211462f502b8c1e331c8154f7d96f22dfc7be4b279606008c0c88b309b9f176c5d3903898972c0c3778c4a96072c0c6e78b27164230a2631cc63061e366a69eca871a7939ee42c8f7695672acc7c34f079a0205246284ab395663e0a6c0cd811e0e308474284eb1c2536be13d8dae98ab315410582f11cf5412e54387c31a7930b62c582bf1c092b3e5678bf51df22b847274c31986227846164fe39ede2dfc7f14eed986227845698cb9130e3bb459d8f8695f332ec72d4c6d9ee231b457c4af59862057c7dc8ab91edd3ca661889e11e51408e65781ed204530c66188af520953f2e262871d1f9536be5d38dae9ccb39945cc8e309b572e944ed84f51b5639da724c60b137e2caa610cf071b02308259fc70b20a13ade75b8b3e9f473adc7d14a9b9d6e2a6a7a0ceb71e81350e75b8d429f633adc7d84e939d6e3a4a825d04b1c913f8675b8fe09e673adc7994f3f9d6e3cfa531ceb714c532167b08c849c4f3adc7134ee79d6e3b9a6c9ceb71b253c4675b8f1097b73adc5ed4edf9d6e3b7a6facdf51909334e75b8cd29e173adc7854fab9f563922759ceb71d6536d675b8db4a02317f47264d2b822234aa601ccc917112df649f8e4c9b770aa462e88f1179624046fd4d2b961a34aa7f1cdf71f6d2c960c98e4c965f09ac7264bc99d9a318280ec2b7202d32366468247203938d65e48e3497ab2f546424bc9990a2f245978b251fc52dde7b98f151e262ddc5be8dba9b9f1bbc57a8dce98db12e421e8fb6965740bc6354b258dde2c945958c6d1806302c8084e899d123bea57ccd7318d52dee718882b1b352df65be8b7b1fa52bd66428af515f22f565e48fe39c523f8c7264c4b9896373c5ea8bd11c992af65e18c6a9b5736ac6e84b8b971636fe5928b2b2021323e3c68c8f17f131f619f80cf1c61338e7028c510926338c6104c5598d63eb4178820b18a938be66e8bb31c5d34ae6958d4b18f9373642c8ba11b99402e66481ab20152a165428dbe9f2b2b4c7ca505199fa2e8c8284feb9cf63faa585cb0b15793e3e5858f8e9d132c2c7444a919522326258ecb1d1f252c265848ae71ce12fc65f88b671a652bbe5778b1b15d139367248e4d1ec538a672685e094e33adc5388a691c51299e5d88baf14ce37025fec16f17f934362928d0c968f1a4c5a34be799be2f9a6f9c4df1be53b265438ec8a0732da481c4c0595ae30126dfcc8f1b7d2ab65d38aac98032a1c6004fa1961e3e827edcad31fb52dde54e8b769f2f2e847cb4a9d953a2992576caed189540ee60a903a95fb198c57e502fa05e35ca71acdbd156e38d25e4cc8517922f3c7fd4fb99daa39047dc4e499c9232166428eb79d6e366a5b9cd171ee937fe2be8db6997732ec0c88db2951f2a3c7864a9d9e2a2a5c54e8dff16e63db275bceb7179a2fd48028bc516d235f45d18cdd16d6348462c8bb3175a2de45bf8dc51e1a369c526903118c63ab441f90289d6f2f345fa8bc516d235f45d18cdd16d634845da8b791d6e20fc5bf8bef20ae27ec5e0800b17663d2a75bcbb5179a2fd45e28b691afa2e8c66e8b6b1a4235bc5268bb31e192f365e68eb717b22f5c6118e4f1f3e40ea802cbc50d2640125e2cb7f1789415e82b8eb717a6344470d5005a0ae2f345ec903b1c9d2f3682b8d7d16d634845e68dc51b4e2de48028fef1b3635d45bf8bc517462da41878c091f3a1d946378e990d4a307481c83cd098a00440e48eaf19b63e2c8194f9d96fe37146d38bd91b9e3f044488d7d178a2e8c7ce8d6715ae35d45888d9b200a3fbc6a58b6b1a422f4c5de8bb7185635c46a88b9d18523d8c8188b371bf22f0470e8afd0dfa3fdc7058c6e9acf39146b34f9d9b3637148028fef1b4e3e7463789011afa2dac6908b691ca61a942258d89207140ce6be8cdd18b240a45d68bb11d5a370c67b90309ca7369c6be8d471f3a394c63750079f8230fc8035005a00a2dfc5e25005a00a2de45bf8e45206540165bc90051b362f646e78fc11afa2e8c6e28da716d6348441f8cc11fea37146d38cc118de14645ec8dcf1f8222446a58a791ae93fd67fa86cb16022d946d38c6f1afa20fc5b48ba31a962dac6908bd3179a318c52680111b023cf46198e3d1fee410c7b18df896cb00446c88b64a00b2dfc5f74cc19b8a366c6608d7d107e33f45b48bd91b9e3f041bb8ba31b4e137c8028c1d116a34fc478900d155e3fdc6658b89197640c45d79018998335f441f8cfd1746369c6a38f9d198231ba5f7cb6b18b22fbc8144db793de2d9261acc97186930766be8ba316d6348460e4d7d9afa2dfc5e24ffd831230aa6becd7d1ffa3adc6888da69afb35f46db8ab11a62409a6dbcc6f09be366a6becd7d1b6e2dfc5a78b691b352d3e5a78d7d1d7a2ac48138b6b1a422eec5b58eb718b22f4c82b8d111c362de47e14db79b6e2ccc5b588a716fe3db2599cb7f166536de5b58c591e2a261c5bc8db6969f2d3c56c8b7916fe40ca5a7cbd91c9e2f5c75b8c231f3e40ea6b3cb7f16f240ca56ccd9b1afa) (ReplayFast.packedGroup 6 0x3a5458a8fab190a33746028fb91cea30a260dcc150e920c3c66e8ba319fa318c6e58703149a21647868bf71b252cc67228b7916fe388c7db8a611c0e3acc76a4b399c6a3f046c28a8b1b32325452f8a5d19862dc477c8c3d1f0e3e0459c898903da2cc477fd0491dd12bfe71a8fdb15a6330c0f0886115e23f0464a8a611572129c5398b7115fe3bfa81fce35207d32ce4538cb29c9f2de45bf8fb71bee30446048cfb19ee33bc8168fb915ea2bb681d8b2305c22f52588cbaf181230445888f7a9ed303742ed8e9c979f2f545e78e29185a2bdc6424f6f9fae310a57bcdbf19fe337457b826f109e2e1c5d68b7916fe2e0c5d88a6907b238847b78eb31db2397c6cd8d751ed230446048b83175a2e1c5d98cff19ba2bb47278ba517ea306c7e08e3517ea2e9453885d317622ebc67f8cdd141e21647de8c1f0e16377474a82ed1cee35441988e5b191a3f6c80e8dc11c062d1260dcacb1e7e1c2c2d08ee1183605cc5f48e6c9ed33914711902f01823eb47d98c6112223da47eb8c431a1e33647714aed98962bdc0928aec9edf2dfc5bc8fb71bee2ec45c18b87175e33fc66e8af704de3b547d48fad18c2216460f8f6f1e2e317c7e08ed516fe2de47db8c1118122c3481a8d751c0e17cc56b8fa09e2f393c5d28c1b0e1637741768e351c06388c53483d91c422dfc5bc8fb7175a2ecc6cd8d751c0e2fd474a8f951cee3c341988b691b6a31ac3388e5e9f4330ac6028b051f4230a2616cfc117aa1c241378c2d17aa2f3c7148d3f12b21c7417c8f1705f21c7469f8bd515ee2f3c7148d751d022e8c5d28e4f1f963acc7d48fb518d620247474e819aea366c67f82f90e3a256469f8bd515ee2f3c714800b1d02283c7de8ddd1b220bb40088fe91ee2393c7e58eb3192e3b547034e819aea366c38e89591a7e2bdc5e78e811aea366c67f871d12b234fc5e78aad1f96393c7f482ed1bba2dca740c5a11fd2393c7e58b4d188e3acc6308fa91f593c5e6df8af7179e366c6ba8f171db23f2c7278e81070232a47158e5f088238247b98f991e2a3b5c1ec8c4319a219c46478d1718d6316c21e8b469d033f045e78af71aea3c5c76c8e811b7e366c5fa882b1db235d457b8bcf178e2a944748e0916ea3b5c1ec8e210282397a552caa51fc23b5c0fb86f904ee0bb41ec8d091fd231f46218b9717e229246688c8b100235045fc4e819d022ddc76b8e0907b238846218e5f19a22bf2616cc2d1b06337467f8d0b17162eb45bc8b7f176229c459483d91c422fac6a888490d66393c55e8ed91cbe29ac8218b41195a310c76a8ee31c0633647dd4d839b0631445388e2314fe380c5a08ed498a3360c53885d314fe31445788fc10e1238143f288d1054a389c3318a691c460f647018dc1157236146cc8afd1c3a32b46718c4298a33b647d88e8e957b38d45bf8b791f6e37dc5d88b83170e2ebc67f8af71d663ec46da8ed51f5a318442c8c1f1ede3f6c7034c1f8fca307a5f5ce350e1230b467f8d0b16fe2de47db8df717160f647108b2919ba2bdc0058e0517c21f945f58cad157a2e9460d8ddd05da3fa46cd4abd9c9e29ac72f8eb31f623b547b78e031b3635d468b8f770e1636440088abd17462e846358db51dba32bc7a14abd9c6a3ec457b8eb31daa380c5bf8b79175e31e474a8db5195e3d0c6908edd157929ae7e08b0d0dfe29aa685cd0b049e3142594cfc1141e33fc5388acb1c4629fc3858e031daa35d458a81ab168238145f08beb195a306c7c68ba5024a393a53fcb87170629a464083d91f5a388472f8fb09c4f3824711cb8716f22dfc5c18c81205e3eb26c1c70915ee213c6c18e231c123ee453483d91c42389c72f8a7f1a022e1c5bc8b7f170640bc7d68c6116822f84675867118d639245944a7f9b06388c53483d91c42397c7048b7916fe03047d94b4198be354442486b31c9e396c586812515c230ac3b28d7499c715946714e238882397c7108a6907b1360e57b8eb31f72360c71a8c5f1f822bdc6a888490d66393c6da8b0d15ba129c65b8f831c4639d45a08c289b07360c4e18fb49b07340476a8e030e12213c5f08ceb1a2e0bc47248c5299530e040608e2b1cbd3c5e7598fa91f6a3a3c4e18fb996fe3ee27e5cfcb070238ac6f14fcb9f9606ac78b4fcb9db23f2c72f8fc119522bdc09290430eca310c6c183d914fe2a946de4acb970e2e0c7854fcb9c420f647408dbc955b2d346238f0a992f36fc1c08a8b162a297417c89591a7e2bdc64b90031d663b5c76a8fb51ae60f6470180c119122ab47e58db519a22b4c5658c8f168938ae7158c9115d535ce7d48fb5101231aa6f1cfc115223b6472f90431bc6310c76b83d895d736fc7108e2b07b233446de8aeb17f13dc65078f711ae63c4c4048c6b18da345c1878bc2998f0ddc7e04c5f91223f02760c9771f8136fe14d8fc09523117c7e04ca981c63f0271ac9e11f812e4e34b8fc095e3057c7e04de98e623f025c2cd0105f22e146af8c271bd226b436a8b9315e12e2e5c58e3496231acc816502395be408a6d7ccf91b5d3ff65888ffc98ab31546354ded96263e32724c8e51c9135566aa8bc29d1335bc6cd4fa18ce63e82565cb03186232e46618acb1d1237b465481ed1521312e6df8c4a97172e2c625500798962dfc8034f439e86312a822d04518952b8e62587c30d9a2b8a70acb031c29)))) (q (q (q (ReplayFast.packedGroup 6 0x3d146808e071c8a388c59c8a891b822d1475d8ec91d553e6e72f8df11f363eb43388c809be337a41318a8716f22dfc7d78a6d17062e1c3388df1190216945408fad1f8a354a59cce351f82297c52e8adf181230446259023195e30f47c38b3918522c2c59d8efe9dbb405c5bc8b7f1c8a3b7280bcd1b18322c8c81d8e291812304462590171c062db46908f9b07fe13e423b8a651ab232147748d9b1ca2305471a8901170e2e0c7d68c6102de203c53885d3181230446258b23183233f478f8b5d0d422d7c6e08e931fb637745938f77116a2aba728cc551c112db671a8de91db2405c7018adf1a3629c42e98a6907b230446048f4518023ca47558dc11d7719e4680903b16462ec45bf8c19175e366c28a8ebb159601a421882ff0ec62db472685fd11a6307c7288be90ad634d275dc5150cf2340481d8b23176230645d7816f024639342fe806f1d76307a80bced91c6a37a45438adf16f22dfc60c8b23207638a453483d9182230245c18b871c4640bc76e8fad1e8a30046308d010cf23aac0b781231b3614545448e4d168a17f409590171bde3a748258d51031203346428fab1c222fd40678b7a9b4b2d3453483d91c423b547018da51a7a305476a8b8717063ea47d68c61188e3ee45418ad5122233f47018e2318322c8c81d8e291b3635d45448b450256412c6428f1f101e24045af8e931bba37f47264d3d9cbe19c4711504b9bd2412a541cb7916fe381c7db4c479f52346c62a4da59f52346c6d28d75188e366c76c8b4d1bd2305453483d91c423b547018e2315aa34843388e5f170e2e0c7d48fad18c230047558123122233f45418c19164640ec714851515122d140958ff11a7a06246428fab0bd62e945988dfe9b4b31547dc4b319bba3a4a623ced516f22dfc7038fb69db33b645a6cde91c6a2d346238d9b1aea2cc46d28d2114c23acc76a8e031f622a2c7d48fad18c23ad46358ad5183230246088b232076400c7148fb51d1631545a28fb902563fc467e8d3d031232147d58953174a2cbc6da8b531e8a377442482ed1fd13ad65988a611d663ec475a8fb91aea2a2c76a8e031b4a34848248db504f6270c7da4eb59f823b046cd8b69169a311c5308eb31f523eb46308ed51c0636946908d751746090c75a8e351aea3ec45458a611d663b547018da51a422cc45698e8f0c163ed46448c9f186204445a28eed18513a3e7e08da51a422cc47948ad3198635d46238b4d1daa3ea47018fad1d1e318464a8a8b16e230645bc8b7f20763edc7148df7190a395c62b8cb91f7d3ad66da81a104f63ed460c8c0918222c8c81d8e29190a2b245a28eb520762c8c60c8b4d188e29847598fa91f5a31847cb8c1518322c8c81d8e2917662ed466e8b4d188e29847598fa91f5a31846ba8d9b1d2a3c347d18bf70d52377c7888df51d2e373457b4f978e163e5c42c8e4c9d6b40b46c7cd8f011a30a449d8eb49f6329847598ed51c06388a530ca611f623a3a6d2ce351b36311c5a68baf18322de45bf8b2320763ec47d78fad14da31847598ed51c0636945cb8b691656400c7da8f831f6231527c1cfb919fa24447c18d27168a3f8c8118db51ac6002c74b8f9710b239326d2cb7916fe3ebc5368eb31daa380c7d88e8f1b4a2cac8018fb51c9e33f41788fb89c9f2de45bf8faf14da3acc7278e35182a2de45bf8faf14da3acc76a8e031b4a2cac7c18b4520063ed45a68c471f623eb46308bad18322ecc5d78d9b1222349c7f190231b6a2e846b1800b06d23a5c7af8f9710b2364a727cfb91b4a3ec462a4f839f623a2c74750039f6220247474d279bd2349c5988b7916fe3ebc5368eb31daa380c6ba8fb11d1e2a2c5a68c471f5a31840c6900317422e946da8fab1dba06247f88e8b1689400e5bc8b7f1f5e29b47598b4d188e3ec47d68c611f6e37dc7478f7906ea39bc4048fd49b4b2de45bf8faf14da3acc5a68c471f623eb46308d751b3636947f190031c6a3f045788b7916fe3ebc5368eb31b4a3f8c76a8e031aea3ec47478a8b192a2d346238fad18c23064591903b1c5229a41ec8c111662366c5688f83182a3f045bc8b7f1f5e29b47598da51fc62d346238fb11f5a31847478c19164640ec7148c1118122ec45d68bb3175e2cc46ba8d9b174e393c6b1800b148a3d7c5ed8c651bea01bc60f8bf320593e0e6da8cc3196e315c642904919663ed43a486a119e63e0c71a8c15169a311c7d88fad18c21d246cd830f181230645988d511aaa2c7c65d88611ade2b027c1cdb315663e0c6148d61168a2c5c815860f199e3c046d08ef9199a0be422089e31bea37cc6138ea51d86213c71f8c42a0073ee466e8ba3048606346788f791b96343674a870a9c7f351c71f4d55982a35443a4830f1822302460c8c291ac207848228d6f9f560be45d58bf51ade355468687030856364a824ce351f8232dc5688c3d1f0e39f46148b451676412262bce3516f22dfc8098c571f0d369662f8fc116f22dfc7d78a6d1d662d346238fb11f5a31847478c19164640ec7148bad17662ebc5988d751b36369471a8d2716f22dfc7d78a6d1d663b547018b4d188e3ec47d68c611f6e37dc7478c19164640ec7148bad17662cc46cd90031f2a3ca47ed8c85196635447da874918363ee457a8aff1a8e2d1c7d54da59b6a2e9c7278d6300161bf47578f5f1b4a37d469b8693061e) (ReplayFast.packedGroup 6 0x30a26b1cb7916fe3ebc5c18bad170e2ecc5078c811e7e3b345d58b691dc12f26191816f179141468288bc89b5f29c46a890131b5e396a7e1cfa914e22dfc5bc8baf1a423f0c72d8cf91ac52a3e5bc8bad17662a3a6f1cb232076378c5ea4f519cb63ee26f1cb8717063eb46408c6118d62ebc6f18f5111e236047e0838114e22b345d38ba317563e3c7d58ca5198640dc72d84a71f7136066c0827b19f2358c7348c4c9b0331ac5c38b831f5a31846408de31ea236047e08c5f11e2336460c8b232076393458a8e29182230245f9902d1a02335c2fe8c851db63eac56e84a7206a37526c0cb2516f22dfc7db8a711f72396c6618f8f15a63b427a8cb4d170e2e0c7d68c8114d20f647108a711cbe11047a88acd174e2e8c7c78fb91986396a7a8cb4d1f822e1c5c18fad18c230246088a6907b2388472f900b205a343c0a48d0119b21d247a88a4d002231a474f89eb1b02366a7a8cb4d1f823064591903b170e2e0c7d68c611812304453483d91c42397c805902d19ae343c0a48d0119b239343a48f5104f62d5c7e08c1518323024608900b205a34045c38b831f5a32042208cd918c22de45bf8fb714e22ec45d68b4b1f72396c6618f8f15a63b425abce9f16ae27ac6cd8d810a9e13045f08d9d18f53d466808749182230245d78c530672362c7a78f511ac62f847448c7a99af343c6808cd90e922ec45d6860b19ae213c0c08eaf1e1e2e545cd8c629bc73b645a68fc11b7e3064591903b1c9a31ac5c38b831f5a31843a48c8114d20f647108e29182230246218e1d1a8e378c7e08e1d1a8e3064591903b1c9a31ac5c38b831f5a31843a48e2905be3da47e08dbf1db23064591903b1c9a2e1c5c18fad18c20b7c6988e1d1a8e33446408c910702296c63587491a3e29a46088c09097e403c7eb8f491d9640b449c8d3915de37944b8849313d63d6c6978eb90122129c72e8fab08ae3a727b4cc850c1603744078f69089638346c48a7b15f62d5c5cb8d7e9bc7397c6f1900b0c9e3eac8168fd717563214305879f185a3abc5e14f8f969a3f046d28a771a2e29a41ec8e2118322c8c81d8e2914e230446048f8f1a2a2d347c78cd91b4a29dc68b8a6907b2388453885d316f22dfc7db903b16462e0c60c8b87177e2d347c78cd91b4a29dc53a8d171516297c52e8a6907b2388460c8b23207638a46088c0917622e0c5d68b871d0e40b46878cdf1f8230246088d1714ee3a1c8168d0f029232bc60c8b23207638a45388bb1175a11045598fb91c1232346428e4919ae060419c8be71e9e39346fa8b4117c1337e72f8cdf1f8238d40a48caf18123044625903b1646306461a8e4d1f0238d42fe8d0f17062e1c42783391cba334c7a782df17c239ac6a882a91fb636627c0cc5d1a423e0461e8f871e5207b46148b0b1dd1337e66f8df4977f2efc71a8a8b182230245938a9111e2336460c8b23207638a46878f251c9a37d42fe8b1516de0b7c6fb884f03020ce472e8f4f1d3a39ac6b68d370552124c2018d41184137de4788cd918322c8c81d8e2914e2174c5bc8b7f1f6e3a7c62e86a11b82380c7208e49196e315c6424b27a05a3d146908b26977f397c2208e411c1237048178fad18c21a845df81491d3e0ce47a68e4d00de299a5dfce351f82336460c8b23207638a46088c0917622eb48168f45201634846fa8bbf17ce060268ace5b1f523ee463584411cbe34547e08af111e22e1c5c18fa91f5a318476a8cd918322c8c81d8e2916f22dfc7db8d0f1e4a39346fa85fd162a3b6c7d584a71f1a328c7618d231bee2ae47034df7970e2e0c7d48fad18c2347c5bc8b7f1f6e37dc7ea8fe31cde1a844938e9e9a2b40b45f98df51a2a3c925b7cb7f15961dd40c0854f1d3e35b424987e516dd3c9666c8bb117062eb45c38cdf99be3c945318ee49dd33ba459d8ef09d0f38d45a68fc114d20f64710903b164630446048d4f1e8a34845938e5f20162f52593cfc119b23064591903b1c522ec45c18b7f16f22eb45c388f118ba213c0c08cd317ce39346fa8bf319923e9c70490371f562cac6a38eda9f1f3f0471a8da51516297452d8d1f16f22dfc60c8b23207638a453885d3181230446258fb719e634048168f8f20762c8c60c8bc71c993e3e6fa8c3520162fcc75c8fb91c8207342368e5b1b823e3c5938fda9e4b05bc4788cd917622eb466f897f17ce3b946e181811e4a047c74f8e871c253b6e16f816f08ae3a742258e0d1b123a7c5ab8eda964b2de45bf8faf20762c8c5c18c19170e2c947e08c151812304467689ef19fa337466c8bb116fe2de45d68d0f116a3b8c6e18e971cba0ce424a90511b7533b681689ef19fa23c460c8b23207638a45bf8b7919da34547268df505be37f41c08e971bba3e9c42781171d263eac62e8a9b13b62f2a676cc1513de33f466e88f119b22ec45bf8b79175a30647718dc319da3a5c72e8d43067212546fe8ba318ba366c7738bcb1202387a592cacb18c21c2c7668b2520a136ee6dd8d9a956738d468781491a022de45bf8c19164640ec7148a7117062e1c7dc8e091cb640bc5a28c571f5a2acc6428c611aa239247cd8cd706723d3c5f08e4c9f372dfc5bc8749122238245954da5969a29a41ec8e2114e22e0c5c38da51cb62b7c6ba8f9b1c6a37a476c8a8715be346c5bc8b7f14e2174c53483d91f6e304460490171dba)) (q (ReplayFast.packedGroup 6 0x40b460c8d99189e33745d088b51f7a38bc3858ddd16c23a547494c4f96f22dfc7688fb695c730547608de91db23024608902d14d230645d78f411c122d1457187c31f5638546278ff1073e3dec6f28d9900161fc40ae8c7e9b4b36946f14cf999f2369266cd03b1646306466c8bc71c9933665a68fc119b2378c53483d91c423064591903b1c5229c46088c0917622e0c5d68b871c9a37d46568acb19a6318437e854f1f5a3ea47928e3517062e1c6568c611f5a3ea45bf8b79205e2b2c26082ff0dfa1c2c2c6818118322c8c81d8e291bea2c547268de31a363ebc5368a71181230446258db711e2336468785fd1a2e2dba6dbd02d1b6e3f041c08bf31f4e38247d58ba51bfd36de6db8acd18ba2dfc5bc89ef1742064c6dd4c5d9c4e2bb468b8c5d1a423d1472d8953175232147228e191f5536de6db8fc11c6a331c76c8c09182240b466488f118322c8c81d8e2914e229a45d78adb15da32fc7c68d2d1a2e31746908f451cb631e47bf8c851aa238dc5c487730da639ac2528de49b6f389c0c98db69e4b397c8058f25205a05246878be11dc62d0466e8b95190a389c7e18adb1be132b65a68fc118322c8c81d8e291bea2c547268a6907b238846088c09141e0e047928e5f195a351c2fe8f8d199240b2656ccad1cba3064591903b1c9a23c40b782df1cd60aa46cd4cad969a283c53483d91c42213c15288d1195a33a46688e5f02de33644788e9f13d63a1470982a91b3532b67e08b4d054a213c60c8b23207638a46fa8a0f0702393466c8a6907b238846088c0917622eb47718cad1a1e40dc81688d520163eac72f88f102de0b7c62e8e9f13d63a146cd8b4d14d20f647108e5f11e2234408b8d3b1bc6346c5bf8b79175a2ecc5fa815d1c1e3a742b283c5019a2f2c5d48b9e9e4b19c46f14cd18ce2378e76c8b4d1f8229a41ec8e2120762c8c6088c0917062dfc5bc8c19170e2ebc6f1902f19a2310c7928e0919ba33f47838e4d179233f466e8cd917622e0c5d68b871a1e24fc6e18ee31dbe3a5c7cd8e7a979340b48058e5f11e22f240c98b3f07022c947d38ba11f5636dc3858e971bba3c2c427800b089621646268f7f182638bc27f8a8e9e0f2c8c81d8bd49e4b2c8c81d8bd51db22d347e08a6907b238847928e5f1792334462188f11e0e336481d8b231822302460c8b151c9a33cc1c08bf31f1a40b46528cad199a34042fe8c2916de0b7c76d8cd90bfa23c46808b6f05be349460c8b23207638a45d88bad15ba3e3c5fe8f0f172a30ac69b85f31d3a32142258ea91fc92ff662f85fd1a02060421882ff10ae153c5fe8be11a6e301a76dcfab1db6397474e815d1b3533ce76c8b4d15e22c5453483d91c423c9472f8bc919a2310c4788f0716fe2de46f1902f1c063ea460c8b23207638a453885d31f5e30446048b83170e283c6408acb19a63b340c086fd05fe1cb42608cf31f823064591903b1c9a23c422b87731bf63b6c6968b8099e73eac56e8cf318be36bc6ea4cf3990a182c06e8c5d19f233cc6808de11b8240b46af8af30aca3662615cc5f18562cf46f54f259db23f0462f8c151c6a29a41ec8cd1188633646f18fa918322c8c81d8e2914e230446048bb117062eb45c38f2515fa402c2208e4d195a33348168a0f185234040a48acb14c61bf42a78ee517c22e546a88b411fda321470a8fc31aca396a792cb2320762f52783cb4d14d20f64710903b16463c1c76c8a6907b233446218c0918222bb48168d0f029234046a38cd918322c8c81d8e291e4a39346fa84a71f562f245b782df1db6397474e815d1b353c1e72f866317a93b6e66c8c09182240b4680814918322c8c81d8d0f1c9a2dbc76d8b7f16f2213c08b870918ba3c1c6d4884917952f265bc8b7f1f5e2e0c5c38bc899a33f046f18fa916fe2de48178faf20762c8c5c18c19170e39345ea8e1d19a2414466e8ce119ce33a470484a71f562f246048c1115da40b433c8d47178e34ec5388b6f05be0cf43648d631e8e397474e8e6b02ba341a6b1ce35109e1c246298be11a4235446d48f871cb541467e08b2320762f5470e8d47149230647268bc71a762dfc5bc8de3205e30446048b83170e41447e08b2320762f5470e8d47183239345e38d3b16fe2de46f1902f1f5e30446048b83170e358c7828bf51b353c166cd8fc11b7e345c591903b17aa38746a38c191c9a2dfc5bc8de3205e38a46088c0917062e1c7828fc102ba345c591903b17aa38746a38c191c9a378c5bc8b7f1f5e2e0c5d68b87176619e47958d4f02ba351c7d48b7f16f240bc5c18b87089603346ee8f331c223d3c5508e091c8a1b246c08be51cc93cae6fd8e9d13e60b7c79f8c611dc22eac7664f05a05a2fcc8078e09190a33f45d28f75101e38bc38588591e15358e5078c811596298c766870b05fe0c6422b8bab064636dc7048aed205a19e46fd8d0717ea358a828cfab1f4e129c8168e090cf227bc828870b06ea3a5c6ee8f051e1639bc795884f0e12112c16f8f6517f941465bc8b7f1f5e2e0c5c38aa120a133465a68fc11b7e2c8c81d8bd51c3a351c6688c191c9a2dfc5bc8de3205e29a41ec8e211c5230446048e5f15fa410c8058e091f5640b467e8ba5167e345c3278f751fae3a5c734cc2d19092cfe5bc8b7f1f5e2e0c5c38a0f19022b2c59f8ecc9b033f0471a8a711aa236a46678e5b1b66) (ReplayFast.packedGroup 6 0x3f047608d8e9f5f3cfc7d78ee097e71c2c6c88f0d1f5f2da47124bb19762378c5bc8b7f1f5e29c45c18b8717e632047d68fa92052396c65b88e918623df454b8a991fd532de5f98e451c452fce6f18b7916fe2fcc4e18b4d1c6a29a41ec8e21164640ec5ea84411cbe30647268b8717062dfc6f18b7920523eb463082df14e22ec47da8e5b196e30246088aed205a404453b8d1714e629d462a8af1094e2c147d58bab08ae30a47e08ed91b7e32dc55d8cc31dfa404460c8b23207638a453483d915a234845e180111d063a7469f84c50b5e321458c8c4295a338d465b8ad114be29746048c1118963ca473e8f87163a3ba2614cc291aca36cc6908d51168e366a578cb4d15e23f045bf8de316f229c45d88fb51cb632dc7d98e0318123044576902d14d20f647108b2320762f542208e5f14ee306472685d31572370467a8ec304de3abc6668e3516fe378c5bc902918aa345c5388bb11f6a396c65b8ad11aca04446958db31a4240fc7d58ded160637147698c2e9bdb2eac5e14ccd985233346f64bf3938639147d94aed9f8238d4591903b17aa29dc5d88de314e22bb45f98cc91f1a270c5898fb515f230a25d8caf11bc62de45bf8c19164640ec7148a710ba630446048bb119de33ec8168af320762c8c60c8bc71c992bce6fa8bf315e637047018e2313863eca5d8cc15169a2ec46cc8a6907b2388481d8b23182230245c18c19170e393458a8fab17522fd45f9902d1c2a3584215800b1bae334c73b8a0f02ba110472f4bf39f822c8c81d8bd51b0a2fcc7228e22962b3f046c28b2320762f5458a8d99182230242538add1f4a3f0476c8af1169a2c8c81d8bd51b0a129c6518d1715ba29f453483d91c3a310c6cc8de31c422de45bf8faf170630ac7d6902912aa270c3c58e5f141e3f8476685af055240442258dfa9857378c5bc8b7f170e32044e18e451f653e968168fa70f8e28fc7d28c2b185137ee26f8dfa99473f0458a8de317062dfc5bc8b87194632f47c6902907023f4a5d8cfc11bc629c42e9903b164630446048bb118322e1c5d78cc718c2320465d8ca3197e32f4658902d1f7e380c6e08e4d17aa01bc53b8c1f1cde0da46b08d75094e40da65dcfc1170e331c640903b16462f5465d8bf31ae932ee60a8b4d170e331c6408b2320762f5453483d91c4232ec72f8c611832393416f8fdb182230248168e5d169a3f0476c8a6907b2388465d8e5f181230448169011164640ec5ea8c191c9a2e1c6638c8115a209bc73783691ac235d42538b0d1cea387468b8c29188630ac2d78d3716a1397676184a71f5638546b08ba9001639747a38dd720222f1c68b8c5508ae2d4473b8e170b5e2fd46834ec395e22b446f18a710ba62ec45d78ab91d86270c6918fbf183e37047014d61982a2ebc7d58e151ac13f6e5c38cc71902378c5bf8b79138640a2663cde317062dfc5bc8fad2052331c4e18a0e998f2dfc6f18b7917063eb48148c19164640ec7148faf175e2b2c21886fd0f163b345d38f7f18f232146638d5116fe378c5bc9029197a40ec5918bd51fb602345768c029fb730545788b2320762f5460c8e4d16fe378c5bc9029197a40bc7018ad114e2174c6088c0917622ebc8168e15094e2ae47618fdb1b8135865d48f7e9fb7348c60f4cbb9bc62e0c5bf8b79170e11046408fad12aa40a26f1cde31ae92df681d8b2318322df26a7ce351a9e30446048cbb1fb635848225011a0762c8c60c901096a32e0c5c38e5d16a2334a6f1ced9169a36fc6f48a6907b2388460c8b23207638a46048c111896378c5438cf919b2310c6d28f7b141e297452f8c91001a19c472f8d1705e22a245488ca3201e3b645a68dbf1ef629a41ec8e211bc633e466c8c43141e19c472f8a911946345c0068c911b4a347c6048c111896351440789531e8232d48168b111d8e1acc52283691b1635046348e791e4e23f45c28ceb18a53d0660a8b4d1bc63dec5078a6907b233e41788b7916fe3edc60c8e210ce2397c6d28baf12a63d04720880f1a2e29c42e9903b164637043508c2706723d34533806f1c99403e6428933097e403c7658bf91e92313c57189391a422bbc7f88f549ef73b6462f8da514d20f646f18cf919b2310c60c8b23207638a45c18b7f16f22e1c5d78acb18c21bf47d6902f1ef63f046f48b7f16f22e0c5c38c611f5a40bc4998a851ffa30fc6534ffda08e3df27bdcc8512a631e45888f7b159a2e845d48d511c123eac5768ffc952336fc6f48ed9152230546d28a6907b2378c67c8cd918862a1c60c8b23207638a46048c111896283c0b78a5d14be324400682f11512300476c8fc11bc6283c53483d919f23364621800d02de369481d8b23175e203c4a98eeb182a3b647e08dbf16f22dfc6f18a0f19f229a41ec8cd918862a241788c191b4a2ebc4a98f411c122d147db8e41101e35140068c9102de34c468f8a710ba630246088c4b1a3a1a844f58b5f1b8237947558ccf17261f7c4a68ddb186e326c7e0894d150e40ec5918baf15aa2f5470e8c351a8e0ec46cd8b351202354474e8c3b1ef5333e6148443199e2cdc6e9851f1d8d3aae5bc8b7f1da23eda775cc270672362c63c8b1117523eac7d38bd49803321449984bf201e3d248168ae31a42313c7f88c011dd62d147558f5d1c12048c5848ba1116a2a8c7de85151661313e60a8c091822))) (q (q (ReplayFast.packedGroup 5 0x2a2462d8f6d204637040c68dd1174a3eac0c490469ba340ec5918c191c9a2ec45bc8b7f1bc63ecc7048b87170640a47d68c6109ea33745d68bb31ba132066408e231f5a40a48038e449bbb2b2c6f18b7f16f20ffc23b8f6d18b5374616f81931ba21c2c6ee8d911d2a112c70b89f30d523b82565cbb11bc62de45bf8a711596389c7048fb91f66396c62f8ba710122caa62fcc19164640ec7268b7f16f22ec45658fb71da22d3462f8fc116f22ec45658e0916fe3064591903b1c522f1c6fa8cd31656352c7d58b0d170e2e0c8178fad18c229c47dc8e5b1bc63ecc7138a6907b238846088c0915ae35d406083811cbe3e9c2ed902d1b36137c81a901119f62ebc2628c7916a2002a81acc85206a17cc7d04cd396f22dfc6f18bb1159638247d988091c4d2b2e5a68fc11a963eac6f18a6907b2388460c8b23207638a45388c1118122dfc5bc8baf1596334c5078f7f19a6283c5658de314e22e8472d8fa91f6a20246354f7f9efe2f1c6fa8d731cb633dc7128d911bbe37f45be8e5f1c9640b26b9ca0f1bc635ca7bfcc19164640ec7264cd39596378c5388b8316fe2de45c38baf1e7e31847d68fa91cb633dc5d08e249597352c60c8b23207630246088a7117062e1c5d78ba315962d347e08d4b1f5629a41ec8e2118322c8c81d8e29182230245078cd316fa40b47bf8bc7032637d47258e5e9eff40ec5918c191c99334e1218ba31a9640ec5918c191d2e374442c8e4c95972b2c6698c610e161bf42608fad1f52396c67b8f7f18f238dc5be8f750d4a2f3c7264e979f563064591903b1c9a3f046c880111bba112c74b870b0486283c5d18cdd18322c8c81d8e29182230245d68bb3178e37d46cd8d7516d23a541c08f0d198a3e9c3548b5b205a385c57b8e689a97366c60c903b1646352c5978ba91c9a29c45fa8ed519ba378c5c18b7f16f22eb45c38bb3175e33dc7d78de316fe2de45d68bb3175e2fca7d7cddf1f5d3b5672d8ed51c06345e66e8de316f22dfc5c18bad170e2ecc711902f1f663eb44048c611a2e2cac42c8b691f91352e5a68b2320762ea45ea8c191c9a352c5d88de314d20f647108b7916fe29c46088c091c4e38247dc8fb31cb636a46cd8b4d1f822e1c5c18b7f16f22ec4704902f1f5a318453483d91c42389c6f18fb30182397c16f8f5118322c8c81d8e2917ea05744048b2b1a2e35d473b8ed91b7e3064591903b1c5229a41ec82ed11c636247418dcf1c2e3a440d082a91a7e3dbc6424e779cee27ec6428ac91d822d126d4d02d1b5233ec2158d610016375c6cd8bf51cee05740608e5e9ea32d343b980c11cbd2ea65d88a7117522e947a84ec181fa) (ReplayFast.packedGroup 4 0x30245c18bad170e2ecc66e8ba31e7e2d3471a8c8117462b2c6f18cb916d22ec453483d91c423064591903b1c5230446048a0f0486315c5a68a0f1bc629a41ec8e21196638d4640824317462b2c6f18cb916d23064591903b1c52304460484df182a40e46628d2116b23fcc7a28f431aa2404c5be8fab1b563212659c0c11cbd315e6c280c11c8a397c62b8cb309be30546428f45198a13145be8cff16b238ba79fcf3f18c23b847d68bf51f56415445389871ef938267048c57196632147a28f431f0e0c3c7d58d5117ea2eac75b8fe905da375c79a8ce119d239346ec84c518593ade81d8b23183210ac7264dab97ea36aa60acc151902090c5d1903b1646306475b88591c99378e71a8c8116d22b2c5d88de316f22dfc53885d3182230245c18b871f6640a47018e091f5a33745d18c61048637a45c38b8316fe378c5bc90291f5a31846408bb11f6638245d18cdd16d22eb45d98b7d1f7a1c2c60b8e969bd340b46f48ad31a9e3d146e08d2119e206346e58f791a1a35d26f4cb7f1bc62de47228fb2990335d45658de316f22dfc5c18b8719022d3471a8de915962ec46f18a6907b238845bc8b7f14e2174c6088c0917062e1c56f8acb16f22dfc4048b2b18d6401c7224adf9f6640a47018e091f5a31ac6308adf1bba19c47a28e5f19fe)) (q (ReplayFast.packedGroup 2 0x40b48058e5f0ee6330c5618abf158a2b3c5d88b7916fe3b447db4eb79f822c8c81d8acb1c6a2b847d58acd15a630647268cc315862afc5628acf17622de45bf8fb71d6e3b467688e451a2d38d671a8acb1bc632e46408b6917623064591903b1c5230446048bad1766382471a8acb1bc632e46408b691822) (ReplayFast.packedGroup 1 0x1b363f045a68c19164640ec5658e3515c23eac5668ad31b0a393453483d91c422f546048c111d6e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80040040000000000000040000000000400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80040040000000000000040000000000400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b51 : plus l z d 51 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j0.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b87 : plus l z d 87 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j4.mp) (eq.mp a))
  have b93 : plus l z d 93 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j6.mpr trivial)
  exact peel_all [9,34,58,102,162,174,187] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b51,b81,b87,b93]) rfl
