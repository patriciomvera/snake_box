import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 67626072694811)) (leaf 53332690001951)) (.fork (leaf 92918464454791) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 53598585) (leaf 931005867666333557036501762104)) (leaf 455590388467)) (.fork (leaf 56628540153895) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 35736342732825)) (leaf 124802288115811)) (.fork (leaf 45636067449) (leaf 734096635537178628))) (.fork (.fork (leaf 4571561) (leaf 85221614641283)) (.fork (leaf 732911281978543928618877485064) (leaf 55974555))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 70927023808609)) (leaf 53332555767885)) (.fork (leaf 34636696870935) (leaf 106115288703145))) (.fork (.fork (leaf 62125695672337) (leaf 4325655)) (.fork (leaf 16079778123998781467) (leaf 102814740275227)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4506057)) (leaf 4325755)) (.fork (leaf 118208171548823) (leaf 54628696190))) (.fork (.fork (leaf 31339772813353) (leaf 66526963769417)) (.fork (leaf 4301323) (leaf 55237185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 42334217674757)) (leaf 87420906365063)) (.fork (leaf 113811198697607) (leaf 16512158879041675419))) (.fork (.fork (.fork (leaf 58384681) (leaf 103916265447477)) (leaf 1129071441495734758279361364040)) (.fork (leaf 58384761) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 4555261)) (leaf 53942691)) (.fork (leaf 4522497) (leaf 26941055115281))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 172)) (.fork (leaf 1064700371365736244199323451438) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4358443)) (leaf 1158785629363639204299945443412)) (.fork (leaf 99516339658901) (leaf 139105066262651))) (.fork (.fork (leaf 67624059232283) (leaf 4506089)) (.fork (leaf 68727329169461) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 437468783299)) (leaf 70926889394241)) (.fork (leaf 105015642808479) (leaf 4407707))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 43085619283)) (.fork (leaf 99509627953173) (leaf 45099130993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 127008827564131)) (leaf 4309253)) (.fork (leaf 812149115309177476872504115208) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 4292893) (leaf 106115288703129)) (leaf 106113677910169)) (.fork (leaf 4424129) (leaf 138001528610971)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 812149115899509319876720754696)) (leaf 70927023743073)) (.fork (leaf 128106594902153) (leaf 4555189))) (.fork (.fork (leaf 134702591025205) (leaf 1109271653573446052925511303232)) (.fork (leaf 55401045) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 34636696870927)) (leaf 133605897429091)) (.fork (leaf 1247920940039705221736103870584) (leaf 39192829977))) (.fork (.fork (leaf 54352341) (leaf 121510062301261)) (.fork (leaf 66527500755017) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 137997098901595)) (leaf 91819355463811)) (.fork (leaf 4506031) (leaf 472235418401))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 96217938927759)) (.fork (leaf 4505993) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 62126769446957)) (leaf 35737953542169)) (.fork (leaf 4522423) (leaf 54483429))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 4456849)) (leaf 54680061)) (.fork (leaf 593) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 138005287166179)) (leaf 990414901474535384244131266576)) (.fork (leaf 4325697) (leaf 54319569))) (.fork (.fork (leaf 56628540137479) (leaf 4424117)) (.fork (leaf 124801482793059) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 48934106112023)) (leaf 53330676293649)) (.fork (leaf 4374789) (leaf 97318524526737))) (.fork (.fork (leaf 48453926946) (leaf 96218610196615)) (.fork (leaf 4391241) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 1129071441495734758279226654792)) (leaf 671)) (.fork (leaf 70927023611969) (leaf 226))) (.fork (.fork (leaf 4292909) (leaf 4440451)) (.fork (leaf 1247920940039705215139034103928) (leaf 53286355050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [27, 3, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4243741)) (leaf 121509793849421)) (.fork (leaf 62125695672361) (leaf 72022508003331))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 53332287348761)) (leaf 123710025162911)) (.fork (leaf 83022322917507) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 53332287234073)) (leaf 931005867666333555936184696888)) (.fork (leaf 693292364427837485998026178580) (leaf 58384657))) (.fork (.fork (leaf 4391269) (leaf 68725718491165)) (.fork (leaf 940910596906454227163330347068) (leaf 67623924949019))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 827006209981051255601953849414)) (leaf 16480616639220310139)) (.fork (leaf 48051224604) (leaf 112711552966797))) (.fork (.fork (leaf 56367819) (leaf 41877512257)) (.fork (leaf 665) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 47380054034)) (leaf 452368769771)) (.fork (leaf 121509793800269) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 88521357598865) (leaf 1208304440598833875863278518376)) (.fork (leaf 457066963705) (leaf 52642485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 53328528744465)) (leaf 693292364427837485998026178568)) (.fork (leaf 58203051) (leaf 56498907))) (.fork (.fork (.fork (leaf 55450203) (leaf 112705378295877)) (leaf 125909315919971)) (.fork (leaf 55530505150469) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 66524279119897)) (leaf 56892171)) (.fork (leaf 4456905) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 136901614280873) (leaf 61029808365607)) (.fork (leaf 16516627844052246619) (leaf 137996964552763))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 58384737)) (leaf 454248047345)) (.fork (leaf 911196409186092210184164016208) (leaf 437737251523))) (.fork (.fork (leaf 123708011454609) (leaf 106115691372703)) (.fork (leaf 123709622493385) (leaf 138004750229731)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 1228113899115955198962762645616)) (leaf 119309428007063)) (.fork (leaf 62127843385361) (leaf 132506252353681))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 106113677893785)) (.fork (leaf 464718308107) (leaf 76424849481731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 72019286745091)) (leaf 67627146567723)) (.fork (leaf 673482905652448238364382035976) (leaf 53401953))) (.fork (.fork (.fork (leaf 4563499) (leaf 4587999)) (leaf 1267728283084220674327277207680)) (.fork (leaf 55073325) (leaf 4571553)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4366867)) (leaf 101717107974313)) (.fork (leaf 4588017) (leaf 53328528777233))) (.fork (.fork (leaf 4407791) (leaf 55024167)) (.fork (leaf 139103053652125) (leaf 51132727140421))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 46734412161093)) (leaf 4276521)) (.fork (leaf 95115071037453) (leaf 466194883345))) (.fork (.fork (leaf 70927023808577) (leaf 119311441764553)) (.fork (leaf 635) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 62129454243913)) (leaf 4424093)) (.fork (leaf 69826572574823) (leaf 4505987))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4235779)) (.fork (leaf 138005018599603) (leaf 85216110796819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 2163392811492445440261135065858036871672676356)) (leaf 43435743043599)) (.fork (leaf 57662313) (leaf 70926889590897))) (.fork (.fork (leaf 57285435) (leaf 72018749874179)) (.fork (leaf 4432411) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4588033)) (leaf 1049843277800734667185996464168)) (.fork (leaf 58384693) (leaf 96218744414351))) (.fork (.fork (leaf 118208171532423) (leaf 53002939)) (.fork (leaf 4407759) (leaf 688339999733990172990103502854))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 5021876)) (leaf 4342043)) (.fork (leaf 15940171481205268579) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 4374827) (leaf 15976151900248694787)) (.fork (leaf 80814775779332) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 455724622579) (leaf 1105924)) (leaf 4440493)) (.fork (leaf 655) (leaf 134702322327605))) (.fork (.fork (leaf 453979579121) (leaf 56711925)) (.fork (leaf 124808194449539) (leaf 438945358537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 119311307448473)) (leaf 52822711)) (.fork (leaf 53330676293661) (leaf 137997098901611))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 7129)) (leaf 5218380)) (.fork (leaf 583) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 88521357615247)) (leaf 445254361817)) (.fork (leaf 58022805) (leaf 4456929))) (.fork (.fork (leaf 95111044505613) (leaf 123705863905425)) (.fork (leaf 72019286728707) (leaf 101717107974297))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 649)) (leaf 955748349207967563039883952259)) (.fork (leaf 464852542219) (leaf 44025258081))) (.fork (.fork (leaf 16079800114231795843) (leaf 55433817)) (.fork (leaf 101715094462601) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 464584073995)) (leaf 61029942616163)) (.fork (leaf 110511187435657) (leaf 4473271))) (.fork (.fork (leaf 53565813) (leaf 62129722466349)) (.fork (leaf 54494462076) (leaf 40266702889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 92919001325703)) (leaf 58006419)) (.fork (leaf 44535388905489) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 138003542139035)) (leaf 139104127393965)) (.fork (leaf 4555177) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 119311441272983)) (leaf 99513654485013)) (.fork (leaf 136904298930329) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 85216110829595) (leaf 742796666782183246296282071052)) (.fork (leaf 35737416605737) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 1247920940039705221737177874552)) (leaf 51944013910)) (.fork (leaf 53008689) (leaf 4456873))) (.fork (.fork (leaf 94018647187587) (leaf 56351433)) (.fork (leaf 106114751783085) (leaf 141303956250849)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 66528305913909)) (leaf 67627280851043)) (.fork (leaf 132505178595533) (leaf 133606166782051))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 53746059)) (.fork (leaf 4587977) (leaf 4489633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4538849)) (leaf 123710025179351)) (.fork (leaf 1010214688548219814063071363096) (leaf 42414448713))) (.fork (.fork (.fork (leaf 129207850852451) (leaf 657)) (leaf 106114751766697)) (.fork (leaf 46734143692805) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 1010224360840251973481320742936)) (leaf 55958169)) (.fork (leaf 123709890896077) (leaf 84122371432583))) (.fork (.fork (leaf 138003407790235) (leaf 54431396159491)) (.fork (leaf 4522421) (leaf 4473305))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 56875785)) (leaf 4260161)) (.fork (leaf 58384725) (leaf 91818415939715))) (.fork (.fork (leaf 100616656707719) (leaf 57269049)) (.fork (leaf 100615985488007) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 58384705)) (leaf 911196409186092209084383756336)) (.fork (leaf 123709622509721) (leaf 38521659407))) (.fork (.fork (leaf 107211712913411) (leaf 475322802985)) (.fork (leaf 29140078370853) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 53, 113, 117] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4424089)) (leaf 4342049)) (.fork (leaf 53795217) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4555257)) (leaf 4301323)) (.fork (leaf 1223161534459014884902752075886) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 57629541)) (leaf 137996964552795)) (.fork (leaf 4358441) (leaf 125906229502117))) (.fork (.fork (leaf 4440533) (leaf 5021748)) (.fork (leaf 96217938911367) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 117110136348821)) (leaf 122608365592731)) (.fork (leaf 4407767) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 70927023808625)) (.fork (leaf 86322065793051) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 56515293)) (leaf 54122937)) (.fork (leaf 16079734143533146123) (leaf 116008879808643))) (.fork (.fork (leaf 51407077454) (leaf 4473289)) (.fork (leaf 98) (leaf 1084509830141125496230477217846))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 87421577420827)) (leaf 4522397)) (.fork (leaf 4210971) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 85218258296859)) (leaf 4260129)) (.fork (leaf 56908557) (leaf 1208304440340565946931072008296)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 86322064891931)) (leaf 4399639)) (.fork (leaf 641) (leaf 55417431))) (.fork (.fork (leaf 4538769) (leaf 1168690358751333830316596461656)) (.fork (leaf 56631493189671) (leaf 441898509007))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 577)) (leaf 45631544647683)) (.fork (leaf 4292907) (leaf 56627600613383))) (.fork (.fork (leaf 106115691307167) (leaf 435857973953)) (.fork (leaf 1059748007188411278803332268172) (leaf 132506252353741)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 54843921)) (leaf 4358453)) (.fork (leaf 1228113899115946189564484649072) (leaf 29140078338053))) (.fork (.fork (leaf 132503030849709) (leaf 4342113)) (.fork (leaf 4456887) (leaf 911196409186092210183895384112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 67627817787491)) (leaf 1084509830362490931464203714614)) (.fork (leaf 4276505) (leaf 133))) (.fork (.fork (.fork (leaf 42145980485) (leaf 47832447000599)) (leaf 792339655980340863884071403552)) (.fork (leaf 101716973494325) (leaf 119310501748873)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4440525)) (leaf 1109271653573455062324326301760)) (.fork (leaf 464449839883) (leaf 56335047))) (.fork (.fork (leaf 44964896879) (leaf 452771472107)) (.fork (leaf 1010224360840251973481320841240) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 138005018534011)) (leaf 110512261111943)) (.fork (leaf 4571549) (leaf 4391245))) (.fork (.fork (leaf 4440523) (leaf 4506063)) (.fork (leaf 1129071441495703231432567619656) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 141303419248833)) (leaf 136901614280857)) (.fork (leaf 58399683) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 72022507954179) (leaf 4555265)) (.fork (leaf 54876693) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4358445)) (leaf 56171187)) (.fork (leaf 42686259806) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 4260137) (leaf 4309327)) (leaf 89620063739907)) (.fork (leaf 4497955) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 443777786579)) (leaf 67624193450011)) (.fork (leaf 132503030833297) (leaf 57252663))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 137997233119291)) (.fork (leaf 35736342732817) (leaf 466060649233))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 990414902064898750246649167888)) (leaf 58384685)) (.fork (leaf 61029808365639) (leaf 4243813))) (.fork (.fork (leaf 106115288719541) (leaf 16512106102483017787)) (.fork (leaf 123710025162959) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 131404458745999) (leaf 633)) (leaf 53332287332425)) (.fork (leaf 4260169) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 120407060602907) (leaf 57731139051561)) (.fork (leaf 57645927) (leaf 88520954912905))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 53331750395921)) (leaf 123705863954577)) (.fork (leaf 99509896388629) (leaf 16084264681195659291))) (.fork (.fork (leaf 4407727) (leaf 4309293)) (.fork (leaf 85214231748619) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4465183)) (leaf 841863303177095435342177665044)) (.fork (leaf 70927023825015) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 17043571204103) (leaf 88521357615255)) (.fork (leaf 99517413531813) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 121510330736797)) (leaf 4473241)) (.fork (leaf 56187573) (leaf 463107498759))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4555191)) (.fork (leaf 4424161) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 42817151055) (leaf 54499815)) (leaf 48932092911641)) (.fork (leaf 112711552868493) (leaf 123709890863261))) (.fork (.fork (leaf 4571573) (leaf 47245819920)) (.fork (leaf 98416693764227) (leaf 123705863954585))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 1267728283084220674327277469824)) (leaf 965653078595662189055595044870)) (.fork (leaf 53205321) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 4506097) (leaf 127005338427527)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4211023) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 112707257475149)) (leaf 1188499817268446144018875940960)) (.fork (leaf 443643552467) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 139105067229307) (leaf 440690401997)) (.fork (leaf 58384647) (leaf 4260111))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 15971647750865510403)) (leaf 136904298930377)) (.fork (leaf 4440475) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 4325659) (leaf 56630151028807)) (.fork (leaf 136905372803273) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 120406926254107)) (leaf 4596271)) (.fork (leaf 631) (leaf 55810695))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 698225385127853240133640929290)) (.fork (leaf 62129453998121) (leaf 53332690001999))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 625)) (leaf 443509318355)) (.fork (leaf 444985893593) (leaf 4276553))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 585)) (leaf 16476099295160590435)) (.fork (leaf 130) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 693292363247137775041065943048)) (leaf 861672762837928402911926845468)) (.fork (leaf 99509359501333) (leaf 4587991))) (.fork (.fork (leaf 70926889525313) (leaf 4325717)) (.fork (leaf 66526426767385) (leaf 133605898084451))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 4325715)) (leaf 121510330736837)) (.fork (leaf 1079557465668652625655670014100) (leaf 4522489))) (.fork (.fork (leaf 4407775) (leaf 123709622067353)) (.fork (leaf 4342093) (leaf 648721082183211673325238550535)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 713101823203226734181224775704)) (leaf 85218258313243)) (.fork (leaf 1188499817268455153417153937504) (leaf 47782756376))) (.fork (.fork (leaf 7194383321030331514884) (leaf 66524279119913)) (.fork (leaf 4497955) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 46574649350)) (leaf 66526426865737)) (.fork (leaf 4473321) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 871577492225609516479219892256)) (leaf 470758843163)) (.fork (leaf 48856629288) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 1208304440598833875863278780520)) (leaf 85214231765019)) (.fork (leaf 439213826761) (leaf 41743278143))) (.fork (.fork (leaf 40132468775) (leaf 48185458718)) (.fork (leaf 24740152582149) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4522395)) (leaf 46843117578)) (.fork (leaf 1049843277800734667185862017064) (leaf 134702322065461))) (.fork (.fork (leaf 62127843418129) (leaf 122606218076311)) (.fork (leaf 52883652708) (leaf 95118829920301)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 836910939368709853920291733522)) (leaf 18144022437905)) (.fork (leaf 141303956250817) (leaf 51132995575837))) (.fork (.fork (leaf 123709622493337) (leaf 124805778268291)) (.fork (leaf 53778831) (leaf 4243717))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 16084304263614980227)) (leaf 439079592649)) (.fork (leaf 647) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 435992208065) (leaf 841863304062557166928214392852)) (leaf 732911280207620468745741565960)) (.fork (leaf 138003407855771) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 123705863938201)) (leaf 55056939)) (.fork (leaf 129207986053219) (leaf 62127843418185))) (.fork (.fork (leaf 44535523156041) (leaf 69825498701855)) (.fork (leaf 5014110) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 65427854876743)) (leaf 822024830477183337389646970892)) (.fork (leaf 66526426865689) (leaf 89619526868995))) (.fork (.fork (leaf 129207851573347) (leaf 476799378221)) (.fork (leaf 132507057627309) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 87421711769627)) (leaf 69823350956087)) (.fork (leaf 85214097530891) (leaf 50467438656))) (.fork (.fork (leaf 4276503) (leaf 18144022454295)) (.fork (leaf 58384717) (leaf 55630449))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(monoC true 16 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4211019)) (leaf 911196408632676376074215096368)) (.fork (leaf 123709622509781) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 70926889590881)) (leaf 53582199)) (.fork (leaf 59928820162629) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4473303)) (leaf 58383297)) (.fork (leaf 127007083520135) (leaf 4243757))) (.fork (.fork (leaf 49796268086) (leaf 38655893521)) (.fork (leaf 4210967) (leaf 95118293082253))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 123708011454617)) (leaf 120407194820635)) (.fork (leaf 990414902064898750246514917392) (leaf 442032743119))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 110510650499207)) (.fork (leaf 141302345244833) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 125909316690019)) (leaf 599)) (.fork (leaf 68727597867061) (leaf 440556167885))) (.fork (.fork (leaf 57465681) (leaf 1010224360840251973481186525208)) (.fork (leaf 668530540958600925356459376646) (leaf 35736342749209))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 130306155323469)) (leaf 43432789811215)) (.fork (leaf 4334095) (leaf 4227345))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 56924943)) (leaf 46440415236)) (.fork (leaf 4506001) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 53762445)) (leaf 30238650343447)) (.fork (leaf 120406926319643) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 117110136316053)) (.fork (leaf 812149115899509316028228730888) (leaf 4473337))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 72018481422339)) (leaf 629)) (.fork (leaf 112707257344069) (leaf 70925010083873))) (.fork (.fork (leaf 4571523) (leaf 54335955)) (.fork (leaf 80823433846787) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 4571567)) (leaf 56138415)) (.fork (leaf 100617059360903) (leaf 137997233119339))) (.fork (.fork (leaf 58384665) (leaf 68725987057741)) (.fork (leaf 46732801122309) (leaf 4489645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 103915728511021)) (leaf 119307280490633)) (.fork (leaf 106115691372719) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 54696447) (leaf 53975463)) (leaf 136903762026697)) (.fork (leaf 935920755438411884356153589818) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 46173003905)) (leaf 653)) (.fork (leaf 88521223381137) (leaf 4334095))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4309291)) (.fork (leaf 434515632827) (leaf 88521223397525))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 133606435217507)) (leaf 114912724066449)) (.fork (leaf 117111747322053) (leaf 4456897))) (.fork (.fork (leaf 128108608430249) (leaf 4260225)) (.fork (leaf 35737953558581) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 118207768879239)) (leaf 4227333)) (.fork (leaf 16516663028424859803) (leaf 17044242358287))) (.fork (.fork (leaf 16480603444543774819) (leaf 693292364427729395758477246472)) (.fork (leaf 123705863938193) (leaf 136904835670185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 445120127705)) (leaf 4530727)) (.fork (leaf 575) (leaf 85216110813211))) (.fork (.fork (leaf 39034206347267) (leaf 97318390243373)) (.fork (leaf 70926889525345) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 137997098901563) (leaf 99509896421429)) (leaf 250)) (.fork (leaf 1158785629363652716749034520660) (leaf 4260121))) (.fork (.fork (leaf 55614063) (leaf 18143888220177)) (.fork (leaf 53331750395977) (leaf 65427989127267))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 34638307581975)) (leaf 138004616012003)) (.fork (leaf 1208302022488926717672722595944) (leaf 102814874558491))) (.fork (.fork (leaf 4424185) (leaf 55827081)) (.fork (leaf 792339658304644129070137081888) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1188490447982663666200514658400)) (leaf 4473301)) (.fork (leaf 67623924883483) (leaf 4972590))) (.fork (.fork (leaf 42334217707533) (leaf 46732801155093)) (.fork (leaf 57731273482279) (leaf 4489713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 107212249784323)) (leaf 35736342749201)) (.fork (leaf 1064685864255900868649226977326) (leaf 58384695))) (.fork (.fork (.fork (leaf 470893077275) (leaf 105015105872015)) (leaf 31339772813337)) (.fork (leaf 101716972740661) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 1064700371882249584611597336622)) (leaf 114912858317001)) (.fork (leaf 4235779) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 4571585) (leaf 472369652513)) (.fork (leaf 4227373) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 85221748859011)) (leaf 4325661)) (.fork (leaf 99515801968661) (leaf 35738221977645))) (.fork (.fork (leaf 4456857) (leaf 24740957888517)) (.fork (leaf 101716973658265) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 29139004465157)) (leaf 4571537)) (.fork (leaf 437334549187) (leaf 43354087511))) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 15935667331822084195)) (.fork (leaf 4407703) (leaf 109411541508227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 53221707)) (leaf 4587989)) (.fork (leaf 100617059377319) (leaf 4571545))) (.fork (.fork (.fork (leaf 51809779796) (leaf 109410601984131)) (leaf 87421577486363)) (.fork (leaf 4555201) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 643)) (leaf 4596271)) (.fork (leaf 4432411) (leaf 16512123694669062235))) (.fork (.fork (leaf 136905372803241) (leaf 18144022437911)) (.fork (leaf 68726792233005) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018271867) (leaf 1049843277800703140339202981928)) (leaf 87421443301511)) (.fork (leaf 53330676293663) (leaf 58384765))) (.fork (.fork (leaf 53926305) (leaf 673482905652448238364382052360)) (.fork (leaf 1267728283084202655529647472768) (leaf 4374811)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 4292941)) (leaf 132506789159081)) (.fork (leaf 931005867408065628105368862776) (leaf 54893079))) (.fork (.fork (leaf 54663675) (leaf 138005152948451)) (.fork (leaf 1015176725534081272640691126410) (leaf 57990033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 123709085556937)) (leaf 85216110796811)) (.fork (leaf 461496689413) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 4227393) (leaf 33538661785629)) (leaf 67626341195803)) (.fork (leaf 133605897822307) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 106115557138605)) (leaf 4210959)) (.fork (leaf 69827109511271) (leaf 53188935))) (.fork (.fork (leaf 112706183635021) (leaf 990414902064898750246649135120)) (.fork (leaf 615) (leaf 78624276406403))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 1109271653573455062323789299776)) (leaf 4588001)) (.fork (leaf 44) (leaf 121506840682651))) (.fork (.fork (leaf 476933612333) (leaf 35737416605713)) (.fork (leaf 455456154355) (leaf 56629748359175)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 1158785629363652716749034913876)) (leaf 112707257376845)) (.fork (leaf 76425118900227) (leaf 99513654517813))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 66528440164439)) (.fork (leaf 66528440279095) (leaf 1163730740281207899548793618518))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 461630923525)) (leaf 4325749)) (.fork (leaf 106113677861009) (leaf 478410187567))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 4473257)) (leaf 58384669)) (.fork (leaf 48934106505241) (leaf 132504104607917)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 53332555702301)) (leaf 4456953)) (.fork (leaf 123709085556881) (leaf 476665144109))) (.fork (.fork (leaf 66527500754985) (leaf 139103053717709)) (.fork (leaf 54303183) (leaf 4358523))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 4440501)) (leaf 4456879)) (.fork (leaf 85218258542619) (leaf 16512158879041937563))) (.fork (.fork (leaf 450892194535) (leaf 4325657)) (.fork (leaf 56531679) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4260113)) (leaf 74225826193411)) (.fork (leaf 132506789388457) (leaf 452637237995))) (.fork (.fork (leaf 47834058006599) (leaf 102814740209691)) (.fork (leaf 140204578857083) (leaf 66524279136309))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 14844950634499)) (leaf 57088803)) (.fork (leaf 16516610251866202171) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 16079760531812474907)) (leaf 4456945)) (.fork (leaf 30238247673863) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 128107668906183)) (leaf 66526426882133)) (.fork (leaf 31339638497305) (leaf 24740957921293))) (.fork (.fork (leaf 55220799) (leaf 132507191861423)) (.fork (leaf 4424085) (leaf 57809787))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4563499)) (leaf 4407743)) (.fork (leaf 137997233119323) (leaf 57826173))) (.fork (.fork (leaf 124801751244899) (leaf 35736342700049)) (.fork (leaf 4424149) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 737863646672391243276268879882)) (leaf 123709890928845)) (.fork (leaf 4407711) (leaf 123708011454621))) (.fork (.fork (leaf 67626206978075) (leaf 681)) (.fork (leaf 645) (leaf 4440477))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 21442020302851)) (leaf 639)) (.fork (leaf 457201197817) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4489665)) (leaf 4522465)) (.fork (leaf 4325725) (leaf 53614971)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 69827109511223)) (leaf 42336097181701)) (.fork (leaf 29138736029701) (leaf 5014111))) (.fork (.fork (leaf 35738356211743) (leaf 14844413698051)) (.fork (leaf 139100905971885) (leaf 58384753))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 97318389293101)) (leaf 436126442177)) (.fork (leaf 57105189) (leaf 470624609051))) (.fork (.fork (leaf 17044108140551) (leaf 62128917192781)) (.fork (leaf 16516663028425121947) (leaf 124801482776643)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 89619258433539)) (leaf 871577492225609516479488393296)) (.fork (leaf 53332287348809) (leaf 58384719))) (.fork (.fork (leaf 130303739125805) (leaf 136903761928345)) (.fork (leaf 4210987) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16084282273381965851) (leaf 454113813233)) (leaf 4260193)) (.fork (leaf 70927023349823) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 1030033818471898054197563752480)) (leaf 4227357)) (.fork (leaf 4424105) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4268551)) (leaf 111610833232003)) (.fork (leaf 53332555767837) (leaf 12645390409731))) (.fork (.fork (leaf 131403384938639) (leaf 1247920940039705221737177612408)) (.fork (leaf 114912724033613) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 55040553)) (leaf 72022507970563)) (.fork (leaf 50601672770) (leaf 4424081))) (.fork (.fork (leaf 43756789853) (leaf 812149115899509319876720771140)) (.fork (leaf 437603017411) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 110512261243017)) (leaf 1163737994057491022557568221270)) (.fork (leaf 4538777) (leaf 112705109844037))) (.fork (.fork (leaf 56548065) (leaf 55777923)) (.fork (leaf 68725718556749) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4366867)) (leaf 106114751766673)) (.fork (leaf 4530727) (leaf 55990941))) (.fork (.fork (leaf 141304224686273) (leaf 4268551)) (.fork (leaf 4506055) (leaf 16476112489837125755)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 18144022454287)) (leaf 95115071070253)) (.fork (leaf 52212482138) (leaf 66527500509225))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 467805692693)) (.fork (leaf 58186665) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 53025075)) (leaf 673482905652376172523805573128)) (.fork (leaf 4325729) (leaf 4342033))) (.fork (.fork (leaf 122) (leaf 43488321625)) (.fork (leaf 54532587) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 732911281978543932467369508872)) (leaf 57731273269289)) (.fork (leaf 53959077) (leaf 4407687))) (.fork (.fork (leaf 623) (leaf 4358465)) (.fork (leaf 55253571) (leaf 97318390276241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x155458f4b218aaa2ab458fc707163b27141a94b1b927e25144a4894b0d012c66584864b04062c5e4558b158a162382589c82707352c462c1802d16092c3e57e82ff013e1b2c325850b0b2623845278b0d84062c22585c84d0b16092a584c87f161224e449d881308a601cc2024b0995aa1f24068870100e6204c4a0845295cf2b5c482822902ae18dc56e4b0796062bf458384a11156142c3c6809f15be2384101807315ce114c4b48a4704912b9e2f284a11156142c04f878d15cd2c1e57e8b030f1a128404f896d12ea2c161248a430b252c0e2f28afd838a2c063af820310fe2bfc580893b12822bf2580cb0104ca1a5c3af82c7040623240398a1108a52c0606884050f922b5449c88131412282c22988c90b720b1c34b4aff927a250c57ec8f915aa204c57dc7010f912be64cb88ce95ef07943794af5927e2514340817095e729245288aec95df0f4c17f80eb0d6223f429880b510be1f0406484b30f7a0fb45248a51023601642b5871515dd2bc656882be95df246c016858315db164c4b4824895d724fc4a288f915aa204c02987c90e022ba61cd845295cf164c56f8a4f11c2114c101807295cb21e45704ae38b6a2b8635783b295bf2b7c4b48973049229144644adf8b26290c526824912d6232256ecacb159e2b6e1e289ef0d8127c65588acb0fe227c41e24ad99562271c3f84ad7920a0bb256ac62d0a552b4e25d806702fd2b4625d886d02fd2b3e25d83f702fd2b3625d87b502fd2b2e25d818302fd2b2625d83d90de12b1e25d80a30de12b1625d88b10de12b0e25d85e70de12b0629285a0957f0dcc2d04abd8de2189425d4abb8de21da425d4ab98de211ec25d4ab78de20c5c1fa4ab58de21e8c1fa4ab38de205cc1fa4ab18de2216c1fa4aaf8de21b941fa4aad8de202cc1fa4aab8de2232c1fa4aa98de218041fa4aa78de20acc1fa4aa5897606540604aa389760ccc0604aa1897600540604a9f897624940604a9d8de20fe41914a9b8de203141914a99912e168254bc0c10e2212ea54ac29d0b412a4e39b85a0952310fc2d04a8f82121682546c7ff0b412a2e28a85a0951307342d04a878ce21682542c3650b412a0e02285a095030d342d04a7f8b42182c12b4a7d8b421d4c12b4a7b8b42048c12b4a798b42206c12b4a778b4214ec12b4a758b4207bc12b4a738b42018c12b4a718646174c3784a6f88ea0302536c137018129ae2a980c094d301e40604a67910a0302532c5bd0181298e32b80c094c31e6c0604a5f87ce030252ec0c101561ec252dc0c111861ec252cc0c10bee1ec252bc0c105561ec252ac0c10e821ec2529c0c108961ec2528c0c102261ec2527c0c1101a1ec2526c0c10a4e1ec2525c0c103ba1ec2524c0c10cf61ec2523c0c106ea1ec2522c0c1009a1ec2521c0c111e61ec2520c0c10dea0c8a51fc0c107fa0c8a51ec0c1018e0c8a51dc0c10f7e0c8a51cc6490b4128de17e85a0946b1e2c2d04a338646127c0604a31864605940604a2f8646211c0604a2d864616040604a2b819e0c8a514c7c70645289e2688322944b005c1914a23924e0c8a510c6550645287e1848322943b1e5c1914a1b8646043c0004a198646201c0004a17864614740004a15864607540004a13864619cc0004a1186460dac0004a0f864601240004a0d864623bc0004a0b8646187c0004a0986460b5c0004a078c1e05fa502c2bd02fd280e0bf86610975280618d817e93ff05fc3d484ba93fb05fc25a84ba93f705fc2ce84ba93f305fc12784ba93ef05fc37584ba93eb05fc05d84ba93e705fc46884ba93e305fc30284ba93df05fc3a784ba93db05fc41683f493d70e9c12b49e98106095a4f3c5c504ad27961fa841902fd278e1fa84e502fd27861c683f493bf21cc1fa49dd8b520fd24edc25d07e927661fd83f493af1eec1fa49d5898a0fd24e9c3f508a21bc24e8c3f5022a1bc24e7c3f510221bc24e6c3f50a521bc24e5c3f50ede1bc24e4c3f509021bc24e3c3f5029e1bc24e2c3f507621bc24e1c17f02161ec24e0c17f10021ec24dfc17f0a2e1ec24dec17f039e1ec24ddc3f50b2a00024dcc91704ad26de3d882fb02fd26d63d8878902fd26ce3d8849d02fd26c63d8816102fd26be0a08256935b20c412b49ab8aae095a4d4c20904ad269e3508256934b0e9412b49a384ae01a42d049a184ae21bc2d0499f8b4a095a4cec25704b216824cdc257097e16824ccc257030a16824cbc257016e16824cac3d504ad264e42887b0932309043d8498f8db61ec24c6c0a90f61262e45f87b0931317cc3d849878f62020406049858f62223406049838b861ec24c0c7b104ee03024bfc7b1082e03024bec7b101ca03024bdc7b10fb203024bcc7b109c603024bbc7b1034a03024bac7b1067a03024b9c7b1003a03024b8c7b1121a03024b7c7b10c7603024b6c7b105e603024b5c7b10efa03024b4c7b1092603024b3c7b1089a00024b2c7b1101e00024b1c12b04ad2586410825692bf151c12b495d83f6095a4adc68f04ad25661c9825692af00042d787b092ab04ec0004953905e00024a8c69f0001253e00087e90645253600084f70645252e00080310645252600086090645251e000875106452516000845f0645250e0008819064525060008539064524fe00081ed064524f60008385064524ee0008061064524e6000886b0645) (q (ReplayFast.packedGroup 6 0x2df457f4c79867209d263bc11b00b215aa63ac11b00b220ea639c8c511e931c6495826f17c304e45f0823915cf00bc573828498df10cc3714c65812e1e0463287de98db18fc3614c5f98be15aa635c56508392c7e58f879d006931a6117806a98cf213c3994c658aca20dc20e81270c7e2b8c117825b00d5318e253862695c7235c571860c98c31b9c3a44af39156128421183ff06321b9c3a4837f090a0a0c17f864b10761b2c5798c5f80b21ef408d86f709660fb262ec3ed0236016262dc3390279306e08d822300b2306a62ccae51532074262bc0d910a9315635880b50a6223f2629c70709512f860e5810717c20f72628cabb0669313e5e8840a989b1664625c8cd03ce18c41db8be2989323e44094c4795622bc43f84c45824e01ac41b83c90fbe1e02621c4a7030131065a08bab16ba276647f89d90a6530fe5db84af0a861aa261ec31d0ff530ee21d8102981728dc6054ab396fa05f2520ca4107ba072c2898ab2948327ec4fa864f084a2b2c5678a4096230f4c4bb896f12362c42520c3c50d822f6c2b94a3f947628fc5208b890eaa30e6348811901e130de54b821b17cb1ef40c586f70f4d30ae3e084b307da046c02c856b05062c64615893d1272309c2858813080a2c1c21186b111fa14c405a885f01921ef452a8a5917c92c664bd897712de2c6261aca03071130ce3e6899b04d12c66587824914862914523859316322322587cafd161e192c4648a4d0b2530c625c8a2104a530be4ac8ba105d230b60a5898b043130ae613850b15de04043e084b307da046c02c856b05062b7c41388f915aa1f240688b0708461ac447e8531016a217c06487bd14aa29645748be498532c0c4644c278f8212cc1f6811b00b215ac14182ff11561b2c250864b08462bcc612c6b10f7a23f4064853110be02d2611ca0908a5308628586cb0491307e2508bd915fa2bca60ec223183720ec47e84230a6212845ec80b515fa217c5798c1981921ef25bfc713040215c451b8b7f05ee180c603817c97df2fbc49b4c179782096c4028b770249305659a8961168212bc5984c07864a301c0ba4c13980a1fea608c09906720c7a607c3270232205257fcb970f592ba64a38ae915fd2b7e17f861906be142c45586cb0c962b7a600cbb1150e04146004c0d8ae21eb2605c60302e930265078a151611301e427818c980b0c7449b4c038e3a22b2600c14d0f3d2ffe0cd87cf117a1a142414bfd86720ee25fdc84f064d2fe625384c697ef1bec5704bf58e3a06d25f9c685102a22f442787cf064e066c5c2859097e317d45f7c31d00192fb6195843b00112fae49b831d125d2c4e50c8a151192251c4b98aff08a62c4c1cd8adf104e192c5f48618962f25a44b585931192192c58b4be99156142a5f3c0eb05fe2bf436584a10c96142c211859302e225cc5068be591922c24581c8e104052f8e27a8be30fc6059c5814be3964a05c410189f1941a284c5844af195e227c437881db07e927c64f884bb089205fa4f8c3f50b8e05fa578caf113e20fd413c817e93e312ec39f817e95e31bc429183f495672acc55887f113fa2bc258fc555163d2f865f0864f084a27dc4f88573159e2c8a5f0cab10fe12c8e5ed86c095672acc4e387f0956704e45538ab31396097c07c86c30c7e10742b2837707d22c8c1864bdf884a15cc1e24bdd8376025c3c087df0d5a23d446284a90aaa2aac207830d07d20ddc2b2841d0c7e1b0c07c89cb04bd2f6e482863695af2b5c0ab4bd98f1a2c0a57ec09f15f92c063fc8b0097af18b441c4ae1843a2b825eac08f11352f4e2e7828097a303a43f04bcf89e206b25e6c34900512f2e48a864497930be43c34bc78936057a5e2c8450afd2f0e11986c697830f3c04d4bbf914e17825dec28d0e512eee21780fc97730d6401d4bb791ba18525dac2c30eb52ece235812c9763208c2a44baf83fe1a4a5d6c39700dd2eae06587c49753132c0c94ba78662004a5d2c9230ca12e8e1828790974321342c54b9f84761b52572cae5075e16825cecae5011a168254cca9915c92e6e2768ae4973306a45724b97868e2b925cac02515c92e4e4888ae4972319045724b8f8f0a2b925c6c49915c92e2e0ae8ae49713098c5724ae395ca1be45714b8795ca06445714b8595ca0cb45714b8395ca003c5714b8195ca24845714b7f95ca1ad42d04b7d95ca0ef42d04b7b8c5a01b25bcc87515c92dde2d58ae496eb09845724b738c5a11141914b7186c22b8a5b7c8e515c52db61658ae296d72b8c0158256937326e45714b6995c6191c12b4b6791522b8a5b2c5e315c52d8e1478ae296c31cac5714b5f88622b8a5aec0ff15c52d6e3fb8ae296b3141c5714b5783822b8a5aac35b15c52d4e572865315c52d46572830715c52d3e3c98ae2969b2b8c2528ae496972b8c11e8ae496932b8c36b8ae4968f2b941f08ae2968b2b8c45d8ae496872b8c1518ae496832b8c3668256932b26545714b3f95c6091c5724b3d87d62b8a59dc0af15c52ce64638ae2966f17ec5714b35855e2b8a599c74515c52cc6316819c965f177c24a84eb0d5a085c3ef81270f0220141e4806a965b2bbc0804b2b8e4a272c12f4b29801a2c9e18e847c96270bfc50c8a15141e2c3c36588c90a16251c57f86191626114a592cb0315fa12843c688ab013e142c4708ade964716fc58e4aab9556) (ReplayFast.packedGroup 6 0x33a65d58b7d174233a43d24af98b5a0c624cec99d1336048402f8b4113b22d1c5984cbd93f227cc6834c9b895e326c5d08af7043232f457c8c89163203ac35888fd0a6202d442f818f18561a3401c85df092a33142754c89956e05c264dcb41127a24ec4ff8983041a0a1c26d838719362cc257bcb41127a24ec31588f7050e227c106868b130626c44db899e95f312bc5a0893d1276260c1068143050e08ac26d83870b362cc45a58af9133d32f62578b41127e24f449d8cfb141a283c0b8825f08461ac447e8531016a217c0c7839106ae177c24a84eb198a260c1068143050e08ac26d83870b362cc45a58af9133d33160458629095e2d0449f89b1136626dc4fa89fb133e0e1c34581f10a7a207422e8287113e0f04115883f188e202c22a82dd0ab6036c1978363166233145a38b3d09522b4415f82ad118a1e7447a86ad042e1f7c0938781012e32f43798af708e22f5401a84cf094611cc6448c3f06a223643524afd95fa092268bcba5042927364e68b411692345a613cbd30912275c3194c1b941e23e449f825f0a021a345d28a0d02e2306c613882506252c3e07582ff07a604045878bd905fe0f4c0808adf104e28345098a1717ce284c5068b090406285c4b588c911c20bfc58b83d30a2231ba5f3cb0915d22324124820311c217a46374bd982e2108c2508bd91156164c58089690dc617a41244b1581d60bfc1e9810114b62c54506817114b6295c5298a4b08462f9c5ec8aec962b2c545864aad94362c6c12f8aad01f227cc4fc86c31a162c8456786c117b62b62685cd0b0c7d33be506818f19de217c58c80b51a0203aa625c0c91895348e5e98b4d168e2402690ca37157e2a543018175059a319c0c64d1f930a075a68ec6ab170a225268dcba7007d2aae4e58aaa9a3323842a64d178f422d1c0c48b31091a09c263bc89f0d16267a588c53508b13436686882695df1f0457784b316220fb463b87149a2b1d0c47a4d138d5a1f7a688c99503d1343e31681c299f310a45a385da960b1f0425983ed023601642b5896d12ea2c1407586b111fa14c405a885f01921ef45248a51049233e42c94d0d86be2322555c555081e0c3405681df029209f4011857b0fe61c94361825f0c7e2aac685c41d095215942fc83769a13034420287c9102624e456a4d0798fe34165678b22955b286c58d8aad04be0c3407c86c30c7e10742b2837707d22b4415f4d038a0207e2680c53111fa1ac267fc9cd17562d0447f811d113e1f4c32e8b31169a1e8262ecc5d0ad533f65db88f114461482645c3c50d821ddc6454b0585fe22ac365864b160927665d5899513b133ee2508bd915fa2c1267ccafd0c961c54141802d0d96142c4708203161228340b84cf795322ec43cf4cf5941e30ac0b84cf395322ec40828856993b32746774b1594b6295c5298a4b05fe2b7c58b882704922ba43658b15119133c602e8b490ee933be0c78c4d10be1ef405a8a490a62092447e86b1161d33b621d832a99372d2c64d4b0f95fa1284075842315be05c44138a0d1426285c5748be7130e2c3a675c95b0b761db2674cbef0f59339e1f88b8710c9338e5d88b6919c5339638f85a701e5338e3e58b5f0a5933865be87ad17de2c2a66fcba501e5307660e81b499bb117464d4cdb903e1bca66cc2290ba9335e0a8889c99ab2ec454c879f069612b2595c31d0f5531c615f8c7103be052413e80230af62ad45954c89927e24ec6444c3d987a1eaa607ca85029a2c72658c84b17622a644768c0f1961334e61d800899a3108c5ec8592987330e45c44ccf964e24ba666ca8b149a293c0a68b1d062224bc15383e30e7624dc5b9857115fd31d61f68c750625332e19c809899932ddc40285ca998f20146324cc5938a15543838aa906a5330e5b8893295b710941df85730eee2b6a660c7fd0e72225265fc6ad01cd32f60dd881f03f230ac2808a0f04bd32ee143800714012fde2828bf6963b2a645d885110f3d304e02d8c12988f2b741ee8513188d2ab65568be1163932e65e08932996f129c0c34cb588d21bca589cbd11625304e5418b7d0b1e139c6098042962718445894cb38aca1c3c0fa4c7b98f61fc2658c8ed1096120a607cc0f0b2132be3de86f709652b5e04a83c515ae1752656c69117112c4e2ba8c3295e72c842544add8916193c21283bf0ae61ddc56e4c4d89923132625c17718952b9e573858697c7088c5f14c7198e209125f0cbe10b7d304e6098252992332443f34c1b837615141ff83190dce1d241bf848518362bcc141868d0a16140412f8c0916062c4a64bcc9711e132ae001843b0cc532a612f8ca78a021a32652cac3158e0aea651c31d09f532863b58c9f8876000a64ecc4d142628345848203142e25bc0c784c910be1ef405a8a510a622c5c47e86b101d5326e4f189e5133d326645e81b518c9325e1f28c4310cd32565ea851899271e041e44c918d821ddc35b4c8f82320c9260dcbe30f8212cc1f68c1a991b0c742fa4c8b8d6e22d43f3878e99132ee433c4c87863a222a63fcacb18fe311a56ccad9159631fe2898c7f07893216368872299070a0c3254c1d8e3a1a12634c63f18d1309e5f187c109660fb408d8059184e2c0460e86e2990308fc4604c7f8ae60f74212864e98fb19bc34e4c7b87ba144a60ccc1910bd2b9657287ec983b2bfc60e831295ff))) (q (ReplayFast.packedGroup 6 0xc743ca498381621d9c4c14e23816209c45984a0191321edc5004b4f913213345a74e21913220744cf4e1f913217fa70ec89905692e2626181fd1711386e261816b16e5386626187189c2f130c4754da386720b3c6d14a5f86721b8452f494d86721bfc4a64e1586720662709c33902c5384619c844e9c1f0ce41e34e0d8bb208344c14e0b8bb20c0a704c5d90715381e2ec84969a3f14fc4048d1e9c0b14fc3e98b309c071b8c11a82929c031b8c1e984329bff1b8c4558b00984723242fe835f0265346646485fd1a32308a6fec71d10ee2e22540c71d09f22a026fdc71d0486297a6fcc71d0be22dca6fbc71d02d92dae3338b6a9beb030c5004df3898228026f8c2b9169d37be0f8899e9bdb11744cf4deb8222347a6f4c4471a3d379e39e8d1e9bcb147c68f4de38a6e347a6f0c479130534de1c18d369bbf1c245984ddd89b62cc26edc05f166137662d88b889baf0e545c44dd58fd62a026e9c85314bd3746038894c9b9f1e3c45a4dcd8f02025a6e5c3ff063137263e084b29b8f03ac17f4dc587a604025f1c8fd17c52bee2378afa9b87209c57dc39b15f5341e4fd89f51a0d33fe5e08c39024927364e68cfe98272eac6094cc1974a330251fcbc1147d30fe0d98c3e95ab2dbc56a4ce5974a3392675cba119d530b65d08c2c99932e946644cc39782330a6e0cbd111d136fe5ea81d09b7b2f2c02b4dbb97960b8a6dccbbb0e2d36de5d288a29b6b26dc4674db3974212c26d8cba110b936be5d085969b5b2e843d24dab979a17226d4cbcd04f5369e5d388e29b4b2eb407d4da3930e1d826d0cba10ed9367e5d687f49b3b2eb40df4d9b975a140a6cccba50e3d365e5e9848893db27b40e34d95978211826c9cb9d033536465e986ec9b1f2f043aa4d8d978204926c5cbc1057536265e5862e9b0f2f2c3b84d85974a0eb26c1cba5011136065e584829aff2f2c47d4bc397861f5a6becbc309bd35ee5e180e09af32f0c0d04d77976e0db26bacbb711e135ce5db81d89ae32edc0254d6f974a172a4a6c94d080535b65e989009ad72eb40974d6997a6167a6b3cbd3017935965d3891e9ac72f142c64d619796244a6afcba501e535765d282889ab72f2c0d54d59979613ba6abcbd305cd35565e986329aa72edc0424d51976e0eaa6a7cbb7112135365db82109a972f4406a4d4997a213526a3cbd506cd35165ea88029a872f2c3214d419796009a69fcba1043134f65db855e9a772edc3544d3997a21c0a69bc94d0ec534d65d0847e9a672e842b34d319742052a697cbbb109134b65db86749a572f440214d29974205d2653cb69194d2c6654c8b189a4f2a845e486c899e72a446794d25934e276268fc9b91a3d34465d58d10963b2e4c58e4b1385b22c4a62ccbd518b131064d38c4095ff2eac57f4ca597823292571cbc115c5339e5e98ce6986b2e9468e4b7b94762dea598cb4116612dae5b58c3499e32f4c6784cf9974a33e2680cbc10f662d3425e4c3397a230ca617c9af185d300654c8c00981f2e4c6074ae195c20de256ccad91a02030416d84ba9a0334040bf83a9097534063d8834101812b6656c8d010f62007c0604d0182fe1a9c25d4ad98182188425d4bdb97b62b6425d836f01812b6656c817f041e12ea56cc7b1121e03025edcbdb15b21ec431e80c095b305fc2ae84ba97b712ec33b80c096432f044de89c1062a2cf425e4d0b95322e4c58c4b0d97a20b32576c127106e1f7a637c43b0ad92b565e08859082624ca653cbb100aa087c296494f975a1c9a67dca950c0628dc5854bdd975a10b2606cb7d175608046064a41925e307e18e86c499df11943ef867d0d59327606980df01e5342632f8c4996e60ce439d4941977603b2611c5b904ca1014611894112763122611cc231a11335e373874906fe335a626cc4d193a25bc0c7885f016a14c447e86b101d60bfc1e9810119dd3276626818f10be02d429888fd0d6203ac17f83d3193931360b8818f10be02d429888fd0d6231342118c1e960b2c145208bdc960f0c341f44b0595a2260415f4a198c522c960458aef89d6302624a85df19eb33d41c88c0912de00e43468aef020233bc5924c0999ea0e4459280390d1a2bbc64ec101193931c60948aab95a22aac65e8c70964b05c467a8391031e217c05a853111fa1ac42118b250406302460f8c4d06ae0e4267ac0390d1a0d5c67a4c2b98561a342808a19160a097a57acaf514162c1a615caf5141630aa57aca1702e133d667a8af5127e23e46154cf599ea097a60fcc1f0f7a25dc4b78cfa9813302412f893f11f2253c5844a15942a329c56a4a15942a253c12f4a1394262824583cd0908462c1a56aca13141230aa509ca1302e12bee57d8ad4962f2bac08083d305fe0a0c57a4aeb95d62c1649f894512920de24a7c93f128a014a5f3cb030a162f9c4a7897f16092c0e5f38b03129e24ec6864be7928e2b844644d0d91f22c2267aca1b19e92b865708d0d018220cc1914d0d9a1a1ec43bf80c09a1b0004421832295c32b8468680010af20c8a686c7b105ea0302570c0c1028a0c8a60ac6bb113e1f4c60a85050df62b82575c949129634345754af59292252c57a4adf979a0a9439c870c97b32f4c1284ae99812080c50c8a150c3223844138ae91191283e5078d09160e286c2118170998b2f344494b1997621642644c7130ae2) (q (ReplayFast.packedGroup 6 0x15146e681ba9e2f2f1c2678de316762bba78acbc7099e378c59d8aec9e27041456c4f1183463bfa4cccb471bb534ce69989991a69313e4f38c4e9e1f16247864b7187be2dc45b54f0d9666258c6f14f0b93d62daa75ec96f12ee3af2784ce631cca26944d98caf18e927be64189691d7d2b5e56b8cd913de2c8a783c91b1c9a38044b48e489e0b258c45b8de29e072d245b54f0189c20bc477fcb2317bd3bf64f38d489df731e41a74ef9985a25745fb4b0591063502638cdcb18e22c142a24e7b984624f44a189471cf53bde0058ea29deb2cd47774ef392ee32ba778c9a907863522777c4af1bb53bb673a89311b593bae4e28c529d0336dc71d8746987b089c5dc4dbd899e1dcc6de4df9949e29346fc4d09966e366257ac8f900a62b8470d4a13948e29145b94e7d9c0239f45804ee795523b9a507ca0f14262bd46fc4a7198aa2f8c5078a1315ea2e5c3ae8c8919c22c2c5388d089acf359c61e8b0c9dd3371c7748a1117d2380472588811d013ba67288cd11bfe290c4408afc9dcf27145688be09dcb0a5c5914ee38b1e3702682c77b1a093b8610088251c02346276fcc931a262b446394edd92b224a46164edb964e39ba76cca4914a23b5e6418afc9dab133c12d8ac715c53b4e508897712de31167288cd114862bf267accf5001612bc6224b2f965e33d2768ca830ae22e5c41289671d9f328468b4e8d9ca63a32766cd13197e03d46494ecb8e72074c5768c929d93278c4f28c769d8f2d7c6af4ec5929a0c7a761cb5d1cb93b065f48dc918ba3afc5218c829d7f394c6104ebd9c923082759ce531d653aee5cc8c309d7329445248eb799a239444b48afc9d6b372462e8e5314a22924759cb011d4a37fa758ca8717323032757ca5114922bac66b8ead9b8a246c724896918993aae49e89431d5323e457c4ea79b9231747298a5114922fa46108ea592d2320a50ccad114313a8e4b08b3d1bb525ee4bd8c2295b7122c56d4ea19b92317438a8a431492371c7248e9f98aa25dc60c4a11941a2c0c508893d12862be2735cd171cd62ba274ec04117ed2f0e3908bc298af2aa45588c7d18ad3a3e4fc89f31b9e2b2c5678c909d37290c7244d5b937a26fc6ad866b1ab13a366ff8b011486320a4bec97d12f23a3474d897114862bf4526897d1ca23a347474e9b94223342574cb751add2b664b88afd1d2e2b644be8979130239246108ae9142231b4641854518bd3a6674b89791c922b644c08dff1c02320c5748e9398ba31b47494a11942e3a3a741ce831905346668c8a110bfa18640994a11941628445844e9795b22604638871519ae317474acaad1d2715146574e918842119c6d68b291a2d3a3e61489f09d1b2fa44bc89711b8e3a047254e8b9722259a735c8a51cd53a261eb8cf09d0f2e44541822704363a164b38beb19ed3a0e7298e81948630825ebc1e317ad39fe73f897d12f225c47298c83149e29345218d0d184230a273fc97d12e22fa457e8e7d948e29146148d0c992f2edc5be8c9697ff26145ce8bfe95f7014c2298813119217f411a872f0cd22bea5f9cbb115322fca5ebc8f900a62f5a670ca8d17563382609cbd1182532c65498bcb196133365d58b9119992dfe5d08bab16fd370e0298453102623241af8dc29cf7014c22988130bfa00f457d4ae5940604644508ae49b6b265c05881791b6939e64cb889910c236d26c9c985098609b46c94e77932e17641f78db49ceb261438e87cf1b2539ce4cb824d1b6939c64c284d91b2539be4c280d71b2539b64c2840d1b2534760e48ba50d2a119c68e4c07951a2eac5cc8a3716fa2e8430b845b0fb6301c1294e6b947a2e8c07b4a9b976a2a6c35e4995932a2eac1c04e69932a2eac3434bc997922a8404e495792ae2e7c1e54e67937a2f1c2514965974625943dc4e6596d22ec43414e6396d22ec402a4e6196d22ec41bd4e5f932a2eac47f4e5d932a2eac2994e5b96d22ec40f24e5996d22ec42964e5797622a642564e5597622a6442b4a97975e2a5c0f04c51979e31424b3cb7d17561eb2559cbab156530c65d58b7d18612efe5d58b7d04a52ee65d58b7d0971302e54a8ba118152a7654e8bb9154a1b724ddc9bb177e259c4694af980a6114c40986191b8527b65a9843713d9312e3de8c4b031531c63de8c7115f131861898c6106fe12125f1c31317c602d42984c8382e2320c2c94cd199a205c266bccd702e1394e0b8828305fd39460b884230941393e0c587c10f4d393612486e30b0610ca580c2490dc61b2c5804c4d8492160c0804b0786a600d4383879c97c30d4c15f8be1160d30261a9803517c21962629cc5306a5315e62b8352964b0afc2328b25118a013a639cc73057d286650c82ad057d2bbe5778217024d32fe0fa8cbf1811340e12f86f31a063132636c25f18da03e2725c59301d6192a724c02d0b25391e1e280950ae61c6a648cc910789336666c80949c8b19f42324c9380d6324c67a4ae78fe21c8c573851298fb31f43f84cb5806a1f443ce4aab955632d24cfc69b0a7a267a598c69b08222cc2721c69b1239390634d874a9c7f14d406d8b309c7b14d43114e3b8a6a08b271cc53503e532b608c8cac9c6f04642f64e35823224d2719c1190af92dce21d86d916e538c621d85609c5f10ec19f4e2d88760b42715c43b07a138a618e80a716e5389e18e82129c4b) (ReplayFast.packedGroup 6 0x269c76e4adb95b6280c63f50058c9e2bc463d50038536072456c4f4d96ea3d326bbca291aed4006203839d1dad3ffe6388cd6949331bc6dc4a5d8bf20ddc6358a5d149229446398ad995b23a5c7568aea9a131c2c6844f13814a3c4a7fecd5f10e236da7fdcb6313b127967478fca96432cf45904e9b978a344c1bb82ef09ba391457688db16ee360a7fbca390dfa3d1279fc467181e333c61a4f4596ea3d147374c4d9f2a3c6456c4e7f98e217e41bb8c6b1cfe31cc5298a5714b634347558c4d12d23fe42a28c6d15d6335c79f4c4d949631347fb8aeb18da1512755ceab128e30a273fc98112e225e474b8e7f18ba32bc2a28c6d15d6371474d8c4c9ff32fa47fc896f12e225a46578c7318ba294c64149e39c7e278c4f28dee9fb72a1c7ed4ff99fee31cc4c08979195e31747414ff794962f6c62f8ebe9b4728dc15b8da30cbe36c27faca47148a3aac5844ff38ae22ee27f8cfd115d93fbe5c88a85149e29340a68eab19ee2c240048571193e2ee2590c31516423fb671180649d073a0c5f44feb9b9a344c68a8e8f1f95368e0dc85091b453fa62678c649e8714247a14fe79d1e3f2a7a1c7351e8633527f2cf8318e62c545ed8c249d5f06ec2a28dcb1d4e3abc6544f2b8fca24bc7958cf69eaf28dc22d86171eae34a2535cb59061e36da5dccb91177136ee21e8dbb1b0229ac447894c9fab04147ea4f9192063e427f1ca3708b6152c3908db117e235ca7f0c6bb1abd31fe2458c7e9fbf1bf41ed8ce097732ee47454f4b92ce2ee61488bb899c32c2c6708f4b12613f765778ed586d23b527edc2011722322279ec5091a523cf46bf4fd78ae228dc543845b0a9634a40068c05180e3f5c5594fd996c62cd4702811d13b13f5e2738acb159e3f2c5918dcf17be391c648864f11aa32140718e5a9fab2e446744ec59dbe3b342368ec51d15315e6458c569fa72d642558db69fa328e45bc887d1ce93f3e4fa89fb19213a065af8e811cb13f366b8872116493f2e5788c569f8f08dc7e38dac9f9328dc15b858516153f1e6768b93001233da66ccbdf003633627e2c45b16153d1e7a380089f87201412d8cfc9e0f13a45148d709c07380c6ff8aeb1952372462e87151d4225a44c28c831e0e2842750cfaf142238047508e4c9f5f372462e8dff1d1a3ad47d74fc1862233527dfcc35145235ca7deca1f1b093eee4b4896f037615146578c5d162e32a47d14f99967a3e627dcca851726086c3098cf71f2f333c68b4b4996923e5a78ccb75150a2e4c54c8b7d0ae23e9c64f8fb6963706ec2a28dcb1b8a31347508ca916362c5c66b8f189f6f2b0c5648dd69ec72afc7b14fb5938a3e1a7bfca3911661bf440b8f7e9f6703d4110894c9d3f372462e8afd1b8e3a7c6414fb197d23b047d7ce9f1ca13eb67cf8a831f5720947d4c57115fd3e9e4128afe9f4b2b446158a150cca327c6fd88b316ea28e437e8e6c9f4730946684f9f9b922f8c63a8f9f18312ae655e8ab915013e867278c4b18aa3e7e4bb8cd09f3b23e46e14f9b96ee074c6b74f99862a38127cbc5a319713e5650688251999315e4e28c569f2704846ed8e5f17662f346ba494f91be2a0c57f831f19962e5c1708ac9129d32864128a8308ce15c46508c349f1b2cf47c64d899b0e0a546c44f91851625327c7c15916453e3618a8e05023a2762610ce4d14223a326e3cafd1b8e39446108a109f171a545438b9719113e261588e4113b12c1e6838555155227145834f8795ba27fc6428c569a3719ac68d4eab9d5630a24bdc1c90d2a34745948dac9e37290c626896f1e362cb462e8b1719513e065288c2b142a2bac6548be71f0a3e045f4896f12d630646118c55161228347284f8195d632a45f38f85130e290c6158a1518423b046e38a0d18aa2c244bd8f809f0b3aac68c4f83930230944be4f8194a2290c60c8c4d15d632a2751c00b1d453dfe5e5873916ea2ffa7bec58f19653c667248f1918b93dee14f8de29ef32a442e88c0f17db2fb46d84f77979a2c327bacb93181e333c6644f738eba2efa7b8cc63199127362ee89cc9edf2bb46e64f4997163d227a9cd811ea636ea7b6c9a90126397a7b5cb650d7e397a7b4c07b1abd3d9e59c84af1bd32cc46f44f65862233da669ca931722139c6698b189ec7047c2738b0c9e3725bc4b88f1a99a7334c5864f619cea0aa26e0cdc11b0236ec2c78f529ebf39e47104f5d883e350a651cca30019379e70f8de69eb72d7c72c4f598da62cec68f4f559eaa35ba7abcbef12cd3d5663184269ea710545e44f17953e31cc78b4f5183461dec65d4ca199422bfa7a7c9a516ba329a7a6c6fd14722ffa7a5cb851ce93d2610d8cf69e8f33b46d64f45964e2ba27a1cda306213d066c984269e7f39246e24b6b8bd627ac4858b6d16d53cf65fc8456983b360460e8ae29e53258c7944f3b97da3952661c85919853ce65958bd89e6f2fcc6c04f35996e364c5c28b189e67124419d8efe9e6301f409f82d315ad3cbe08b8e1f0b9a35846a185b30bd632ea796c9ad15cd3cae66a8d649dc72afc7714f2996761b4c6f14f27888232e278cca4914963c6278ec68903d63c7278cc97712f23c62792cb331e09366e2738c6897d72a1416981a71cae2fac61e4a419482366a791cb351e4325847774f1f82de33e278ecd33131e33e278dca5314a23c666398caf1a26)))) (q (q (ReplayFast.packedGroup 6 0x334462a8b0718312bde4598af69d2330c40108b1e95ef1ce47fb4f4595de2cbc7a24eb98bd22e4c51c84af00163b7c5778b2f02623d1258dceaf037615146e58cd71f62246c6548b1b15d53ebe49d893f19523ebc5608f8515a624fc6548dc91d722fdc76c8c751506315450a8c2b15823aac5848ad11d3a31cc50c8b3512c22d0449c8e9f183226d44d889f515ee3a444cd89ab135e340c5c8900d1bbe377471f8b311c0a381c70488e7002215dc16e8c571dbe08947338ba710522c1c5a78c05125e2e0c7da4b4f98622f346a784fd07461c2c5a789c513d93a4659a8af7136226dc4bb8a39150628645fb8961168224fc49c8e911a7e34c45d3854f1052340c583900d0dfa377c6ee8e211c0e279c4f489571f0e2eec3a688ed1e6a2fcc48c8f52980725845a0893b04d63b7433f88f71c423b2473c4df7895e2cc2733c225172227d44bb8d3312ae304c444870b160e399c57786cf08e63f4421c86651a762f346184c1399f235346af81f716b2259262bc9ff13f627d45418ff318860a647da8f63027e315a57bc97714722e745418b7d15a231cc50c8bf712c224fc50a88f715ee38144d589af176612bc00583291a063b7c5778f87172211b47f9887d157e047c3328c131bee300c55c8a9d0e613ae65fb893f19523b6450a8c2b15823aac5848e9d14322b446398b3512c22b7475c8cd11b8e3e7c2698b9d16fa15c45418e8116fa2e746398b3512c223dc0288e051c7612bc0058fd31dbe2bbc7d0846d16f22e344b38c9f1f6d3a0674089ab135e340c5c88cbf17222a0c5be8b9d18e612bc0058edf15de3fcc5bc8c9f1f6d32fe59885771fa63e8410d8cbf17222a0c5be8b9d08da3fcc7438c9f14c23eda65fcedf044a34cc5cf842b131e32fc67c870b15de2de47db8e2d110e163c6428fcaa027327c7db4e81950615c42698b35127e32a45fb8961168232f477c8da11dba3b7c26b8b9f1326263c6ef8b311d0215dc6818fd31b6e3fcc7d08b45063e086c7108c5b132e081a808cac71b293b666e48c5d134e3f648078ed91f45403e4d38b63166a2584269900f16c619fc70e8d24a01f368463f898f166215dc6db500d97222e745418b7d15a231cc257800b1dbe2bbc7f98b79193e3eda560c93f19523abc7d84e9d9b9231744bc8ed91f052e0e4768b189d2326c44db8961168224a426b8e3f1bdd2bde4b088f715ee40161358e049fb32d8c4b08b41136e26c47ec826b1e5b37bc58889d89d9b04147f74f5b8d12258c6f187991a7d32f64ae82251859311e5678c4694072e3c501500b9472002432d8ced1cea15445854c4795a6311c8058cbd15a231cc6898dcd037615146158a151a0e32bc62e8b1719522f9c60c8c551ca22fa47558d0d16123d6c5218dc71d9a3e1451b81c91e5a32f45688c731a26373468381bb0a8a32bc62e8b171952306454381c90d2a28dc1da8dad031a2fec6078d0312f631545218dc7188e2fdc4d290051d222ddc7518aee9d232f1449881c90d2a28dc59c89b912c22d0462382551d222e045c18b8717363a744b0826b1bb53a766f689971502186c74e8ac120122b5c5778b6f0da6002c65c4f2d9f162f8a7adcd07197a2b446398d131b9a06ec2a28caf18ba2c5c6548c1917ee28546158c551ca22fa47558d0d12c22f9c62388d50d1233447ad89a1150e2a145418f851a063e7c2038b5d1e1d3d6e6838cbd15a231cc6898dcd037615146578c5d162e32a460c8c551ca23eec57e900b16ea2e746688bf7142a30ac5f48eab16122f9c7ad8a3916ea32f45688c731a26373450a8c2b1d562c246868c471e5a258462381210d1231fc6ed8b471a493cb67c286950e260a6c776887d1d462bba7adcf9f16fa2e5c2b88c1b193e3eda766cb3917ee258465e8ad118e6344c6e68ea31bb63bbc3828edf165e378c0988ba7073a341679f8d029e1f36844c98e589d132f142f78cb916de2b5a802cab120092b6e00d8efe9e8b21f47a24a038c26345a805cacf15a632f45688c731a2637340dd8545185628546838bf7195e317458b8ca917ce306462a8e5117d237fc7558d0d1612258459a900b1406290c4c383b51b8e2bc456d87af1e46401c76f8f85150e28dc2a5845b1a5224c40068c051d122f8c5be85711faa30345598d0317022f342738ee915722b9c6f18f0f13ce26b4565819717be34146a44a03997a2b446398d131b9a28546158d07037615146578c5d162e32a460c8c551ca22fa47558b091a1a2f9c5fb8fbb19a22bf45ce8a3915e22b6c46a8f231dbe280c7cf8b7d150615c42368ecd1f0a1c4c22d8f571a522e445c68931001a340c7d08ab9180a1f2c0d78ab31eb6139c796500b95624012744c3b50a962a1c22d8a371a5206345fd893117ea0c846898dcd037615146578c5d162e32a460c8c551486371c59a89611d46376c5778bb30e0a3c345d388811a0605346008cf31e922e145c38b9517aa312c80485b715ae2b1c6c78bc5036e3a22804c93117ea2b1c6ca5007966a25842dd8ddb0e0a378a766c46d1e4607ac3448b3512c2134c6ed8fd3176624a47d08f1d1a6a2e345e2842b12ce32fc7668c43090e0f946b94a0383d61a2451c8d131b9a28546158eab1a1a2cd44b08b0919522f9c5b18ea31bb633945778bc510fa2de463f8f85150e1c4c2a5845b1a523bb400680a5191a340c4d28f9298ff) (q (ReplayFast.packedGroup 6 0x2af476489c9146e3f6c7cf8713150e3a7c74e8c7314323f344d489d1146e3f6c7cf8b630e262a1c59a8a1912c23f84069809119a2315460c8fb50c0636c4498818d1fa22fec5778f49001611047048fa116621aec43185a31b32340449689ba9fc328dc7ed8f9f16c61c4c5438b3514323f8451b8fdb1f3e2d8c3898a87166a32745778b791fa221f4776865b0a963d2476f8fa1182a3f4a7f0ccd118aa30647da86031b6224c47e88aef01be38247f049d195ba27447364ec99a062d7c55e8faf142a30ac58d8eab161224fc6548713150e3a7c59a8a3715a23a746398a1917ee258456e8c4715763e7c1008571191236b45c28931001a3bb47e88c050dfa0e645778ab31cda2bc47e5813501be373c7648b05135a32142738edf1f3232ea582ca19127a24ec5828ddd1bc2398a6d3c713150e28dc5be82010ae2081c23b8c5b1502197c4158d289cbb2d7c4d28e5c99771aec7634abb934a3f3264ecb35193a382435d49d1946e0adc37e8db11262063473a8bfb170a2c644768c851f953f365b18e9f166a3a744b08fd9183231546688fcd1dbe12bc702811d13b12af67d78a1518562c6c7558b09127e32a43898a871d3e2e7451b8e9d1432311c5fb8ba7014a0f6c6818b5f157a27445538abb1f3e269464d89c916d22cd47ec8da719752af649f8faf19523a7c0528d0307b62e9c58d8e9d142a30ac7558b091392286455e8a19188e3ebc5fb8b5f1be63e7c4e38b05135a2dfc4bb857104022d7c5438a3714322b745658fcb1b9e32147648603139a30345598b8d09ce3e8476f81af077622247978e64957b334462a8c1913ea27ec6454abb95762af45be8571157211dc1d04c9b96d225845a0893b1935322e5658c8b1f9537764fd8c9096ff2a1c56e8cb518fa32145bf8b1e960b28647368c911c3f2da44b08b411276329c2d982f11c3e3ee42e684d7160937ce5af8b69166a28644b08b41127626947ec8da71cda271c65d8c9b93d6138464d4cbb92c22d0449d8cbb1bea37cc6ee8db504d6267a648cb6912c22d0449d8acb15e23f2c6e78c911d9227ac64dcfb91cc5369e4d28b5f1b4e3d3a764c2f109c232426b5c9e70ade352a720cb5d1cb20ac472089d896872d0c6b54de19c3e378276dcb751cde1bf476d49cd980a00347d6c7131a5139b65548b1e954f2a9c58f4e71946a02947ed4e0d8e2636ba7a5c155171a3d2a7e6c54b16c628d459a8c7308b63f14498800d1fa232345778e09023a1aec72f8ce5179a2f143bc8fcc969333444d98c249b4f0ac472089d89e8f2a443898f471e913ebe7d78da71b9a344c4b88ad118e5369e7d78ad31f753dc67b884269cdf04c439c8c349f4b289c51282069e572e445dc8c051e55403659c89631bd234fc47b8e050e0a347a6f4cb3912c6065c4948de89f5f3ebc6e68d131a2a40347478fcaa01b3ebc6e68d1315a231ca7ffcfff12353e8e4d38961127618ac33f88f71cee38747d18e05168e34927d1ce1d12c22d041358fa31c41338e66d854f1356381e4b089391b4234fc077892912ae381c6ee4cc79b9a2bb46358cc718d1264e2698b69135630b46d084d713263ee46714f4596c627627d7cad3142a30ac58d8eab1a1a24ec7c28faf163628546158eab1a1a24fc6548e9f14722dd474e8b0915a22fdc7a28edf201a089474f8e9d18e62e944b08bb1172617a45428f191f3e269c7d28613143e3e845ab8e6f1796369c7fb4e6f934e17a450c8961168239bc4db89b113ea27ec7968b0713ce2d247da8aef1fa2196c7068d0a9cdf269c60c8c5519a232f433f8e1d1a493e964d38e9f0bd22e4c5d8822514722dd45d289611f4a2f2c37e8e6f164e369c6c24fa5934e2a1474f85e91d3a28644b08b411f4a12bc4b0867f11ee38747028b471a493e9665e8cd118aa30644db89b113ea27ec5838b4915de3f4432d8f491a163e845ab8f2d13ce38347da500d9a06403445986fd1f4a39c47368d931c2630ec22b8fad1d3e1bf44d582251d3a28644b08b5d139a3b246688c9b18aa268c4f38c1913663e1c7c48e5b15121d345ea8dc09f472d144ec4e799506259a764c9ab197a19fc70e8c40a01b3a7450c900d13562da425782251d3a25845a0893b1a7e18ac33f88f71c3e38147648b471cf239646538e21136627ac4e48cba9b4f074c5778f9911ee143465e8da71a7d383609f8c911b9e3f2a4e6c4af12c227a44e64b49895e258459e84dd08822cc45a48f8c9e8b28546158b1b1d56343449f8ca91d3e28e45ba8ad11d3a31cc5fb8961161204c47a28b8716a22e5c5c98f9f1a06269c7068ba71f45383660b8aef00162cf47048ddd023a397c5e68e0d0dfa205c39c8e6f164e32347a04e0d9d3a286449e893b1f46101c2388b071c193d1650a8c2b16363aac58481311a1a24fc6548e9f1d3a28645688bf715ee3d14681900d1f453d067838c34982f28e45ba887d1e82305a7d1c9ab16d23a744b08b4112763e8c5b48961168224ec315867f11ee387c7648e7718ee27ac1358e05168e396465389b3139228027d1cd3f1b4224a426b89c71f723e8c72c8b471ebe377a7d1c9b313263e8a7dcc117056239dc4cf4f459d3e04c45db8e9d18e617a47a28e09023a3a7c2f4813116ea3c647dc8f9f1f422d5c6924ed39da630627a2ca391e8938264b0800b167a381271ec0511c7a3532806c40708e2) (ReplayFast.packedGroup 6 0x2bb45db813104b620146638f710fde109c5a88c8118c6397c61a8bcd1aed33266348eef197a2ce474e4c179fa2051c0988c17170e3322524c5451ff229245688b971276295c4128b7d0bf20ddc6358c7315b22e745ba85711506404c4b34a49974e373449d85451ff2295c7f289610d1217e41bb8c6b149215140908c6b130225f456c8caf0bd231d46208cda949331cc5258a9f15422a8c5528b1517b632bc63a89a71d4640346d08d3f1d3a2e7c2158bbd044a32cc6348cc701ea29243f74ce3939217e41bb8c6b127e31b42a28fe519523ebc5fb8ce317e22fdc6238faf0bf20ddc635893f18da27247f28ca919c624ec2a28ff914ae34545e18ff104022a345d38a37127e07ac4f989f915b23a647898b23173a298c1ed8b351e46336c6348b5f0e2615c422d8c071eae34a45c38b8d0cbe00340c68c5b1c2238546028e37152e2acc6d3888709ce056c0108a7518a2351c58f8ae51f663f2c5d18dcf1aba01ec7234ff195a231ca5f8c93b1ff2295c2fc837717e228dc6e6893f18d62b6474c8f2318d22a1c2a58fc51d463fc44984bf195a231ca5e1cba7127615147fc8a571fca07ac2fc837718d62f0c5d38a370a8a258449f898112fa3a647898caf1e46336c63a8c69150e1c4c2a5845b1a522fc47c94bc398e6292c54f8aa115462c545ed8caf18ba31d47598b63166a3c8c7518db71ffa357c6348ba31c8a2f145e18efb18c9338e49d85451ff2295c7f2896103d61a242fc837718d63e1467185451ff224ec7c28a571fca25840f586890bf20ddc6358ba712f2292c58a8bdb18aa32bc62e8eb3166a3c8c8038c691bb63a7476e8c7f1fa626844d58c7517ca372c66d4979974e24ec2a28ff914ae3f9449f86890bf20ddc6358c73130225e44be8ad91d3232bc5ce8a61166a3c8c6348e071342269c4d58c7519b62df452e4ce399c631cc5258b1517b631546578c5d1d662cd4791900718d2376c74e8edd09a631fc7e989ab18ea2f9466d846d1d0d338e6e68545127e1a24635898112f225f456c8e99195e2cd47918ef718d22bb47e886651d5e31d42368a830ae23a2c6714eaf8242269c7a24dcb8ae2086c7954adb95ae2d847318ca715b53a762fc837718d62b6457e8c7319062f6c62f4f71976e37345768f71198d27264e48d131b9a3eec49f8ca91d3a286450a8c2b15823aac5848e9f0bf20ddc6358c6d0a8a372c66b891b15a22fdc4b08b411f5e095446a8c471d5e380c5ba8ce1146a1a5414d8a870e263e2c8058dad1dda3e7c32f800d19da2f1c2a886fd059221f42048399164e32347128aef1406002c59e8fa11dde2d5c76f8cdd167a2dd45ce8b931f1a2ba4744864e99bb340c5b489a519ba39b464d866b04ce2d2472d4c9b934a2d5c49e893b1e9e396464d89b3035e260c6fa4ce19a2637347dd893f19523a7c2fc837718d631b42a28dcb19ae246c7578e0316ea2e7450a8c2b15823aac584893b1f5e2fdc7c28ce11d3e3a744b081211d723c647cf89a71bb62d1c4ec4ce19a0633847cf8b7d172e2a0c2b890131f4d33860908c409577089469f4eaf9a2637347dd893f19523a7450c8a1518562b047558b091d3e2b445fb896112763ebc0f58c47166a3c8c76f8eaf1f0a28d42a5845b150e1c4c694865f1262003462d8e111c2a301455d80a51fa23a8c5774abb9a062d7c55d8d131b9a24fc6818b5f08b63eec5608ca9150e28546158eab1612152c74f8a350e2634a40068c8d180a24c45fa865f1c2a384462d8b351d3a28640f58ba714c629841ed8f931f3e15c47a58ab3152e139c0ad8021110e2c7c6288fb3174635745e280df194a2bba55dcfd115762bbc7cf85711e962acc6708a9709ce056c01086fd110e2c7c628813501be3ecc5d18d5c9f272d7c59a81eb134a3b1c5e28f929d5f2cd46898dcd142a30ac7dd8ac11d562c2449f8ca91d3e25843448ef715de376c7578ed912523f447cf866515063fcc681854f135634fa757cb3512c2376c7dd893f19523a7c5bc8b9d142a30ac5608eab16121a245d38ed912523e7c69f8b7d150626ac6818a5d9722404c7f94faf9f5e29647ff8e7f1a2637347dd8a1518562c6c6f74a5994b2295452e8eaf1a1937be7558d0c9d5f344c7558dcd1d5d3d465d58b5d1e1137964b8896f1a3e379422a8f511cc53d7668f8f5c9f5f3ebc4b88def15a231ca6f7cfaf1a2637345698fba9ce72ce44dc8961168224ec2578f671c7e220c7398dee9d0b2a1c100857117223a127d7cfaf1b9a344c68a8ec91d1e3f2a764cfaf1b9a344c5688c729de3279c3598ef094b73a3c7e54a578bf20ddc6358ff515b231cc52b8a5b157b3aac5844df7966a25846fb4faf95a62fdc6238faf142a30ac58d8eab16122af47648695146e24fc6548e9d14322b444b08add1d3e2e745ba8a870e263e2c776900b1b5a3e7c2a886fd059221f420483990cbe00346768b27191a38945018fa116ae3e3468189a51cda3f2c6e78fcf15e2099c70f8c909f9f334462a8fcf18313e3670a8e1317fa316c6398aef14322e4c6858d6f1a2e289c46d8a291a4e36e47e58fb71f1a29cc4d483a1190a0b4c03b8d629f1b2abc7db8f8d14e63b7c1d08d2d00ee31426b1cd2d1ac53b2649f8ca905362b4c74f4abd95a617e41bb8c6b127e31b42a28dcb19ae246c7018faf142a30ac58d8eab161232a45688c4717ee))) (q (ReplayFast.packedGroup 6 0x379c23381c912f62cbc7378e6d040a3c147ac84551e9e32426f3cb39143225846ff8ee91bce39b47ee8ed51c7e2bbc3698dea981b2f8c2b88a49180e30347a58ab31dd22d4462584e70042271c56589d31f96325468f8dbb178e3c5c6f28e389a3f2ce44b08d1f163e13cc7828c909bbf324c2578ddf150e28dc210814d1d0a2f8c71d8b109bbf340c6ef8be314923ba44f18e729bbf12bc59c896116ba377c70e89d8962334146ff4e3b92c212bc59c8ddf1c3a2d8c4ec4e3995ba32126f3cb5d1672258449c88b7196a379c71c8e3b162236dc7fe8e5d10f62592748c92d1b313f8e59c8961196a01d471d8e3f1abe3ff45d98bc51fc62c926f3cde71cb1347e68f8ee9040a2e5c7484d1f9cb2115468f88b71cd9322e4b08205116e3d9a7eac0b91cde2ca47064e85829a04147424cb580ea22dc6f54c7d954e31f465a49b399c6293c5268a5115823aac5848f81084224fc6548f83143237246388cd71236290c5fb8dc718aa30644fa89fb164628dc54389b31faa2a1c51b8a51127e32a45218dc718aa30642108f8314322fdc4d28d03029a041464589ff02422a1c51b8c1913f62c8c4fa89b1136a3e0c50c8fe512c22d0459a8b631e4637c47518ddb1dbe2d4c5778bb30a963f147a3818d1c9e2fec67b8b85172a40242db8fcb0602373c4ca81b71c8d27fe6828ea09fab31d42b8820114923f547508d03135a322c7918edf08b634a40068c051566139c7d749b39f02338c5288ac1127e32a45438a371486371c62a8c1913f627d44d98a4f149a3aac58484211fca344c7c18a1918e2335c48d8bf713fe15c41008fd51a0629247508b5f19163f5c7918c9293ff2a1c51b8a51127e32a45218dc718aa30644ff89b1136e26cc2108ba11f0637245fb8961168224ec4c38c751fb23a840e4869512f636b4006818d1c4e2fec6078d0316ba3ee44f3826b133a2d7434a89b314323ed44e78e411f122e845ea866b1a422c1c5548ade9f133e2472d4e41936639027dccfb91c42396472d84351a353ebe5658fae9a0b1a547e34a4983923e2a7d7cbdf1f96193c6424fdd895e002c7ee8ede9f03338c5278a4d14a22b047558b09127e32a47f28f8318e2335c48d8f1b17ee25847c08faf149225bc59c900718323bbc7518ddb18aa3b7c3828e511bc637fc5d3839d165e04c46824a499f5e1bbc6718a4f149a29445608eab161224fc65483b518e2335c48d8f1b1f023e0c50c8fe51b922fdc4b0893b1486294c6238dc7149226844d389ab18ea340c2b88f95029a3a8479189c91dbe1b7c494846d1fde2ee45328735063e3b147368c5b129a221c5da8721179e2c943e18d2e9493294449f8ca91486371c62a8c19136226dc4d98a4f149a2b047558b091b9231c466b891b17ee25845a08ded04d627247508a49136226dc4b08b411bda09ac7ca899d18e929266818a4902423102524cc7508ce25845248ddb167e3b427d7cce314a22b0449f8ca9149e29347558b0918e2335c48d8f1b1f02311c7d7896f1832296470489a713562b645f14a5999c6294449f8ca91f5e25bc60c8c551ca231c466b891b1e363e0459c8a4f149a2b047558b09076a3f946898f8314322fdc4b08939130e290c5298c4714b237fc8068de91342269c4d58be31a062e440a68d35029a2e445278a4d1d562c242b88b39076a28644b0893b14a611b47f78bb914ca1cd418f8c05129a24bc3908e57164a2f5473688b712123d7269acc93095e37dc7b38e050a8215dc45b82dd11ee1e0c69a895718260cdc59281b91e8639b2704c46714a224fc654896f18322ce47f28d1317ee258449c8987201a2e9c34c839d1a062e4c7ca8c0f17c624bc5938e0905ba23dc3c19003181e24bc593846714a23e0c50c8e6f1cd9400e6498225095e34c44ab854309fe34ea56ccf951a05295e49c82dd0f0630fc4ab4faf99c6294449f8ca91486371c62a8c191f06322c50c4ac1927e32a45f48ac1184b39444b78c24949323543448961127e2e9c2888d3f1a060c2c4cc8e5893932cd46ed4e0992c238247028aef095e2ddc5978d8496372b744768c851f953ffe5628ac91b49322e4fd89f5191529667288dc70b7637fa671cce314b23ffc73f8d131b9a28546158fbb1a1a2c6c7554abb92c22aea671cad319c624ec4e485f906ee31ac49f8c6d0a8a3fe45248f8517ee3ebc7f28ca915a228dc49d8ff914ae1a546e6896104aa17e41bb8c6b18e627044de8ad920062dd454387131b5a3bb40068551059221f45938c8d15da002c59e8d011dde2f147df8c689493338c49f89c91fca32a46e6893b0bf20ddc6358c6d0a8a3fe452b8bf712c23ebc05f868914922c544128b9717b6292c5508aa5159a15c45418aff063e310c6028c9f17fa22e4497876b1d3a2fdc7d785f906ee31ac49f8c6d0a8a27247f28ca919c6292458a893b1ff2295c5ed882515462a7c5cb8ea31ee13a766348225095e3bbc7518b3f16722bb47688d6f1d3a04340e988db144a28a45e28cbd1c8a35344d581f719b632cc58c8db905ca35125edcb97104a2df42fc837718d631cc56c8b9d16ea15c4541901315fd2c5649d8ff914ae258409086890bf20ddc6358b151b9a25841f9837718d626044de89c312fa2b646578c751d462bb460b8c69044a12bc4ce8472962b31cc5258a9f15462c545ed8caf18ea269c7518cc91b9a) (q (ReplayFast.packedGroup 6 0x336c27389ad1f5d2c866718a510bf20ddc635893f18da15147c18dcd1a263fe449d89c31f0a28dc5438a4f149a3aac58483b514a631cc4c08caf18ba25f44b88d151fca31c466b891b17ee25844c38a43188e2c846718a510bf20ddc635893f18da15147c18dcd1a263fe449d89c31f0a28dc5438a4f149a3aac58483b514a631cc4c08caf18ba26f44b889c118e2335c48d8bf712c2261c5218fed19c629442fc837718d624fc63685451f0637346898ff91276270c7c28a4f149a3aac58483b5150e152c51b845b1a5200346468a5318e627e44c08caf12fa27cc7f28d1517ee25845a08c47166a3f9c5278a4d1d562c241da8a870a9628dc22d8d29001a3234602865f1c2a316c5288545130232bc4be8ba714ca29a40828f9119b63e4c63a85711566221c7d984e718a13f9e7f38ce912fa3a1463a8d131a2a3f2c7fd81211d1d33a666d8b6916be04d467481351f2533a663a857119d23f5c5c08baf1b4e265c6f68c909fcf0ed4543854b146e116c694893117ea17e41bb8a531b9a344c6398d1517ee39b476a8aed1d463f9a7f6cc2112f62f144028aed00163fb2590cc691642258477a8e8f1f952c8661081c90d2a25ec5248dad178a31d40c68b2117f62bb460781d319b62d744fe83bb1ab621a44f249fd93fa31f4747812113b137b66ed826b1bd9296e7518aec9f2725847c98a5a9f2f053458e8b931f2d270e6718a510bf20ddc635893f18da15145298f831b9a344c6398981195e31745278a4d1ff23aac584897d138626f44b889bf1fca31c466b891b17ee258449d89871486311c7ca899b1342269c4d58c7519b631346108b351c4605345c88a4f149a3aac5848571076a344c68a837708da3fcc7f7831f180a2e9c532873518b625347d9892f1cda221c5da87211966395c41e8bcf1c8a2f5469789091ac2390c13f4e239c4631a27cacce314a63e0c6e68d1318e625f452885f906ee31ac49f8c6d0a8a26046578bf718e2335c48d8a4f149a3fe47558b0918ba3f947ca8cdb1f4631d4541857116d20ed44fe8971130e290c7038c2108ce20945cb8fa7063e327c4a6876b176a40146718a531f0637346898c7313fa34546238a5118e2335c48d85f906ee31ac49f8c6d0a8a3fe44be8981195e2fdc5278a4d1d562c2462e8fe51f2a336c7d18c75150615c44c38a4312e2381c6108fa7193e1dac2338825172e31544fc89611982253c5f28b551cda11c47f58689192140166348225095e401459f8ed11b062e9c5e28e3d1575388e11284af1c4619b42395005895e08941da84670ae220945418fa7063e25345da89611cee388c69f8371174e35345e28ca09cef25845a0893b1ced381e5b48961168224ec59a8e071cef18ac33f88f71cee40147104fa39b9a344c68a8b5d1f4604844ec4d8d873e36327d1ce8f1f953fae41e84711a7d381e59a854f1c0d3e565278a4d1d562c241da8a510bf20ddc635893f18da15145298dcd1a2631cc4c08caf18ba25f44fe89bd12e2270468a8bf712c22d044c38a43029a2a147ca8a510bf20ddc635893f18da15145298dcd1a2631cc4c08caf12fa270c4df8d1517ee258459a8feb18ea3e8c5278a4d1d562c242b88a85029a0ed449d898708da3fcc7f7831f191e2e9c5328c5b1ba2381c7d98887176a18ac6598bcf1c1603bc6974fa398d23bd47478fca9f2b30842338f950a222e4c6078c75001224bc7d18e2d164e3dd46348225095e34c47028b4b167e2d1c68b8a21040e265c796899d13c9381625789611c0a13fc52b4f75981e24bc5938b930a22119c4b081311eea3cfc68b8aed178a2cfc0058d009d5f1d345864feb94a637346898c731d5e3faa7f6cb3d1a033fb46804f8397ee258449f8ce3130e29345288a4f14a6311c6548f831fca28646898ac11d562c247c08421136625bc59c8c1918aa394451b8a87137237dc4dc8f8119c62944560893f19522a1c51b89b312de306462a8e511672293c5268eab161210847c18a191fca261c6238bf70a96116c6948931001a2fd46028ee9149e29347558b0908422a1c2a58a3708b634a40c68bfb12622fd459c8a1917ee258449d8a53029a04147668f79180233cc5f18dff16a226a47f18e6d1fba376c58d4ee99a0626944d68be30ae229245598ee909ce00847e58c8515ba3ca47828aef1daa2c7a6fbcc931bee12bc5438a37167210844b0814d1c7e2cc42bb8cb5162137de68189a5135a2f8c1008a491bfe3ba45af8f231bee3d9c6458577178e3b1c7fe8bc5164a2a9c21e82b71e792a9e55389c716fd32d6528896f18323a145f18105029a2a1c51b84211f0628645298b63196a39b415b8da31b622c940c6833717f636647a4892d189526e67c08ce314a22b0449f8ca9146e26cc4b78c1918aa394459c89b9149e29347558b091fca344c5fb89611682261c6ef8f8119c62944560893f19522a1c51b89b312de306462a8e511672293c5268eab161210847c18a191fca2fdc4b08987188e152c22d8d290cbe00340c68bf9180a38dc22b8c0d149e29347558b0908422944543854b146e116c694818d17f624c45fa896f16723e0c50c8fe517ee2584529814d020a3d1c6078c01189637fc5a88fe31cda3f7476a8da316622bbc59285770ef23a42606cd03181a1084543854b146e116c694800d164e24c45fa8bb7167228644b0898716ba) (ReplayFast.packedGroup 6 0x39446228be91bfe401c7c2496f98ea39445f4896f1fea371a73ece531c0237fc73e8def1d4929b65808e011fe9361e4b5897315f929ee5488a7b1b0e29b45378f3b1b5d29ee297868519da2ad46fc854b084236cc53d8e0c93e727cc4e28ad0955b2ad47c28aad18da25fc49f894512962b82756cf8513de3ab45068a171cf627c24f9c64f13e627e45658acf1dfd29565268a4514aa3af462f89ee98f731ec6714c5395ba271a4f4cce313ce27a462989f715622b9a4c4cdc30eba2622611cab518ba394c6e289ef149e29346fc8b091262308c2e88e7692df31d44b78e51149e29345f48abc95fb3a0c7fa8afd19063b4e5278a4d15793b5e47c8e831bde3fd476b4eeb95ce3baa6e1c12115ba271a638ccaf0532143c6218a0f18aa31d4726cc3d17c93ef655a8b7514263ef45744eb79ca22fa47c24ea791f237bc7fa8a1097cf2e6c5cc8dff18ea39426f7ca4f149a37ba4e3cce3138e2aa45588c7b98f63baa57dce0d1f093d365b2807b19c932e64f989f91dfd3eb62a58faca0231fbc8084b3b8da62cec65c4f378d9e261479b4a41950a086c5204b4196822fda7eac5850d2a3f527cbca850a223e5a5e5cbcb11663d32644c201150e32227f5c9ab12ba3faa771ca8905ca3b8a5f5c21b17322faa570cae111f22bea4a4cae112922f9a722c95b15e53dce5cb8a8d1ee53e765708f9c95cf2b9c2aa4c7b98f61552577ce4515dd2c0e4448cf8992f2eac64b4bff97962ffa783c3451e0d3bb651a8eec94e32a1c5384fc7950a3f1a7efc2b71fbd2da65b48bf694a72dd45294edb916628e476d4ff791663fda601cc0317ed3cfe2888f3e9fdf2c0c7f7497b884225ea7e2ca371f893c762698f1c95e72cec5794e078a9e381a7bdcb3b1ef53fce5418ff2a01f403c5fb4f63951e3d8a750cb6313b13ad675a8ea097732a2c5dc49c992b227227a4ca851e9139f64a18e7c9d8726947614e8b95163a2a4a4cea712913fe67538ff89423284475b49439c9a250a754cb031d513fd65818ff493df27bc5f44ef392de31846e38afd18ea3bcc641496f92de25a46578c7519a12f865fa84cf194939265698a5e99c72ad46714d0789ce341a726ce0112d625cc7268a431c9130f65418b8d1879330e1ef8cc299af1acc6a44fc7829a28dc2e88fc69a0f237c6834ccf999e361250dc7d515d934de0a98d4893132cb463a498b9316262469b4ead94363ab2701ccd71c053af650d8ebc95a32b445f04afb99ae2bea6e9cad11ba5297e5688a5e9c93286c7244c6198e231826fdcad11bf5393666b8e4c9ddf25847774b2d96ba269472f4f6d96ca3db2703c9ab12b21a244e48d3f12522fda4c9c84b18513abe55f8eae99632e4c6584b17934e397a760ce7b1a192bce34c8f7a9d2b27844ca4d07972e2efa793cb3d00162dbc3ea8f26943b36c450e8b0a95f326a472f4947852e2104678493d844e2f72614cb950c3a2c627fccbe91ca23fe462a4f8596063e124bbcbe912ee31547284d1999a239445278a4d17d2250c68c8c291d0a2c2274fc97512d225cc7288dc717d234647ed8ff498132aa44e28c089f77286c7568fbb15d632a474f4fb1942a30ac7dd8b0913963aac6548fb099af246c50dc71518ba286c66b8c7195a631c24a1c943127a23e44a38af894372b4c50d8d071d29286e50d8af319c53a4e50a8c2b1bdd25b65b38ce49e572a145f28c37044e3caa4a4c9691f6125fe4bf894912da25d47498e8292ef2aac4b789771d82272c6368cda95572aac60c8caf19b6317458b8c6c96e3258c59c8eee93d727ac5b84e77946e10f415b8db09e230eec4448cf912aa354a533c45b146e3f145338d28994f26b46538f111cc524ee5e280df18c9392e3e58f1e9fbf28d45468fde942328445f48e4b12d2371a671cab719c526664d38f449eb726ac4b08b39073a3d6a5b4c8d50d1226ac5b4896118062664787c9ab080e3c3a7adcf5b1bb52d065b48b3512c22d0449d89ab1cee264c7034be791f22f9c760896f12d62cb46e14dc99b9231d47698be29d4331c466b891b1d4230946ff4f8b946a3e2a520cf4917162902671cacf19c5294e51a869505363bb27c5c29b1f153f6e51a80a51fb5338e6718a5314a22c8478d8dcd1a2639fc6398e9712353c6e6718a4d149e2c846868eab17d229446388cd71ca2246c62a8f1b15d632a47fccfb112de30627c1ced515d92c865908ce314a217e41bb8c6b127e31b42a28f831b9a344c7fc893b13863e1451b8a5318e626046578c5d149e29347558b0912fa25c468a8fe518e2335c48d8bf712c2261c52189c11642338c52885f906ee31ac49f8c6d0a8a3e0c6e68d131ff224ec4e18f85146e2a1c5278a4d1d562c241da8a5318e626046578c5d13f22c8c4be89f312e23f9468a8c7119ae246c4c38a43188e2fdc2a5845b1a5206345fd8faf18ea26946108b35076a2a1c2a58a3708b634a40c68bfb12622fd44de89bf1a2634544b0893f18d626944d48cdb1e26053472a8bd51cda344c68a8ed514b62c6a736ce6d1f9621a46ed89291a8202446ac4fcb9d1e3f2a610ccdb1842053458e49c198d2270451b8a87076a29442a28981195e31744b889871486269466d814d1a0a344c68a89611dea3a3c7e54d059a0a30824e0cc751492308477a8e8f1f953ebe1da8a870a9628dc22d8d29001a30142b88e851566))))) (q (q (q (ReplayFast.packedGroup 6 0x400469f4aad956e27cc1bb8c6b18a61ebc4fa8ac515a62b0c6c88bd9179a021c5ea861d1dd6279c3598a071a922aac4d78c55155a3e1449c8cdb129135be5558c5494f329e451d8d6e94ff2e6c62987af158a2b0c6c88bd9010e2f545388ef19de23baa53ccab719da2dcc53bca2d145e36b2538c58513e60ddc63589f515a61d9477586b311b2281c55582b7146e29c2639cc5318e63c8279ccac515863ce2718cab713ea2b4c6578c5d1c1a2b245618aaf155235bc3b5814719da327c7188a771bfa29e453f8b9d1b8e3afc63a8f851ee62c2c3748cc494ef2adc5be8a7714fa25bc63a8e751d6d31ce55b8c731cfe27d456989f306ee31ac49f8c6d0a8a32bc62e8bb715962b3c6298689167e2cf47c58ad7173628546e68aed1856371c75f8c551b1638d45d3884b157626ac5554e35956e2edc4fa8ad313e60ddc635893f18da15146578c5d18e62cfc5658acf1f162b5c59e8a151b9a2bb473f8b9b18563afc6c58dc718aa2d1c4b08c5311aa1a245628ac3099e329421380f118c638d46b78d8517b2287c30e8afd1e1e2aaa6c5cac3158e38347c28d8b17362b145618aaf15521fbc21380f11c62318c6d44d8b899e362a6d4ce351ade36445ec875d010e36a2615cab7019a32943f7842718c62b4250acab715962b3c7c58ad7173631cc73f89f515a624fc50a8c2b19522b046178eab18323e145848c550d2a3fdc6e34f8b956e2cfc6398e7f127e2e94629812113ea2b4c7c58b47095e314c1a88321169a02fc5068019167a31cc4f98377158a2b1c5768cef1386089461f8d3b19662ed44ef835d1a4635ec5ea8c7906fa36f24e1cb47095e314c1a88321169a02fc506801913e633bc1bb8b3d15da2cfc63989f515a631ac49f8c6d0a8a32bc62e8e0d099e270a7c5cdcd142a30ac6548ac11d5630645848c551b8e39444598c2f1f163dac4d086fd14a530be55b8e7f15a627d449f8ca9183231546228dc7168e31cc4b08c5311aa1a247878c2f1a063bac4768bca9c1b1ff470649c398a60d4405f89f306ee2b145638ca5069e2fd463c868513862ef40d98e971afd270e69d8bb50a8635ec74bc35d196531ce2578acb159e314c19080bf178a0a9456b835118e62d345a38a0c98e73c846294f8b956e24fc4fa8ad3142a30ac6548ac11d56372460c8f85161231547c58dc69cff2dc46294f399852187479c892e9a272adc0028c630cc61ff450b84671869281e5658acf18a61ebc4f389ad189e35245038cd9834632e27c7cacb159e2b5c7c78cd89b67119c2108c350ed633b415b8a371b653c6e420890b19732c8c5ef49c79972271a4fac9f5138d336666c89c6994f329c4e34adb95b6271a56bcad7138d3c0678089c69e673ccc4e34f319e62271a5efcbdf138d3dbe7b78d029e4b01d47924b21834e339a530ca611bad37be5b78dee9cc72d844d58e6294a3269c72f4f6980ea3da2785cb6d1e152fbe30b84e715662fbc67d4c258d9e3ab2573c54b15223f124fbca831e95271e32789c69bf7314c7518aed1bf60dda6e1cdc3134a3a8273ac7131b59346674f8d18944b123c6774abd942a30ac5608abc94a73e145298695146a289473a81471869317e41e8d329f573eac7c58c9f1ba526364c68e629cb73e744bf8ea8931b263472d4d8d88c6363a7e8c87d146a3f446c98931084e36346d84ebd93f6336a77cc9a71df220f45fb4f499fea3d224fcc95b1a7e065c5fb4ecf96ea1a5414d8d6e9d17184c41281551d9e3a2a4f8ca4f149a312250bca4f149a2dca4a0ca31145a2a026e9ca091416374a79bc6fd14723cda6c4c84b1a162fec40a8d8893e72aa44f94a33946628bc4a04e7996f22ddc5804939927239445f48ea69d8323e45278a4d1d8137ee55489f393e6271a513ca0b14122ba461a8dc708ce289c63a8dfb0cca39e267acb3f16f233d46ed4a0d9aae277c6a84ae18b762bf27eaca951fa9252e5958d909ddb2a442a58b79014a1c4c77649c599523062568c8b31f793cee5438f3a9c1b16144598eac9e771a543898a35053636b25e5c74d17953a5674a8d50940b365c5028d56956b327c7454ce3974a14445874c099812338a4bfcab512fd3eee55a8fba9f632ad47d84977956a25da555cab515552b0655a8ac09c072ad47014df9956a37e257acab515e9284e55a8a129c372ad470d4e29956a38a2624cab5189131b655a8c6c96e72ad45b94ca9956a32a2681cab51a05333655a8ccc9cab053439a8e5494df096c8044def8faa35525cfcbe91f0a1c4c529cbe91bfe294c7c24a49946e2922533c54b14cd2b765438a3712f531ee2338e6e956331547a4ced31421303e55a8df90cb6303a735ca430bd22e4c5ba8f491cd5299e5438a66948b2ad45224f7d873a2bf2703ce7b161129165238a451c3538b655a8a4f149a386a773cab51b9a23e4773837718d6403c5fb8c811c5a3c8c7038c691efa11b45f18aab156a134c54288f9166a24fc5fb8aa915622bc47738c7b06ee2b74635868903d627246368fd31dba24a42a28c3717ca26bc69982eb173e3baa7bec4d311f22fdc34489c9176624a478e8d33178a10ac65980f5090e35ca5cfcb9f08563df44434f9788ce3e5a77fcab5156e293c5268c4919962b2456282e105d60d546ce49fb967208147824eeb99c62bc45588aa91dd527d65678acb13ea27ec77f4ea597ee) (q (ReplayFast.packedGroup 6 0x30dc77f8da5006e2f227a5cb9702aa3d2c6088c669a7b2adc46f8b97149e29343ac8cc10ed6327c7a58b729957237c5cb8ac5158617bc3ed8d9119562efa6a6c5e915d131ce6398bf695ff2a645418b9716fa2b245628ac3044e086c5ee8231079a332c64f8dfd06222bfc3ee8cf694572bb47bdcab718a639446228be9040a3a9c4af8f7a98cf2b2456286131b3d33665678acb0ef63362757ceaf18ce03c2772cacf159615d431c8cb89d5f2a247574e0d93ea2b4c4f9837718d6272c6368545195e317462988d5174e212c7068e63155535f65628ac7058214246be4d8d95862b1c6c68ca496db2b3c5658b6d1dca2f7a745cab715a627d44e58ca9183231545588ff916a22d845ad8b651a06312c6e48ce31d153c6e5678acb1e3524f64f9837718d6272c636854513ea2b245628ad317ca30dc49e4d0d95862b1c25b8bf5194a118c6c74c73939627cc1bb8acf159631cc6048d0d128e2b5c5158ab1195235346e68bcd1a79353655b8a2b15962b3c6398c09128e2b5c5cd8d0d077627d456989f306ee31ac4e58c6d0a8a32bc62e8c530f5e2b245628ac3195237345768b77021a35345658acf18e630244a38ad71736314c3d78ac515862ddc08689e115d62f645ea80871de135364f08aeb17b231840d38bd516fa353477589e7140e352466d89af1532375c6568a13142e0b7c756875d046e29e2558cab713ea2b4c7fc8c191fea2ac2575cac3158e12dc5fa8ca50592363a630cab713e60ddc63589f515a631847298dc515d631b42a28caf12dd28ae5158acb159e31cc604894715ae2bbc47c893f1a1a27cc1bb89f515a62f3427f8be3183232a469e8dcc94572adc5658acf18e630244a38ad715de27d456989f306ee31ac47c893f18da15146578b9b07762e946298689158a2b1c5158bc505de3bbc5f18c75183239446548be91b9a33bc74d88db0d2a288c6bc8b711f0a01fc3518c451b8e3fac63189871f7a2c3c5554e9b978a2b2c5678c731812251c56b8b9b1a1a27cc1bb8ac3158e2bb474d8b77155a051a515cc73181223e425783bb18a602fc6a74d3d95da30ce5bb89e197362b145618ac7021a364455684b69ddf12bc62980bf02423bbc5a3899513c234ea556cbf5194a0b246c7494795962b3c629832116d617045ef8b2306a2251a577cc73181235344128b9707762b2c5678c530f5e27cc5628ad3158e2bbc5e681a71dd6279c7998a071a9226bc5568c3305de34f46e68cef1d36236c3b58835193e31e44b38a2b1af134f655b882511f224fc5608d031f0a3cfc7d54c3398e630245778bcd15962b3c0d38eeb1e6623e462987af077630cc25780bf13b634f27aacb771eaa3292556cc7318122f145564aef956e31cc6048d4d104a2e5c47c893f1a1a0eec629886913e60ddc4fa8ac515a62b0c5df8c9f0cc636446b48bc5008e04345ea8aef15da37346548c1918aa2ab446c8eeb05a6340c4fd8c450802099c6b04aad91f212bc1dd8c53017e353a6a6c3bb15962b3c62987af13422a3c77589e71e6623646a44abd956e2af2686c85918e6302426e8c53077602fc6868ea318a5343668687571a9931ce55b89f306ee2b2c5678c53017e27d45698c73155a2f1415281d315ae272c1a88d0d12721d5c62a8c191952373457688591aa12ab655b8c7311f22edc4f9837718d62b2c5678c5304aa02fc09089f515a62ab456b89cb06a231b42a28caf1b0e2e842c28d0d12721d5c62a8c1919523734800896f172e1d747188b771f362f840a34e3195da21645b784131a7a2cec7188b3f032e2b526c3cab7155a27d456989f306ee31ac4e58c6d0a8a32bc62e8e531b8a31cc47c8ec11efa39ec5c98ab718e62b2c5678c53155a2b5c47c89f515a627cc1bb8c6b139631b42a28caf18ba394c6e28ec11efa39ec1128d8706a202fc7548ff912fe29546548bd71b9a1d5c69d8859181e2bb44f78b7718553aa655b8c7315962b3c6298aad15ae23e44fa8ad313e60ddc63589cb18da15146578c5d1ca637147608f7d1cf6212c54c822506a22edc05f8ac915862b1c7548e930eae37346a98d3b08262ecc5768b771b1e133c3f7842719fe38ac6318b7d1a1d40061a88b650c9a2652686cab713ea2b4c4f9837718d6272c72dcc6d0a8a32bc62e8e531b8a23e46c38e5a9a1f343c7cd4e7b956e27cc1bb8c6b13ea2b4c555897718aa3a9a7becacb159e2b5c62988d51f1e3df2760cab711f23e147608a551d5a39ec5238d0c9efb2adc5b089ab1cc626347be4e2d956e29147168ead2002398a556cab718e623e44f9837718d6314c34489f515a62e6c5568ab718e623e44f9837718d627d45698af515222a5453f8eeb096e1acc46c8a0f140e35ba57acab715ea2adc2c28b9b18e623e45628ac317561d745468f3914e22f64331800519da318c61a8a77147a386a57ac585173631cc47c89f306ee31ac4fa8ad31e7229fc3318005096e318c57a8a0f14f2251462a8c6d15561514657896f09fe2622556caad18a61ebc5628ac31342335c55b89a111f227cc1bb8c6b18a61a244fa8ad30cc6001425b8a13142e2bd4507894518aa31b42a28caf18ba3ab44ae8225185a34fc57e839d150a2aaa66bcd9117b22f340438bd51dd6279c66b4aad955a198c00284b71426285c65b8af5141e251462a8c6d0a8a32bc62e8ead12ba08944c98aab1356) (ReplayFast.packedGroup 6 0x35246048bf7173626b47a88e5117d231cc4e589f306ee31ac5628ac31da61ff44128d131b222f643ed861d18d2281c6814ae994222e745ba8ff5116637f4412814715d13cfe55b8a491a9230245fb8f511ca22fa46398ad313e60ddc63589cb17c631846e48ca918d204c479f8ab718c231cc4f9837718d6272c7a88e5117d22b4c6e48ca918d204c46a48c0917362bda79fca11156e26b47a88e5117d227cc1bb8c6b13ea2b4c79f87fd1556281e6d98a0702a63e126a4cbf7156e2b2c5678f3314922e6c4d68f511ca22fa462987af13ce15bc6a48a07134226bc6558f8518c22b745088ecf16523cea524cab7135a3d447288be918e6272c4f9837718d62b2c5678c530f5e2b4c2f782a518d230246548f331f56372452489af17ee18d477e4a49956e3d447288be91f0a2b4c7538c7313e60ddc63585ef18d22af45468a489f572b2c5678f3319a62fda524ca491f5526b655b8033179a3d447288be918e6272c4f9837718d62b3c5658ac515a62b0c3088ad7173626b45ea8f331ad230243318005096e0a946318a0f15a228446898131104a31a46548dc8935b2b2c567861115ae26b44ea8bcd17ee2adc5cd8f511ca22fa462987af158a2b0c4f38d6b1a9630240a982a51f0a36443318005096e318c5078ad11f89252e55b8b9b1ea22b145618d910cc6001425b8ced18c6283c79d8fc59a3a28424d6cab7173600cc5e68f511ca22fa463989cb13e60ddc63589f5158a2b4c56189a1135e26b47c28cab17c631846e48aab0d2a32a46718c691f8a17bc4a5800c99572adc7a88c73139627cc1bb8c6b195631a468c8d029ea32b3c5658f511dd63c0c56b861113ea2b4c4f9837718d6272c6368545195e344463a8b9716fa3d447758acb159e3c0c56b8ee517ee31cc62a8c19195231a46e68c5306422b245618ac71a7226b45558a9915fe2f945ad83d71ada33c45b78bc515da096c5bb8c391b1d34e677289e715962b3c62987af1a72352416c819716463c2c5ef4d119ea23bac5658acf1e062b5c7728bf713ce314c3d7812113522d940498d1113ba34e2781cbf71ea23bac4f389f306ee31ac4e58ad313ea31b42a28caf18a61ebc7818c7313e60ddc63589cb15a627d462a8c19195231a42f78b9b1ea23bac5678acb19b23ccc5558c09150a212c79c4f039e0627d456989f306ee31ac4e58c7318aa30646548c69150632aa781cc75135200cc6a4819713522b2c5678c530f5e00cc69c812105b227745918d111e062f7a669c9a913ce314c3d7856f1ad627546a44f51956e27d456989f306ee31ac4e58c6d0a8a32bc6398c55183232a46348c5d15962b3c62988d5158a2b0c08f8abf15123d4455b8bf718e627cc1bb8c6b13962b4c4fa8c55183232a46348dcd18da15146578ac3158e334c6fc8c7519722bb412d8b77100a363c3f7834f171e04c44f88c1e971f2adc63989f306ee31ac4e58ad313ea315460c8ca918d237345fb8cd318da15146578df918ea32e4576880516ee2b0c563825b1b1e109c63187ef190233b41a78b8f16b6047c62e8c53024235d46b98bcd196228f45148b7313e2284c51789ef181629447c24cb198aa27cc1bb8c6b139631b42a28c5311aa27d45698c351b062e9c5c98f0915552e3e55b8bd313ea2b4c4f9837718d6272c6368545195e2a246398c55183232a46348acf15962f945c78cb115f62adc6588b8f19a631cc4f9837718d6272c56989f518aa30646548c69023e2fdc6e68acf15862abc5638cb915da096c5bb88051b1e1fbc213834f1c5e32046378c631c263bfc60f8d731b0628f4309803716e6349c54d858f14652bee63a88df09ce2bfc7a58bbf18e2327c7b182a11b7d3d4656b8b9b0bde32ac1a18d671b2231d45ea87651e62198c0028c09155633b463189a51ea22d744c68ba708e208147de8afd1d7e04c457d4df999a62f4c4fa8ad313e60ddc63589cb151231cc62a8c19195231a408f8bf71b9a314c12a8b9711be139c5df8c9f18860f946fc88f91f862bb47938c090e7238347fb8ca11ba537e655b8c7313e60ddc63589cb15a627d462a8c19195231a46368545195e2a2446f8b9709ce2efc62182991ec630140068c9f063e19945be8abf18ba37e470787391fee3f244768ead1efa2aaa707cab71bf20a84004876b1c1e2b3c5658dbf18b239ac7db89411476392260fcab716ca27d456989f306ee31ac4e58c6d0a8a32bc62e8c53024204c41628a131d5a269c4ec4cb1971e334c5e98c7313e60ddc63589cb15a627d462a8c19195231a408f8bf71b9a31b42a28caf18ba314c46a8ac70e7238346588c7313e60ddc63589cb15a627d462a8c19195231a439c8b8f19a6047c6368545195e2fdc6e68acb159e314c5e384cf05923c2c5768bdf1646307c63a88df09ce089c64b4cb199622aac6638c7313e60ddc63589cb15a627d462a8c19195231a439c8b8f18da15146578a8918ba237c1138f4b1a7a3fdc5f78f7d1d59331e63a8cb915da331c7aa842702620b147164cb995962b3c62989eb1972307e5b281b71b132dbc6298321052e35b2669cbd313ea2b4c4f9837718d6272c6368545195e2a2455f8c7318aa30646548c69023e2b3c6298ac9158a2f5478d8f8f18122aac39c884b1726334c6858c75001224bc1888d891876307c7098ee3161a2f346d28b6502420c044ca4da597ca))) (q (ReplayFast.packedGroup 6 0x2a3c5cb8bab19e22f1463989cb13e60ddc6358fa9063e310c66583e51f7a2d6c55b8a1b1ea239445f48f49104a26b47758a8f1f52327c3b58b97175633c45e28b6117a627d456989f306ee31ac4e58c6d0a8a32bc62988d51f1e2b740d789691cca2e9c5134b5b9a06373463484e716b534965e2837716b7047c512cfc31ae22bb43908a2494372adc6788bc516c22f4c7a88e5117d231cc4e589f306ee31ac62988d515a6286c6348ca91b922d6c55b8f51139631cc4f9837718d633c45e28b61143631a46548e5117d22b4c6e48f49135a3bac629812119c634947c2869519f62ca46a64b5b9a063e3c4d2898d15b92d865a88b6116b62d947194a1b956e286c55b8f511ca22fa47a4813119e22f14629812119c635343b58ced17262d946928ae71f092e4e55b8f5119c639445f48f4919e22f140988d4d028e2fd45c98bb1139627cc1bb8ad31c6637245ad8ca91b9a31e45b78aed16ee363250dccf11ea239445f489f306ee31ac4e58c6d15a6286c55b8f511ca22fa47a4813119e22f144d68eeb174a314c090811f1a4a2fdc7c28a95146e25ec5088b75053633ec529800d05922c9c6468fbe9437372466d8ab71ea2272c7288be915a637246548bd31f1e37345e28f49135a3bac5d289f306ee314c46a8a8915ba25a44c68dc713562e7c37e887d1436302256ecab71ea239445f48f4919a2311456e89671f0935365c98d4c98f32adc7a88ce3135a3bac5498cf1178a39445f48f4918a60c844f98ac5158e0b7c41a8bfb18f2342c5ea8d6d0bae33bc46d87211af133c655b8f511ca22fa47a489f306ee31ac4e58c6d0a8a314c19089f5158a2b4c6788ab717a63d447288be91e9231cc4e589f306ee31ac6298321158a2b1c7658fd511b6321c6be8b751cde20d463c8d790e4231a46818e8b1f1e3472737cab71d963f546be88b316ea3d447288be91e92236c63989cb13e60ddc6358c5302422b4c61a8e6f1b0a209434a8c6916a23e146548d251b9133c66048f1b19e22db46678d9716a22d6c5b28a41156e3d447288be91e9226b47758c7313e60ddc63589cb18da27d45698a8f104a2ad46348f4b1896336c6668f1914212ad655b8f511ca22fa47a48825139627d45698ca91a06312c7de8155156a08c2520cdc917c6336c5f28ce30c260bac5204e33956e38cc7a88e5117d23d2463989cb13e60ddc63589f515a62af455b8e331ea239445f48f49135a3bac4f9837718d6272c63689f515a604c460d8a8f1e96312c66d8ce31a99306e55b8f511ca22fa47a489f306ee31ac4e58c6d0a8a27d45698dc917c6336c5f28ce30c2630d255ecc691952340c6258dc919c6184c4128c349a9b353461a8467142138ce7a889ad1dd631cc4f9837718d6272c636854513ea1dac16f8c9f1c662fec7de8ca919b631a45498ce319ee341c61b8be29f7b2adc7a88e5117d23d244fa8ad3189637240aa8c669a3b2db46784d7d956e321c7a88e5117d23d2446d8c73139627cc1bb8c6b1422371c3fe8d7d0d46318c7378d1d18d23e144b38d02990f2adc4d68eeb1ea22e4c5498ce311da342c004892f164e321c7de8d7d14213f5655b8ecb135a3bac7ea88b3157a2e4c54988ed1a1600244978b2715a12af67ea8c731396314c19089f3157a306c5ea8f7e983733c45b680a1199e33bc6e68d0298f7327c7db4fd5956e3d447288be91e923b2c4d68eeb18e6272c4f9837718d6314c19089f515a628446e384670ffa3f5455b87fd1ea239445f48f4908ce26b47758c7313e60ddc6358c53024227d454988ed1a1600244978c9f164e347463d8c351f0a31a45108c1b16ca269c4ec4fd5957a31ec7ea876b028e3e1461d8bf51daa259c6818aab1b9a33bc57680a116de33c46ab8bd516ca3d8c5f1496797a6314c46a8f8f073a398a55ecbd3139627cc1bb8c6b18a60c846498c6919de340c0508f8f19e1333e5e98c5306422d847c78d969d172f4c4d68eeb1ea2272c62983211d16365c5ea8f8f1a062e4c5498ce3199e342a765cc7313e60ddc63587391d96158c16a8c9318d22dbc67780a1156e2b4c7a88e5117d23a9c55e89cb19522f4c4d68eeb18a60c844fa8cf11aae2f547c78b5116b62d947458d031896372420d8a931a1605540048c9f12cd26b66398acb159e314c19089f3135a292456b8ee516262f146788d3715962b3c5248ad716d62fda69bcc090e720b5464980a119dd2c4e5658acf14922b5c5898ab71ea234dc5088e5117d235247c2829b146a3fd434a8b7514922f445678acb0dfa0adc7fb8d9317fe2e4c45c8c94962730245fb8b6b95962b3c62987af0ade2dac5ef8b13164535265658acf14922b5c77289ad18a61ebc4f38bf69a6f2adc5658acf14922b5c77289ad1ea239445f48c530f5e34dc55b8f511ca22fa456e8ed29a6f3e145fb89e7935e279c69b4a49956e26b47a88e5117d2314c3d78121149235244d48f331cd23eac6a44e69981236cc7c28e6913ba2fdc0a98c4e9b672adc3fe8f511ca22fa476986951b653cce6a48acb159e3ccc55b8f511ca22fa45088ff51a9229244d68c73139627cc1bb8c6b18a604844fa8ac515a622cc79f81311442287c57c8b2d18d22d5c6548d031482312a79fcf5114222e6c7fb4f3398123ccc6698bf69a932adc5248b9b1ea239445f48ac9158635246048f3f16fa2ba455b8f3f1492) (q (ReplayFast.packedGroup 6 0x2f7c59189cb156232a44f9837718d631b42a2832113ea2b4c5b38b6f04e632e46c48d5518c22f341a888af18d231c47b14d3f9dd62adc4ae8c7313ea2b4c4f9837718d6272c6368545195e317477b8e7d11f2314c34489af02a634fc6168ae092a339ec4d58b5f0a9e36dc0b7895119d62bf272dcab713ea2b4c4f9837718d6272c72d4ee598a60c845b38ee516de09cc6134cdf996e2c645d38cde93d32adc63989f515a627cc1bb8c6b139631b42a28caf18ba39f4629832117aa27a47988b6716de09cc61349e9959e2b2c6298bd513d62f7c59187af15523bac4f489af13ce054c4ea8d4a9def27cc1bb8ef715d92eb60aa8b8d175a27cc1bb8c6b139631b45658acf18a623545648ac5158627dc18f8c9f1996198c5ee893d175e336c4d5840715b639843ed8bd51ad13bde6298ef717ed31ce55b8acb159e314c34489f306ee27d45698c731ea239445f48f4919e22b5c5cd8c811b0604c441286951442324c6e48f8518ce2adc7a88e5117d23d246c186951f0a320456988251b92269c639813119262b2c5678cf115ae3a9c629812113e60ddc5ab8e5f17ee2f346198a5a98cf312c6338ccb02f628a408682a515da30247228ef91889360e55b8f511ca22fa475389cb13e60ddc6298d8316ea2ddc5088dc71f8e3e146898ab71ea239445f48fc71f0a3a9c6c18b751b8e257c5bb8acb159e33c456b8c7313e60ddc62985ef054a324c6048af315d9344e51480051a26318c6048d4d1c8a27ec7b74fc79ea2360c5ba8a11130e2ddc5658acf19e22b5c63989f306ee31ac7e38acb159e33c456b89ad1dd617bc1a1894a9f8f324c6348aed1f8e3dec60482a51b653f1e7a88d8316ea28444e58fc71a0527ee62989fb17ed360e55b8acb159e33c456b8f511ca22fa47a48c73139627cc1bb8c6b1b0617bc08682a5192631a46048aed1f2e2adc5658acf19e22b5c6c182a518122b4c4fa8c8118322e6c7a88e5117d23d244d68eeb18a61a245ce8985188a2a3c55b8a43173a2b2c5678cf115ae2e6c7a88e5117d23d244d68eeb15922b0c54a829b1e76197c498800d031a316c7088dfd164e2fec5398d171406342c54b8fa4951f3b3c5f18b7d151e069c7db8c9f1d753e5e50889871ef63e5c6814d0b9e62342a767cef91f09360e55b8c8115962b3c6788ad717363d447288be91e92314c3448ac915a62b0c5148663000a318c6c18467142233445ce8ecf15a22e247c28c0916fa3be46e44a2995962b3c6788ad7173626b47758ac5158636440438bd899032adc5658acf19e22b5c5cd8f511ca22fa47a489ad1dd631cc4e589f306ee31ac5628ac3195231a42f781310686364433180051902318c5148ab713e60ddc63589cb18da3d445658acf19e22b5c6398ca918d217bc7288be91e9204c45628ac3173626b477583431b2200146318d4d19b637345ba8b7714222bb44c38d131ef63022514cd831452047c6b84cf1956e3d447288be913962b4c67881b717562adc6668b75173a33c45e68f511ca22fa47a489ad1dd62df45cb8a8f104a31ec5df4bab9b9232a455b8f51175639445f48ea718e627cc1bb8c6b18a609546e68c690e7220146048aed1e4e2fda666cccd174a2fda666cf511422261c5d58c7313e60ddc63589cb18da33345e98ca919b637346348739100a28ac6044bd3956e33347a88e5117d23d246e38bab19e206dc5e68bd3135a3bac63989cb13e60ddc6358acb159e2b4c6e48b97151e20945df8c9f18860a8414c8dbf156e3d447288be919e206dc5698dc9172e26b47758a8f1e9220945e68bbf180a00344b38cfb1f0936fe6818c690e7236fc7b14ccd956e3d445088cf1036e39445f48f4913962b4c6668ab71ea2371c5088bab1ca22fa463989f306ee31ac6298dcd18d21ce4402872d18122bb47228fc71f0933366548dc9104a33325d5cab719e206dc5e68f511ca22fa47a489ad1dd631cc4f9837718d6272c629825515a62eac6e48ca91b9a31a4098811f16c228446e38467186a2d845d28bf6986b30d43b58c811a4a33f47e18aed17662dbc59d8bf696c32adc4e58f511ca22fa45d58ad319e206dc6e48ca917c62f4c4f9837718d6314c46a89f516c22e9c671829b15563e147c78e6296c32adc5b08cf1179a3d447288be91e9226b47758c7313e60ddc6358c5306423734634811f182e2bb457b8c091e36275c6f74af7826228e45ba8af71db61bf47b08f0697572adc63989f306ee31ac5d58c691ea239445f48f49104a26b47758a8f172e33c45e68bbf193e1dac6a68c4305320f941508bd3159e2b2c08f8f631ae236fc5148af7198228425d2cab7174e3d447288be91d4e314c5088dc70ffa2ce47828c0897572adc7a88e5117d23d2441289ad1dd62a3c5cb8cf1179a2efc64f876b1a9a2eac5b08bd3174a27d456989f306ee31ac4e58c6d0a8a32bc62988d51a063e3c56e8969131a371c51389ab14c62e7a6a6cab71ca22fa47a48ce31a9933c655b8f511ca22fa47a489ad1dd631cc4f9837715922b0c6788bc514362df45cb8a8f104a3ea454c8ce31a9a1dac0a382df193e37f45fd8d0716ee342c6498aed11da1f546044fa9956e3d447288be91e92286c41289ad1dd62a3c6788bc518e6272c4f9837718d63ea46548dcd18d2139c683811f18860f945124fa9956e3d447288be91e92286c41289ad1dd6) (ReplayFast.packedGroup 6 0x359a750cc5302423a82571cafd1d063e1451b845b0a963eb4498800d031a33b45fa8c0517f63fcc63a8b6315c62f142ac8d991abe33bc5d3892d1e8e2f92571cad3158e2b8c6c6887d170a30046e9496d9cfa396c76b893902de261c4b68b3715da2edc60480d319f201ec56b8b9517722cfc5758d9117b21f6c1a18bd518ea334c7754bb998aa27d456989f306ee31ac4e58c6d0a8a32bc62981eb1fa636dc5dc8b6318e92cde4c38acf15962cdc51680df04e6302456b8c251b632e5479c4a2d95962b3c62981eb19f233945d380d316a22d9c6048f3915ad25b65658acf18a607ac4f98377178a33e40698c0906d2110c5768ad7166e25b2776cab7174239446e38be910fa3d247768f8494272b2c5678c5303d62f1428d8ce516ce2b5a51fcab7174231cc4fa8ad313e60ddc63589cb18da15146578c5d1ca638045368b011f0a21f47764e71956e2e8463989f515a627cc1bb8c6b139631b42a28caf18ba394c62981eb177232dc7008a6d160239c47c24cb7966a034c7e94bb9972227cc1bb8c6b139631b42a289f515a62f9449e82270462327c5dc4bb7956e27cc1bb8dcd15da096c5db8a8515322e844fa8ad318d6272c6368545195e31745618ac7099e205c63287ef084e2fd46768c9f196e1a146128c2918ea2df45c88ff3177228fc66a8a13120e2dcc7568a2d1b6130965d089f515a627cc1bb8c6b139631b42a28caf18ba05a46124c2995962b3c62981211852360456b88ed1eda3baa5d0cab718e627d456989f306ee31ac4e58c6d0a8a32bc62e8e5318a61a245d08ef712ea37fc73e8e011d6a39444ac8ca917ee2da466d8a85202631d44d38ecf156e31cc4ba8dff1ca227d456989f306ee31ac4e58c6d0a8a32bc8098c75134e3ad45b48cdb150a3d6c5fb8ca918ba39f477b8bc118a62b1c4b48b71201a320c6348ba70d3205346048cf7099e0da464c865a9d9f3a345808ecf197a30b46048c69177a054c1b48eeb11da3cda809cab713e60ddc63589cb18da31cc4ba8eb516d2336c6ff89f515a615146578bf71952317473e89591ca63804629901312d22ce45b88c831bb631a47f78705174e378a809cab716fa31cc4ba89f515a627cc1bb8c6b139631b42a28caf1d6a2da466d8a8515323d6c5fb8ca91dee31747298c53017e2b245618ac714da2c0473c887d195a404c0788ff3186236546528c69179a2ecc5e282251a9d3d6e55b8c7312ea3ad44f9837718d6272c6368f5b156e2d4463989751bfe39444fa8ad313e60ddc63589cb18da15146578acb159e314c0908b9517222b5c63a81b7162d3d6e66d8b69956e2fdc63989f515a627cc1bb8c6b139631b42a28caf18ba25d473e8c5316d23d6c7464975956e2e846398c5312ea256c49c8ea51cb5256e55b8c5312b62cd44e58ad313ea315460c8ca91b9a25d477b89f306ee31ac6368545195e317409081eb15e22b245618bf716823c8c8038aab18d22bf47418a99133231d45be8b9108da3fcc2b88665063e327c5fa8dfd19962de449e8ed51ba62d6460483b51fde20a45328ffd129a1c84677495b956e31544ba89f515a627cc1bb8c6b139631b42a28caf18ba314c0f586891cb63b5c599895b0b76378c53589f91342269c4d58c751cf62fdc5c88f05127a30dc6048fc199963f024bacc5303d6134c4ba8d33156e272c56989f512ea315460c8ca909a6261c77b8ba118e627cc1bb8c6b18da15146578c5303d62bc45618b3513923f4c5d98bf71682403c5f28f2312522aac63a8b8d18d23c7454c8b7d127a3cac5d68bc5147e08c45238b729a67396c0de816f19f22f1462986891a66272c56989f518aa30646548ef713e60ddc6358c6d0a8a32bc5638bf712ba317c11281531b4230246348eeb134e26ac267825b18ea39ec57184e711da3aba4bacab709a625d44b489731dee27d456989f306ee31ac4e58c6d0a8a32bc62e8e531b8a2b2c5678c5303d61a244e38af115862b1c49c8e511b8e3e745f48b79166a27247a48fd317662fdc5a0900f1dba21f449489af1b2a34cc77587ef131e3b9c6db8ca91a062d9c6258dc917d62b5a77bcab718e6272c5658acf18a627d45698ef71b9a32a47fc8eb518323a4c4e48c5512a2340c72f8d3f168a2d9c5b18b5915ae37246258b7b180626bc5f58eea96f72adc4e58ef71b9a32a47fc8ad318e63ad44fa8c1918aa397c69f8b631b922df45ac8c4b16a225446818a9915922b0c6228cd1130a3bfc6ec8b3f071e2dea72fcab709a616ec6224d3f956e272c77b8dcd19523fe47498ad313ea306462a8c5318e63ad44e48b35174207ac3448db717ee3a94494898f1a65254655b89cb19523fe47498c731d6a2bc45a04ef7956e31cc4fa8ad313e60ddc63589cb18da15146578c5d18a607ac3448aed1dee23e473e8b371cb6254477b88f915962b3c62981211a7e2d445c88b9518c22b5c4d381b71cbd34fe77b89f306ee2bb45fb8d3f156e27a44e588f9156232a463989f515a627cc1bb8c6b18da15146578c5d1cfa2cdc5658acf18a60c8412a812103d62afc5498b6f156e2a4c55f8ba118e62b145618d6918a604840d38c61134e3d126b4cd690cc6001461d8a13142e32dc70c8b0d16321d346b24b6f95ae2d9c5b7827313d6337c78d829918121d345868bcd140a2c8c4cc8bdf18c2330c6cd49eb956e2b3c5658c5313d6)))) (q (q (ReplayFast.packedGroup 6 0x392c3e58d0916062f141d18ca71b6e2bb46048ad71dd62cfc68687651641311663a89a51e8924e649c8e51188a371c72d8be91bfe2cd46818c691e462fda59acb35139627cc1bb8c6b18a623540f58ac515a62b0c3e58b5f17ee36dc6af8f2312c23a8c4c88bc51b8631a46498cf515da39946548d0d17aa3e3c6e48b9917b1250e55b8ff913e60ddc63589cb15a627d462a8c19195231a44b68aab174231cc6368545195e31747298acf1596250c73e8e0114da3a345808f851dc2314c59f8f2117ed3b867708c53024213fc5964ee198ea15c47708eb1156e2e844fa8ad313e60ddc63589cb18da15146578c5d1ca631cc4a18c751dc22df47008f85146a1c4c5438b9d18aa314c46a8ac91586327c602800d1bae28d45ce89f515a627cc1bb8c6b139631b42a28caf15922b0c5a88b5d18ea2df45308c889baf375c6d68be7171a2e9c7c78be5035e3992758ceb115ae2fdc4a38fdf18113fe655b89cb18e63fe475a8ca91b9a27d456989f306ee31ac6368545195e31747298b01174238047c28a35150e29b473e8c531586116c7d68bf71d462bb473c887d14dd3fe655b896d1742272c62981eb13e60ddc4fa8ad317ee3fe455b8bf71742272c4f9837718a62b0c6548dcd14722adc4f9837718d6272c636896d19b62d7c4fa8ad30a8a32bc62e8acb159e314c46a8121158a315457e8ab718aa272c6548dcd13e60ddc6358c6d12da336c5fb8ba113ea2b4c2a28caf18ba314c0f58ac311f22cd44b08ea31bb62bb45d9870512523afc5af89f306ee31ac4e58c6d0a8a2b2c5678c5310d223545698a870e26116c51b8fad12622fd476a8c091e0204d46a18f0900f6301c56b4ebf9f0a3afc741887d16f21f2c7e990111b862f9464f89f718e92bf657e89870f96329c7758abf1512047c7038a3716122adc4fa8ad313e60ddc63589cb18da15146578c5d15fa261c7038acf1596314c46a8ca71dd62a240908a551d7e291c5ce8a45189238a414c865f063e375463a8f09165a2f547bb4b09961228dc5678acb18a623546538eeb023e2a2455f8a31145e2ea45be84e70c2e34a4498800d150230145df4ba9945e28c45678acb18a623546538eeb15122afc4fa8ad313e60ddc63589cb18da1514657812118ea3c245968ec3134a2f545e68ba91cb22c345d782991c2e081a584cb091d5628f45958acf16be2b2c62988d50f96329c775811f15122afc4f9837718d6272c636854513ea2b245628ad309ce185c7268ab3063e310c6658299161a34ac5ea80dd033e39946ce81af17c92ace5678b5f1596314c46a87cb194e3bac54489f306ee31ac4e58c6d0a8a181c0f589f515a630f45598be517523f4c0d784ab16852cae63a8f09165a2f547c78f01179a2c3460487fb08862cac6734a39927239446e38e5b17d228e459a89611d463d247c28ddb15da2a1c22d8fad176640227fccff918322ac47c28c5511f22a1c22d8a371f5a31146e38b351d4624c40068bf5180a284c5768dcd1a061f2c7e98dc3189627dc6e44a1394262de46c6500990fa2de48044e4d8c2e2b3c5658c5311aa329c77584e7146e047c54489f306ee31ac4e58c6d0a8a27d45698c071a523e3c0068e65180a06bc7264bbf97022efa6eaca8916fa139c30b8dd515661ae46944e07956e2e844fa8ad313e60ddc63589cb18da15146578c5d1ca637147c28ead14aa291c703496d92da2fda612cc25181136c65678acb178a0e8c4448ad71b6230224b6cab718e627d456989f306ee31ac4e58c6d0a8a32bc62e8c5312da271455b896d18e627d456989f306ee31ac4e58c6d0a8a32bc62e89871d3e2adc4c3896d150a2e8463989f515a627cc1bb8c6b139631b42a28caf18ba394c62980bf02422b0c4b08ea31c062adc6298ea312c2261c5428ba1139627cc1bb8c6b03d62b4c5618f23166a31a46498ca91f763ec45608aed19ea3e143898fdb014a37245b18ce5178a3f42701cdff1c0229b45808e031ca23e1467a8dcd18d21c4c7ed80a515da12bc7908c75168e13fc7e88bc51d293a7e47c8e7d1cb63ec449c8dcd18d23a7c63a8a99156e2e4449c8c55150a27cc1bb8c6b139631b42a28acb159e314c05f81eb13ea2b4c5b38b5915ae30dc5f2893d17d6332c775831111b233dc66a8ba71e22302254ccb9102de2a145658acf18a607ac4f983771a122bb454c8b3f19ca32dc1d18ad695332adc3ab8b9116fa24e462a8a9918a607ac5648ac31bb232b466580f1127a36340d88bc513163c7a4e2ce8d1dae31147918c5518d2271265bcc5303d633946db8bc511122e9c79c8c089d3f314c0908b631d27193427f899492db2adc5428ba118e6272c62981eb13ea2b4c4b68ca91ff23ad460c8ab11d263e1462a8b350a961c4c6228dc71d3e28d40528dc91e8e36b45b18c4b031a33b46728cb717f614bc22d8bc518121bf4614496d956e37345428c7313ea2b4c4f9837718d6272c6368545195e31745658acf18a607ac5628ac312da2adc6e68a85174227d456989f306ee31ac4e58c6d0a8a32bc62e8c5303d63a8c576825b147e2cd47768c5515c627cc1bb8dcd18a63a8c5768eed147e2cd45098c55130e27cc1bb8dcd15962b3c6298ea315da28fc59a8a8513ea2b4c63589cb18da151465781eb15862edc6048e7118ea32dc7a68ea117ca2b5c4d48b8b1dd62afc08f83431e62) (q (ReplayFast.packedGroup 5 0x3ad462981211d0a27d45698545195e37fc7288c7518ba25b45ae8cdb18aa2e847298e011f0a26147598e7d16a22d5c6008be51dfe0c4273ecab712da26144fa8ad313e60ddc63589cb18da15146578c5d18e63acc75a8c5302423a146ff8e5118ea39f45ae8cdb029a2e847298e011f0a2a1c0828c551da632a44ec89a917ee3bac5b88a370c0631a450e854b031a3d1c5fd8be519e60c0479881b713292d765ae89a513b13a1655b896d130a2e8463989f515a627cc1bb8c6b139631b42a28caf18ba394c6298bf71d0a2adc4b68bf712c626144b48ba118e627d456989f306ee31ac4e58c6d0a8a32bc62e8e531b8a314c5998f2518123ab455b8acb159e314c4b68bf71e4a3024599898512d62e844fa8ad313e60ddc63589cb18da151465781eb151a28245588c2319523b4c7a48c551d8e2e4455b8ec713ea2b4c4f9837718d6272c6368545195e28244b6898512d62e845468c5317ee3c946048c231e9231545588ca91b9a2ccc4b180bf03d62b245628ac711022d7c7868f291e2a36dc0cb87051746376c72d8a6b12aa2f945c682271b3e08c41e68c9f17ea30f46328bcd1a752e4666d8b9102d230dc79c8b5915ae36644f9837718d62fdc4b68c5316e23a8c5db4d999cb60c3c6cc82731b622eda756cec11d4a3ab46ed8c550e0a3464786888115553a1673e8e011d6a3acc5b88ea31f0a32a47698c691b9a3a145338aed1d7a3b525dbcbb718d13b1e55b89f515a627cc1bb8c6b139631b42a28caf141225b44c2896b17422a346298bf71e4a30246118f4918aa2ac46548dcd166607ac5e28cef186e2aac4408ec6986f27cc1bb8c6b139631b42a289f5172230dc7e0893c99df2f14629896d1e4a302459981eb13e60ddc5ac8d9919de0c3c5768ea31cb528265468a3718a625b45fb8f2518122ccc4b1898513962b4c5048a0b11f208046ed87051e1a2e9c4408e750cbe24c452f8bf51f0634646814f839b9a25b44f9837718d6314c5b88ea31f0631a275ecab718e627d456989f306ee31ac4e58c6d0a8a32bc62e8c531e4a39f475e8eb49a332adc4e58ad313ea2e8468c8c55183232a45458b9112da27cc1bb8c6b18a6293c526814d19aa002464f8b7311f23fcc5b88c689dab24c46048bf51da936c66d88889020a3092665cccb1ec933be62981eb13e62f141058d99125a33ba4b6cab718e6272c4f9837718d6314c4b68ff9127225b44fa8ad313e60ddc63589cb18da15146578c53024231545558943188a2adc4fa896d13e60ddc6358ad318aa2aac4a18b5f1ff2272c60c8ca918d237346368545195e31745658acf18a623540f58ac517ee3c8c72d8ed702de) (ReplayFast.packedGroup 4 0x26145698ef317c62e844fa8caf18ea39445f48f85152204145a88c19195223e44af8b3318a607ac56380751bc6357c5e38889127539de73b8c0899e705346794b5193e60ddc63589cb18da15144fa8ad316a22d645f283550ad2332c7ff4eeb92da3a147a28c6111f2314c7758b7117ed3bae55b8eeb1d0a3d1463089f306ee31ac4e58c6d0a8a25b44c28ad31de62e844fa8caf18ea39445f48f8508422f8c60c8ca91b9a3ad459988f912be314c6ed8bb303d62b1c634854b194625b475a8b3315962b3c62981eb13e60ddc5e28d5f00ea30241b4844315da3b9456b4ca399462adc0828a91155e2aa405c8daf14f6003430e8c8d1c4e36ac6ba4ca3981201d46f18d5f14ce2f1c651893a9e8b3ad4629812116c63d14775803315f13d1655b8acb159e314c4b68eb502423d1472d8bf71e4a30244768abf13ea2b4c4f9837718d6272c6368545195e31747298dc517423b0415b88f9156232a45428b6315863a4c3268c69132a2f340db8ad7172a110c6b34f4592da3ad45998969139627cc1bb8c6b18a604844fa8ad3158e257c6ed8bb317ee3c945b887051e8a302478689a9174e3bac3a688ed18e6315460c8ca91b9a31a46fd84cf06d23072639cab7150a31cc6298cd11d4a174472a8a3717d93ad655b89f306ee31ac4e58c6d18e6))) (q (ReplayFast.packedGroup 3 0x3a144f9837718d6272c6368c53024207ac5588c6119b62d8c4408ec312be36dc4a98e5a92bf25b475a8b3312be314c6ed88811bc61c145fb4985956e3a144b68985174227d456989f306ee31ac4e58c6d0a8a32bc7a28c751de639445f48f8519e62adc75a8e851e8a31844f9837718d6272c636854512da26145698ef317c62e844fa8caf18ea39445f48f85152204145a88eeb1666314c0f588ed1e623da46044cf399e62adc7428f4518c227cc1bb8c6b139631b42a2896d130a2b4c7798ba113ea32bc63a8e5117d23e1454884210012196c6768bf51cee2adc75a8e851e8a31844f9837718d6272c636854512da) (q (ReplayFast.packedGroup 2 0x31ac4fa8ad3166623e44af8aab12ee31547c28cd118d22adc4c28eb512da27cc1bb8c6b139631b462989f515a62b1c32f893113e22fd447c895f19b6340c6e68bf71d7a2dc47518dfb1dfe312c6778fe9181131a64c2896d13e60ddc63589cb18a623e44af8d0317ee2dc45338c68966726144b68eb51666) (ReplayFast.packedGroup 0 0x55b898512da25a45d089f306ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000000002000000080000000000000000080000000000000400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000002000000080000000000000000080000000000000400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j2.mpr trivial)
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j5.mpr trivial)
  have b121 : plus l z d 121 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j6.mpr trivial)
  exact peel_all [8,34,46,103,175,205,243] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b51,b87,b102,b121]) rfl
