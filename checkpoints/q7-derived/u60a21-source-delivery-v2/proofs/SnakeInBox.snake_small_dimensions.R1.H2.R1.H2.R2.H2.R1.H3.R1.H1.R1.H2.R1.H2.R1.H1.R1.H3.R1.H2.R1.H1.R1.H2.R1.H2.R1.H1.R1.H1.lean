import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 56859399)) (.fork (leaf 29138736029701) (leaf 58219437))) (.fork (.fork (leaf 100616656707719) (leaf 226)) (leaf 4260193))) (.fork (.fork (.fork (leaf 4473219) (leaf 871577492225609515379708264480)) (.fork (leaf 4342105) (leaf 4309321))) (.fork (.fork (leaf 92918464454791) (leaf 39058595863)) (leaf 103915996749877)))) (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 18144022454295)) (.fork (leaf 583) (leaf 443777786579))) (.fork (.fork (leaf 57729796874309) (leaf 16476112489837125755)) (leaf 122608365592731))) (.fork (.fork (.fork (leaf 42817151055) (leaf 767577834835439091427274178582)) (leaf 4407703)) (.fork (.fork (leaf 58384725) (leaf 4522453)) (leaf 4407803))))) (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 141304358969537)) (.fork (leaf 4260169) (leaf 72018481422339))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 679)) (leaf 464315605771))) (.fork (.fork (.fork (leaf 4506095) (leaf 89619526868995)) (.fork (leaf 767577834835439090877182820374) (leaf 473711993635))) (.fork (.fork (leaf 4473239) (leaf 53332690001999)) (leaf 4473301)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1228113899115955196763739390064)) (.fork (leaf 48934106505241) (leaf 47380054034))) (.fork (.fork (leaf 123709622493337) (leaf 4227401)) (leaf 53942691))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 54628696190)) (leaf 128104447402121)) (.fork (.fork (leaf 138001260109979) (leaf 43435608825863)) (leaf 673482905652448238364382052360))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 23 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 742796666782183246296282071052)) (.fork (leaf 118208171548823) (leaf 577))) (.fork (.fork (leaf 53926305) (leaf 112706183602245)) (leaf 35737953542169))) (.fork (.fork (.fork (leaf 154) (leaf 4456897)) (.fork (leaf 732911281978543928618877485064) (leaf 105015105872015))) (.fork (.fork (leaf 106115691372719) (leaf 137996964552763)) (leaf 67627280851043)))) (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 103915459813421)) (.fork (leaf 4555177) (leaf 4456841))) (.fork (.fork (leaf 4587973) (leaf 48930482233367)) (leaf 62128917192777))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 812149115899473287231209766920)) (leaf 99509627953173)) (.fork (.fork (leaf 53330676293663) (leaf 107212249784323)) (leaf 121510062301261))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4522493)) (.fork (leaf 70927023611969) (leaf 53332287234073))) (.fork (.fork (leaf 4538769) (leaf 53689057392)) (leaf 1158785629363639204299945443412))) (.fork (.fork (.fork (leaf 4571533) (leaf 1044890913106860332580175134758)) (.fork (leaf 5014110) (leaf 140204577906811))) (.fork (.fork (leaf 4530727) (leaf 85216110796819)) (leaf 136903762026697)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 54483429)) (.fork (leaf 139105067245805) (leaf 633))) (.fork (.fork (leaf 831958574084535202057401466896) (leaf 135804653068487)) (leaf 990414901474535384244131266576))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 38521659407)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 31339638497305) (leaf 21442020302851)) (leaf 4555191))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 137997233119291)) (.fork (leaf 130303739076653) (leaf 4538775))) (.fork (.fork (leaf 128108608430249) (leaf 128108474425541)) (leaf 4555181))) (.fork (.fork (.fork (leaf 114908697043081) (leaf 57826173)) (.fork (leaf 132507057627309) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 62125695672361) (leaf 466060649233)) (leaf 4424093)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 133606032564323)) (.fork (leaf 46734143692805) (leaf 135804250415303))) (.fork (.fork (leaf 4489613) (leaf 4309289)) (leaf 673482905652376172523805573128))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 87421577519247)) (leaf 29140078370853)) (.fork (.fork (leaf 50601672770) (leaf 970595771292620742025836265480)) (leaf 4522389))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 4342113)) (.fork (leaf 931005867408065628105368862776) (leaf 117110136348821))) (.fork (.fork (leaf 139105067229307) (leaf 4571565)) (leaf 4391289))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 4342033)) (.fork (leaf 35737416605737) (leaf 56924943))) (.fork (.fork (leaf 4587981) (leaf 4440477)) (leaf 123710025162911)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 138004481728683)) (.fork (leaf 101716973658265) (leaf 130304812884013))) (.fork (.fork (leaf 56548065) (leaf 123709085573325)) (leaf 131407143362735))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 29140078338053)) (leaf 134705812644067)) (.fork (.fork (leaf 4235779) (leaf 92919001325703)) (leaf 476799378221))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 5021748)) (.fork (leaf 68727597867061) (leaf 46734412161093))) (.fork (.fork (leaf 4440523) (leaf 136905775325399)) (leaf 53332555767885))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 4456873)) (.fork (leaf 940910596906454227163330347068) (leaf 106115288703129))) (.fork (.fork (leaf 4334095) (leaf 119311441764563)) (leaf 1143928535577245169356555534414)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 42414448713)) (.fork (leaf 4325725) (leaf 1168690358751333829216279134296))) (.fork (.fork (leaf 140202833862871) (leaf 53385567)) (leaf 136905372803301))) (.fork (.fork (.fork (leaf 4489723) (leaf 62127843418185)) (leaf 46732801122309)) (.fork (.fork (leaf 141304358969569) (leaf 46574649350)) (leaf 119311441764553))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 53746059)) (.fork (leaf 655) (leaf 1208304440598833875863278780520))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 119310501748873)) (leaf 4424157))) (.fork (.fork (.fork (leaf 4424189) (leaf 51272843340)) (leaf 58186665)) (.fork (.fork (leaf 127008828317795) (leaf 1143928535577249675704961974350)) (leaf 792339655980340863884071403552)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 70926889590897)) (.fork (leaf 970605443289509498214958530568) (leaf 57432909))) (.fork (.fork (leaf 47834058006599) (leaf 43891023967)) (leaf 841863303177095435342177665044))) (.fork (.fork (.fork (leaf 56367819) (leaf 47782756376)) (leaf 70926620958785)) (.fork (.fork (leaf 4522497) (leaf 461630923525)) (leaf 472369652513))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 54431396159491)) (.fork (leaf 4358441) (leaf 70927023808609))) (.fork (.fork (leaf 140204578889951) (leaf 688339999733882083300511727622)) (leaf 1143928535060736335292688089166))) (.fork (.fork (.fork (leaf 56728311) (leaf 442032743119)) (.fork (leaf 1129071441495703231432567619656) (leaf 4260113))) (.fork (.fork (leaf 105014032031895) (leaf 4506059)) (leaf 91819355463811)))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 56711925)) (.fork (leaf 56908557) (leaf 58039191))) (.fork (.fork (leaf 136901614280873) (leaf 29139004497941)) (leaf 4358509))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 53328528777233)) (leaf 70926620696633)) (.fork (.fork (leaf 95115071037453) (leaf 55630449)) (leaf 4325655))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 15935667331822084195)) (.fork (leaf 53331750035473) (leaf 125908377215173))) (.fork (.fork (leaf 58384741) (leaf 1143923699357457876775989264462)) (leaf 4260161))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 817101480593356630685620125706)) (.fork (leaf 114912724033613) (leaf 138003542139035))) (.fork (.fork (leaf 647) (leaf 52642485)) (leaf 455590388467)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 80823165411331)) (.fork (leaf 85214231748619) (leaf 132506252353737))) (.fork (.fork (leaf 16480603444543774819) (leaf 140200686117023)) (leaf 103915996995637))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 4473271)) (leaf 4440531)) (.fork (.fork (leaf 44535523123217) (leaf 42334217674757)) (leaf 54335955))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(monoC true 29 11 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 130307497681093)) (.fork (leaf 4276535) (leaf 4522395))) (.fork (.fork (leaf 57793401) (leaf 131404458745903)) (leaf 4342049))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 4424081)) (.fork (leaf 103915460059181) (leaf 85218258296859))) (.fork (.fork (leaf 44535388905489) (leaf 26)) (leaf 871577492225609516479488393296)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 1158778375661147563935220793428)) (.fork (leaf 4473315) (leaf 138005287166179))) (.fork (.fork (leaf 55614063) (leaf 42280214599)) (leaf 105015105904687))) (.fork (.fork (.fork (leaf 4260137) (leaf 124801751228515)) (leaf 4587977)) (.fork (.fork (leaf 57105189) (leaf 1218209169838954549289179250796)) (leaf 57269049))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 55777923)) (.fork (leaf 132506789388457) (leaf 86322064891931))) (.fork (.fork (leaf 4325685) (leaf 1084492905179650891422031331382)) (leaf 131407277777123))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4243757)) (.fork (leaf 70926621122649) (leaf 58384767))) (.fork (.fork (leaf 464852542219) (leaf 45099130993)) (leaf 139104127393965)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 127005875364007)) (.fork (leaf 455456154355) (leaf 66528305913909))) (.fork (.fork (leaf 130303739125805) (leaf 132506789388489)) (leaf 4456953))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 1134023806189564056888371396682)) (leaf 105015105675311)) (.fork (.fork (leaf 123709890896077) (leaf 128107668906181)) (leaf 85221614641283))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 28 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 58384727)) (.fork (leaf 70927023825015) (leaf 85221748859011))) (.fork (.fork (leaf 43756789853) (leaf 123709890863261)) (leaf 127008023060679))) (.fork (.fork (.fork (leaf 137997098901563) (leaf 91818415939715)) (.fork (leaf 80814775779332) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 4473321) (leaf 133605898084451)) (leaf 53332287332425)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 137997098901611)) (.fork (leaf 4497955) (leaf 43433863536647))) (.fork (.fork (leaf 4424109) (leaf 58384687)) (leaf 985462536780692576485103419406))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 26941055115281)) (leaf 138005018599603)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4489713)) (leaf 1178595087991454503742496538716))))) (.fork (.fork (.fork (.fork (.fork (leaf 970605443289509502063450554376) (leaf 54172095)) (.fork (leaf 58399683) (leaf 4505991))) (.fork (.fork (leaf 4391269) (leaf 122610110881991)) (leaf 58384685))) (.fork (.fork (.fork (leaf 4227425) (leaf 54548973)) (.fork (leaf 812149115899509316028228730888) (leaf 4407779))) (.fork (.fork (leaf 4473267) (leaf 66526963769429)) (leaf 1138976170883411369896696709196)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 140200551833775)) (.fork (leaf 56628003266567) (leaf 62129454243913))) (.fork (.fork (leaf 4489697) (leaf 127004935774343)) (leaf 1109271653573455062324326301760))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 139104933028021)) (leaf 139103322218701)) (.fork (.fork (leaf 53823291506) (leaf 67627817787491)) (leaf 1124119076506712518494186946630))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(monoC true 8 6 (by decide))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 18143888220177)) (.fork (leaf 4506031) (leaf 137996964618331))) (.fork (.fork (leaf 59930162520133) (leaf 62129722662957)) (leaf 16480616639220310139))) (.fork (.fork (.fork (leaf 52828443) (leaf 64328208916533)) (.fork (leaf 55401045) (leaf 53975463))) (.fork (.fork (leaf 96214716899367) (leaf 4588003)) (leaf 74225826193411)))) (.fork (.fork (.fork (.fork (leaf 950815326183454880137596371008) (leaf 53401953)) (.fork (leaf 1223161534459014884902752075886) (leaf 140203907735783))) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 141303956250849)) (leaf 653))) (.fork (.fork (.fork (leaf 51809779796) (leaf 141304358985967)) (leaf 132505178546321)) (.fork (.fork (leaf 128107132035271) (leaf 72019286745091)) (leaf 16512106102483017787))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4555265)) (.fork (leaf 4211023) (leaf 4366867))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 57596769)) (leaf 130306960629957))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 55417431)) (leaf 135804250415255)) (.fork (.fork (leaf 137997233119323) (leaf 57990033)) (leaf 132505178595473)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 136904835899593)) (.fork (leaf 4342093) (leaf 89619258433539))) (.fork (.fork (leaf 42334217707533) (leaf 62129856716879)) (leaf 4596271))) (.fork (.fork (.fork (leaf 54352341) (leaf 137997233119339)) (leaf 1208304440598833875861399470184)) (.fork (.fork (leaf 4456905) (leaf 4538831)) (leaf 1168690358751333830316596461656))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(monoC true 7 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 48, 32, 128] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 123, 75] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 57731139264581)) (.fork (leaf 129207986053219) (leaf 140204578889967))) (.fork (.fork (leaf 131404458746027) (leaf 140204578791547)) (leaf 87420906365063))) (.fork (.fork (.fork (leaf 4538825) (leaf 35738221977645)) (.fork (leaf 123709622493385) (leaf 87421711769627))) (.fork (.fork (leaf 53330676293661) (leaf 4473305)) (leaf 4358453)))) (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 4391243)) (.fork (leaf 83022322917507) (leaf 140204310323383))) (.fork (.fork (leaf 119307280507017) (leaf 4489709)) (leaf 123709622509769))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 84122371432583)) (leaf 4456887)) (.fork (.fork (leaf 4276565) (leaf 127008828350631)) (leaf 119311307415701))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4456919)) (.fork (leaf 4538777) (leaf 4587987))) (.fork (.fork (leaf 4424185) (leaf 96216999387271)) (leaf 4407743))) (.fork (.fork (.fork (leaf 467537224469) (leaf 62129856700463)) (.fork (leaf 434515632827) (leaf 4243805))) (.fork (.fork (leaf 668530540958528860065840054278) (leaf 139103322218709)) (leaf 57731273269289)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 141303956119745)) (.fork (leaf 1163737994057491022556762914902) (leaf 125909316690019))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4522393)) (leaf 134705544077493))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4456855)) (leaf 98)) (.fork (.fork (leaf 443643552467) (leaf 4538773)) (leaf 5218911))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 125907840344261)) (.fork (leaf 135801968418967) (leaf 4407755))) (.fork (.fork (leaf 65427854778423) (leaf 467671458581)) (leaf 114912455172233))) (.fork (.fork (.fork (leaf 4407763) (leaf 55530236715013)) (.fork (leaf 58384647) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 113811198697607) (leaf 1049828770395719859609753681960)) (leaf 56138415)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 141304224768245)) (.fork (leaf 4555201) (leaf 4440525))) (.fork (.fork (leaf 135805190037703) (leaf 135805324288227)) (leaf 58383297))) (.fork (.fork (.fork (leaf 4563499) (leaf 1010224359954776731096469012504)) (leaf 4497955)) (.fork (.fork (leaf 112707257344069) (leaf 61029808201775)) (leaf 822053845287149898848545570828))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 693292364427729395758477246472)) (.fork (leaf 70926621089897) (leaf 62125695688749))) (.fork (.fork (leaf 134702591025205) (leaf 455858856691)) (leaf 51944013910))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 95119232573485)) (.fork (leaf 54303183) (leaf 4555257))) (.fork (.fork (leaf 140203907735727) (leaf 136904835670185)) (leaf 1129071441495734758279361364040)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 931005867666333557036501631032)) (.fork (leaf 52883652708) (leaf 110512261243017))) (.fork (.fork (leaf 58384665) (leaf 85214097530899)) (leaf 1148876064014398190837610709072))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 1168690358751333830316596068440)) (leaf 57088803)) (.fork (.fork (leaf 128106594902153) (leaf 62126769446957)) (leaf 43488321625))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 1247920940039705221737177612408)) (.fork (leaf 4588027) (leaf 4571575))) (.fork (.fork (leaf 55941783) (leaf 134702322327605)) (leaf 4587989))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 39192829977)) (.fork (leaf 56531679) (leaf 732911281978543932467369508872))) (.fork (.fork (leaf 16516610251866202171) (leaf 881482221023039860632889884708)) (leaf 4227333)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4374825)) (.fork (leaf 55073325) (leaf 66528037642313))) (.fork (.fork (leaf 44535523156041) (leaf 137997233135739)) (leaf 124802288115811))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 12645390409731)) (leaf 66528440279095)) (.fork (.fork (leaf 55269957) (leaf 1138976170440675999679115264076)) (leaf 41877512257))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 123709890961617)) (.fork (leaf 4473335) (leaf 5021876))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4465183)) (leaf 141303956283625))) (.fork (.fork (.fork (leaf 1208304440598833874761887842408) (leaf 4456929)) (.fork (leaf 102814739554331) (leaf 4489665))) (.fork (.fork (leaf 136905641205941) (leaf 4243717)) (leaf 53582199)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 56498907)) (.fork (leaf 35738356211759) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 7194383321030331514884) (leaf 53331750363153)) (leaf 56892171))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 66528440148023)) (leaf 55253571)) (.fork (.fork (leaf 135804653084887) (leaf 53328528744465)) (leaf 141304358985919))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4473223)) (.fork (leaf 4407711) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 4538779) (leaf 85218258280459)) (leaf 136904298930377))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 70925010083873)) (.fork (leaf 56631493189671) (leaf 33538661785629))) (.fork (.fork (leaf 4342103) (leaf 124807791796355)) (leaf 140204444672231)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4522461)) (.fork (leaf 138003407855771) (leaf 18144022454287))) (.fork (.fork (leaf 4227361) (leaf 1025081454921766890906921844766)) (leaf 4210959))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 125906229502117)) (leaf 129208120270947)) (.fork (.fork (leaf 4407767) (leaf 4227369)) (leaf 114912455598217))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 138005152948451)) (.fork (leaf 112711552868493) (leaf 56302275))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4391285)) (leaf 436126442177))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4440549)) (leaf 105015105904807)) (.fork (.fork (leaf 54909465) (leaf 62127843434573)) (leaf 54680061)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 4407751)) (.fork (leaf 713101822022495500225963294736) (leaf 99517815234611))) (.fork (.fork (leaf 4473237) (leaf 95118293082253)) (leaf 95115071070253))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 54893079)) (leaf 128106595147973)) (.fork (.fork (leaf 136904298930329) (leaf 2163392811492445440261135065858036871672676356)) (leaf 68725718491165))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 990414902064898750246649135120)) (.fork (leaf 137997098901619) (leaf 15971647750865510403))) (.fork (.fork (leaf 70927023808577) (leaf 65428391780451)) (leaf 58006419))) (.fork (.fork (.fork (leaf 4399639) (leaf 4260175)) (.fork (leaf 16516663028425121947) (leaf 1105924))) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 51132727140421)) (leaf 911196409186092209084383756336)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 47245819920)) (.fork (leaf 4424129) (leaf 4211031))) (.fork (.fork (leaf 44964896879) (leaf 127008962797667)) (leaf 4473241))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4334095)) (leaf 4505993)) (.fork (.fork (leaf 117111747322053) (leaf 66524279136309)) (leaf 56630151028807))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 1010224360840251973481186525208)) (.fork (leaf 1188499817268455153417153937504) (leaf 4243781))) (.fork (.fork (leaf 4571561) (leaf 136905775440055)) (leaf 4276521))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 102814874558491)) (.fork (leaf 66526426767385) (leaf 62129722695761))) (.fork (.fork (leaf 53795217) (leaf 130306960629963)) (leaf 1084509830362490931463398277174)))) (.fork (.fork (.fork (.fork (leaf 132507191877839) (leaf 62129856897103)) (.fork (leaf 48933703852101) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 130307497500845) (leaf 1188499817268455151218130681952)) (leaf 99513654485013))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 1183547452611514839356069363806)) (leaf 57731273482279)) (.fork (.fork (leaf 124805644050563) (leaf 767577834835439091427274276902)) (leaf 62128917192781))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 14844413698051)) (.fork (leaf 437334549187) (leaf 1109271653573455062323789299776))) (.fork (.fork (leaf 861672762837928402911926779932) (leaf 141304358969585)) (leaf 4325749))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 139105066262651)) (.fork (leaf 4227373) (leaf 136904835899561))) (.fork (.fork (leaf 100617059377319) (leaf 139105067032699)) (leaf 4505997)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 66528037642343)) (.fork (leaf 55204413) (leaf 53332555702301))) (.fork (.fork (leaf 42682916941) (leaf 4440541)) (leaf 70927023743073))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 54319569)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 131403384741935) (leaf 14844950634499)) (leaf 141304224751809))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 66524279119913)) (.fork (leaf 458543538941) (leaf 68726792429613))) (.fork (.fork (leaf 112706183635021) (leaf 66524816023605)) (leaf 629))) (.fork (.fork (.fork (leaf 475054334761) (leaf 1119166712108022117865006071876)) (leaf 135805189939383)) (.fork (.fork (leaf 64328477483107) (leaf 123710025179345)) (leaf 125909315919971)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 131403384971311)) (.fork (leaf 35737953558581) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 4292909) (leaf 101717107974297)) (leaf 58384743))) (.fork (.fork (.fork (leaf 4588009) (leaf 4407707)) (leaf 4588031)) (.fork (.fork (leaf 57613155) (leaf 16084304263614980227)) (leaf 827006209390692394298373619726))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 4325717)) (.fork (leaf 52212482138) (leaf 131405666967751))) (.fork (.fork (leaf 4407775) (leaf 432904823479)) (leaf 1084509830362490931464203714614))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 70926084186217)) (.fork (leaf 4424161) (leaf 127005338427527))) (.fork (.fork (leaf 461496689413) (leaf 451026428647)) (leaf 70926889394241)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 58384695)) (.fork (leaf 58384761) (leaf 66524279119897))) (.fork (.fork (leaf 96210421899303) (leaf 4555259)) (leaf 114912858317001))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 119311039013061)) (leaf 4407731)) (.fork (.fork (leaf 139103322218653) (leaf 1267728283084220674327277469824)) (leaf 435857973953))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 124805778268291)) (.fork (leaf 140204578824383) (leaf 35736342732825))) (.fork (.fork (leaf 55531042021381) (leaf 693292364427837482149534138376)) (leaf 4522491))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 132506252353743)) (.fork (leaf 139100905971885) (leaf 55089711))) (.fork (.fork (leaf 99509896388629) (leaf 1163730740281207899548793618518)) (leaf 470758843163)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 133)) (.fork (leaf 473846227747) (leaf 118207768879239))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 48934106603545)) (leaf 42336097181701))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 4440499)) (leaf 52822711)) (.fork (.fork (leaf 55761537) (leaf 141303419347177)) (leaf 4522391))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 467805692693)) (.fork (leaf 123709622509721) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 55530505183301) (leaf 460154348287)) (leaf 4440557))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 470624609051)) (.fork (leaf 4522421) (leaf 4309327))) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 55237185)) (leaf 846815668756404478836625424406)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 66528306044981)) (.fork (leaf 57039645) (leaf 464584073995))) (.fork (.fork (leaf 57465681) (leaf 128107668971721)) (leaf 4456927))) (.fork (.fork (.fork (leaf 4588005) (leaf 4260121)) (leaf 48934106603603)) (.fork (.fork (leaf 15940171481205268579) (leaf 4358445)) (leaf 4506089))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 136903761928345)) (.fork (leaf 99517816021045) (leaf 141302345474265))) (.fork (.fork (leaf 70926889525313) (leaf 4407683)) (leaf 822024830477183337389646970892))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4555189)) (leaf 62129453998121)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4489645)) (leaf 58384669)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4309263)) (.fork (leaf 4538783) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 623) (leaf 57809787)) (leaf 4555235))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 1247918824308831417896466317432)) (leaf 44532435656719)) (.fork (.fork (leaf 120406926319643) (leaf 1242968575382764907675556167798)) (leaf 114912858317003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(incC true 22 44 7 (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 1109271653573446052925511303232)) (.fork (leaf 4325697) (leaf 4366867))) (.fork (.fork (leaf 476933612333) (leaf 4243797)) (leaf 45501833335))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 44025258081)) (.fork (leaf 1267728283084202655529647472768) (leaf 132507057823917))) (.fork (.fork (leaf 53205321) (leaf 762606125262424593148619816980)) (leaf 599)))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4473289)) (.fork (leaf 101716972740661) (leaf 53331750412305))) (.fork (.fork (leaf 136905372803241) (leaf 4309323)) (leaf 141304224555201))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 1178595087880760525202285363292)) (leaf 457066963705)) (.fork (.fork (leaf 44) (leaf 53286355050)) (leaf 4309293))))) (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 26941189365777)) (.fork (leaf 138004481728715) (leaf 138005018534011))) (.fork (.fork (leaf 137996964618299) (leaf 34638307647519)) (leaf 45631544647683))) (.fork (.fork (.fork (leaf 4489629) (leaf 1129071441200555326253214793800)) (.fork (leaf 139103053652125) (leaf 103916265447477))) (.fork (.fork (leaf 457201197817) (leaf 40266702889)) (leaf 118211393167559)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 470356140827)) (.fork (leaf 4432411) (leaf 4374849))) (.fork (.fork (leaf 107211712913411) (leaf 138004750229731)) (leaf 56628003282983))) (.fork (.fork (.fork (leaf 42145980485) (leaf 132506789404873)) (leaf 58384717)) (.fork (.fork (leaf 45636067449) (leaf 4555237)) (leaf 106115691372703))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(incC true 26 52 6 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 18144022437911)) (.fork (leaf 95117218521101) (leaf 4563499))) (.fork (.fork (leaf 25841275035655) (leaf 4538781)) (leaf 140202833862815))) (.fork (.fork (.fork (leaf 139105066770555) (leaf 4243813)) (.fork (leaf 114912858284177) (leaf 53332287348761))) (.fork (.fork (leaf 70927023349823) (leaf 4473337)) (leaf 132506789159081)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 65426781003799)) (.fork (leaf 140204713140347) (leaf 53762445))) (.fork (.fork (leaf 66527500754985) (leaf 56629748359175)) (leaf 4407799))) (.fork (.fork (.fork (leaf 4227393) (leaf 4456937)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4243741)) (leaf 4391281))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 4235779)) (.fork (leaf 85214097530891) (leaf 141304358904033))) (.fork (.fork (leaf 55220799) (leaf 1005271996146404661023355322390)) (leaf 121510330736837))) (.fork (.fork (.fork (leaf 54139323) (leaf 58384657)) (.fork (leaf 96217938911367) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 57730333745221)) (leaf 89620063739907)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 114912858316945)) (.fork (leaf 66527500755017) (leaf 4358455))) (.fork (.fork (leaf 136905775554777) (leaf 70927023743041)) (leaf 55056939))) (.fork (.fork (.fork (leaf 4325761) (leaf 99513654517813)) (leaf 4522397)) (.fork (.fork (leaf 122609976598687) (leaf 141304224686305)) (leaf 53332555735073))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(endC h 7 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4276563)) (.fork (leaf 47834326425623) (leaf 44535522664463))) (.fork (.fork (leaf 4571543) (leaf 116008879808643)) (leaf 4440573))) (.fork (.fork (.fork (leaf 54860307) (leaf 134702322573365)) (.fork (leaf 86322065793051) (leaf 54499815))) (.fork (.fork (leaf 123709622509781) (leaf 1109252612881106658073752371264)) (leaf 467402990357)))) (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 54729219)) (.fork (leaf 133605897822307) (leaf 693292363247137775041065943048))) (.fork (.fork (leaf 442301211343) (leaf 132506252353741)) (leaf 140200686117039))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 57252663)) (leaf 4506061)) (.fork (.fork (leaf 99516339658901) (leaf 438945358537)) (leaf 55433817))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 681)) (.fork (leaf 62127843385361) (leaf 4440501))) (.fork (.fork (leaf 95111044505613) (leaf 846815668756404478836625522758)) (leaf 4260177))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 734096635537178628)) (.fork (leaf 950815326183454880137596502080) (leaf 47832447000599))) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 57072417)) (leaf 970605442699177659059233914888)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 4571545)) (.fork (leaf 665) (leaf 141304224768237))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 931005867666333557035696324664)) (leaf 4571547))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 4538829)) (leaf 98416693764227)) (.fork (.fork (leaf 4489725) (leaf 53221707)) (leaf 96218744414255))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(monoC true 11 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 7 14 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 139103053717709)) (.fork (leaf 1228113899115946189564484649072) (leaf 133606435217507))) (.fork (.fork (leaf 140203773452463) (leaf 70926084087873)) (leaf 4456961))) (.fork (.fork (.fork (leaf 601) (leaf 58384765)) (.fork (leaf 4210967) (leaf 657))) (.fork (.fork (leaf 131403384971431) (leaf 688339999733990172990103502854)) (leaf 53331750412365)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4325687)) (.fork (leaf 4276533) (leaf 4465183))) (.fork (.fork (leaf 53565813) (leaf 121509793800333)) (leaf 55958169))) (.fork (.fork (.fork (leaf 4374829) (leaf 1242968575345848894931856703606)) (leaf 54430456635395)) (.fork (.fork (leaf 35737416622125) (leaf 4538849)) (leaf 4260225))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4424141)) (.fork (leaf 67623924883483) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 57056031) (leaf 1138976170883411369896697168012)) (leaf 110512261111943))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4342085)) (leaf 4301323)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 70926621139061)) (leaf 4522465)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 85216110813211)) (.fork (leaf 437603017411) (leaf 141303419248833))) (.fork (.fork (leaf 4473317) (leaf 67623924949019)) (leaf 139105067163771))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 133606166782051)) (leaf 85216110796811)) (.fork (.fork (leaf 99509359501333) (leaf 673482905652448238364382052364)) (leaf 4522419))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 127008828055651)) (.fork (leaf 123709085556881) (leaf 4342041))) (.fork (.fork (leaf 96214717030447) (leaf 124808731320451)) (leaf 53331750412361))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 56627600613383)) (.fork (leaf 69826572574767) (leaf 140200551833759))) (.fork (.fork (leaf 21441483431939) (leaf 70926084202577)) (leaf 18144022437905)))) (.fork (.fork (.fork (.fork (leaf 138005018271867) (leaf 46732801155093)) (.fork (leaf 30238247673863) (leaf 4268551))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4292929)) (leaf 138004616012003))) (.fork (.fork (.fork (leaf 4506097) (leaf 130306960662733)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 4522451) (leaf 1084509830141125496230477217846)) (leaf 1119161876109595754168954421316))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 1208304440598833875863278518376)) (.fork (leaf 105015642808479) (leaf 65427854876743))) (.fork (.fork (leaf 122) (leaf 62127843434569)) (leaf 4588001))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 139104127590573)) (.fork (leaf 132507192074449) (leaf 109410601984131))) (.fork (.fork (leaf 1183538385630951721292142985310) (leaf 35736342749209)) (leaf 25839664226311)))) (.fork (.fork (.fork (.fork (leaf 443912020691) (leaf 18143888236557)) (.fork (leaf 4506055) (leaf 137997098901595))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 124801482776643)) (leaf 861672762837928402911926845468))) (.fork (.fork (.fork (leaf 435992208065) (leaf 43354087511)) (leaf 124808194449539)) (.fork (.fork (leaf 136905775308983) (leaf 625)) (leaf 4506063))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 8 16 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473287) (leaf 117110136316053)) (.fork (leaf 110511187435657) (leaf 56875785))) (.fork (.fork (leaf 101716973740085) (leaf 48933972287513)) (leaf 1138976170883411369896697167948))) (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 451160662759)) (.fork (leaf 138004481663099) (leaf 16079760531812474907))) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 841863304062557166928214507588)) (leaf 671)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4440517)) (.fork (leaf 4506001) (leaf 57629541))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 4260151)) (leaf 96214716899343))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 5014111)) (leaf 132507192058031)) (.fork (.fork (leaf 4374789) (leaf 87421577420827)) (leaf 1064700371882249584611865968782))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 43085619283)) (.fork (leaf 119307280507029) (leaf 128107668906183))) (.fork (.fork (leaf 138003407790235) (leaf 42951385169)) (leaf 87421443301511))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4260119)) (leaf 53331750395977)) (.fork (.fork (leaf 99515801968661) (leaf 35738356146207)) (leaf 87421577486363)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 478410187567)) (.fork (leaf 635) (leaf 4292941))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 55974555)) (leaf 1049843277800734667185996464168))) (.fork (.fork (.fork (leaf 62129454063689) (leaf 140203907735759)) (leaf 66526426865737)) (.fork (.fork (leaf 4588017) (leaf 4292973)) (leaf 440690401997))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 172)) (.fork (leaf 4391271) (leaf 30239724216359))) (.fork (.fork (leaf 67624059232283) (leaf 4407687)) (leaf 1005271996146377638875499642902))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4587979)) (.fork (leaf 792339658304644129070137081888) (leaf 831958574674898568059785117712))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 990405230067978467210733617168)) (leaf 4210991)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 4342097)) (.fork (leaf 4424105) (leaf 643))) (.fork (.fork (leaf 139105067245789) (leaf 72019286777859)) (leaf 445254361817))) (.fork (.fork (.fork (leaf 4424173) (leaf 950815326183454880137596502112)) (leaf 57645927)) (.fork (.fork (leaf 53332689936415) (leaf 67626072694811)) (leaf 110510650499207))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 62128917192783)) (.fork (leaf 96218744217647) (leaf 53025075))) (.fork (.fork (leaf 49796268086) (leaf 945862961526514563876414799934)) (leaf 72022507970563))) (.fork (.fork (.fork (leaf 673) (leaf 732911281978507899821858521096)) (.fork (leaf 1010224360840251973481320841240) (leaf 4456849))) (.fork (.fork (leaf 575) (leaf 4522495)) (leaf 4456945)))) (.fork (.fork (.fork (.fork (leaf 119311441649815) (leaf 124802288148579)) (.fork (leaf 4391247) (leaf 135805726941411))) (.fork (.fork (leaf 54663675) (leaf 478275953455)) (leaf 64328209031237))) (.fork (.fork (.fork (leaf 4407727) (leaf 472235418401)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 822053844696854088489839919116)) (leaf 15976151900248694787))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 121510062301381)) (.fork (leaf 141303956250817) (leaf 1247920940039705221737177874552))) (.fork (.fork (leaf 48453926946) (leaf 1208304440340565946931072008296)) (leaf 4292939))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 1228113899115955198964373520496)) (.fork (leaf 24740152582149) (leaf 30239724199943))) (.fork (.fork (leaf 4276505) (leaf 85222151577731)) (leaf 4440493)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 713101823203226734181224775696)) (.fork (leaf 121506572230797) (leaf 120406926254107))) (.fork (.fork (leaf 4424177) (leaf 4391297)) (leaf 67624193450011))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 96210421866511)) (leaf 137997233119347)) (.fork (.fork (leaf 68727060930605) (leaf 4440571)) (leaf 812149115899509319876720771140))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 99513654485043)) (.fork (leaf 473577759523) (leaf 46173003905))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 123709622395033)) (leaf 67627683438675))) (.fork (.fork (.fork (leaf 455724622579) (leaf 24740957921293)) (leaf 4227353)) (.fork (.fork (leaf 4243795) (leaf 76424849481731)) (leaf 4301323)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 55990941)) (.fork (leaf 1228113899115955198964373258352) (leaf 51129505521691))) (.fork (.fork (leaf 4571573) (leaf 1238016210762704572061983604852)) (leaf 61029942616163))) (.fork (.fork (.fork (leaf 4587983) (leaf 4211027)) (leaf 56171187)) (.fork (.fork (leaf 4506093) (leaf 53331750395921)) (leaf 4538755))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 48185458718)) (.fork (leaf 114908697059465) (leaf 96211495673871))) (.fork (.fork (leaf 48934106603593) (leaf 4473299)) (leaf 443509318355))) (.fork (.fork (.fork (leaf 120409073868827) (leaf 112711552966797)) (.fork (leaf 80823433846787) (leaf 56515293))) (.fork (.fork (leaf 4358513) (leaf 78624276406403)) (leaf 123709890928845)))) (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4588013)) (.fork (leaf 59928820162629) (leaf 124806046703747))) (.fork (.fork (leaf 56122029) (leaf 56695539)) (leaf 4358529))) (.fork (.fork (.fork (leaf 53598585) (leaf 53188935)) (leaf 645)) (.fork (.fork (leaf 140204578660475) (leaf 118209782145159)) (leaf 4268551))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 62129722466349)) (.fork (leaf 56482521) (leaf 48934106112023))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 54155709)) (leaf 46843117578))) (.fork (.fork (.fork (leaf 4276485) (leaf 16512158879041937563)) (.fork (leaf 35736342732817) (leaf 585))) (.fork (.fork (leaf 4522423) (leaf 109411541508227)) (leaf 118209782210711)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 136903762043081)) (.fork (leaf 70926889525345) (leaf 54843921))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 673482904471784551806394269704)) (leaf 473443525411))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 55810695)) (leaf 140204578857083)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 454113813233)) (leaf 113811198828687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 4 (by decide)),(monoC true 22 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(monoC true 3 1 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 61029808365607)) (.fork (leaf 631) (leaf 70926084202601))) (.fork (.fork (leaf 139104664330421) (leaf 4342021)) (leaf 439079592649))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 1193447346517305449837751713954)) (.fork (leaf 72019286728707) (leaf 70926889590881))) (.fork (.fork (leaf 4489679) (leaf 58384753)) (leaf 136901614280857)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 96214716915759)) (.fork (leaf 55530505150469) (leaf 69827109511223))) (.fork (.fork (leaf 118208171532423) (leaf 100615985504407)) (leaf 4399639))) (.fork (.fork (.fork (leaf 54696447) (leaf 56335047)) (leaf 52229017165851)) (.fork (.fork (leaf 4571549) (leaf 4211019)) (leaf 122606218076311))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 57731139051561)) (.fork (leaf 16079734143533146123) (leaf 4473303))) (.fork (.fork (leaf 40132468775) (leaf 43433863553039)) (leaf 47833655336967))) (.fork (.fork (.fork (leaf 66528440393817) (leaf 138004481400955)) (.fork (leaf 4407759) (leaf 4473257))) (.fork (.fork (leaf 4440475) (leaf 56154801)) (leaf 16476099295160590435)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 62128917192721)) (.fork (leaf 100615985488007) (leaf 437468783299))) (.fork (.fork (leaf 72022507954179) (leaf 16084238292916330507)) (leaf 137996964552795))) (.fork (.fork (.fork (leaf 4309357) (leaf 4505987)) (leaf 4309253)) (.fork (.fork (leaf 439213826761) (leaf 4292993)) (leaf 1183547452611514839356069757022))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 1049843277800734667185996234792)) (.fork (leaf 1158785629363652716749034520660) (leaf 649))) (.fork (.fork (leaf 106115288719541) (leaf 69825498701903)) (leaf 693292364427837485998026178568))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 134702322065461)) (.fork (leaf 4309265) (leaf 123709085573321))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 55531042054213)) (leaf 96218475782191)))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 132505178579089)) (.fork (leaf 64327403610181) (leaf 119311441272983))) (.fork (.fork (leaf 4588021) (leaf 141303956283609)) (leaf 1188499817268446144018875940960))) (.fork (.fork (.fork (leaf 4292893) (leaf 141304224751857)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 14844279480323) (leaf 4243829)) (leaf 767577834835439091427274276886))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 96217938927759)) (.fork (leaf 100617059360903) (leaf 121510330736797))) (.fork (.fork (leaf 4571585) (leaf 96210421899279)) (leaf 4407719))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4505999)) (.fork (leaf 68726792233005) (leaf 55531042086981))) (.fork (.fork (leaf 57662313) (leaf 131403384938543)) (leaf 4260129)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4227345)) (.fork (leaf 4440461) (leaf 70927023824991))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4456951)) (leaf 30238650343447))) (.fork (.fork (.fork (leaf 57285435) (leaf 827006209981051255601953849358)) (leaf 40669405231)) (.fork (.fork (leaf 127007083520135) (leaf 130306155323469)) (leaf 4325657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 53002939)) (.fork (leaf 57416523) (leaf 55040553))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 119311039013063)) (leaf 955748349207967563039883952259))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 1138976170883411369896294056012)) (.fork (leaf 4309317) (leaf 980510172086854270676569718796))) (.fork (.fork (leaf 141304358985951) (leaf 65427989127267)) (leaf 473980461859)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 110512261177481)) (.fork (leaf 70926084153425) (leaf 4506057))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 648721082183211673325238550535)) (leaf 101717107974313))) (.fork (.fork (.fork (leaf 4325757) (leaf 476665144109)) (leaf 54876693)) (.fork (.fork (leaf 85218258542619) (leaf 123709085556937)) (leaf 4243821))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 68725987057741)) (.fork (leaf 53959077) (leaf 106115557138605))) (.fork (.fork (leaf 66526426882073) (leaf 4555249)) (leaf 53330676293649))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 4440469)) (leaf 141304358985975)) (.fork (.fork (leaf 1148880900271092482364478193744) (leaf 140204444672215)) (leaf 732911280207620468745741565960)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 16084264681195659291)) (.fork (leaf 68727329169461) (leaf 119311441666201))) (.fork (.fork (leaf 453979579121) (leaf 441898509007)) (leaf 1153833264669796396540917596242))) (.fork (.fork (.fork (leaf 124801751244899) (leaf 132506252353681)) (leaf 67627146567723)) (.fork (.fork (leaf 4432411) (leaf 445120127705)) (leaf 38655893521))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(monoC true 13 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112, 120, 72, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 55024167)) (.fork (leaf 58384693) (leaf 136904835915945))) (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 50467438656)) (leaf 107211175518211))) (.fork (.fork (.fork (leaf 125909316427875) (leaf 4440565)) (.fork (leaf 4391241) (leaf 70922862534689))) (.fork (.fork (leaf 141304224751841) (leaf 140203773255855)) (leaf 112707257376845)))) (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 4358465)) (.fork (leaf 48856629288) (leaf 4555261))) (.fork (.fork (leaf 141302345490653) (leaf 54712833)) (leaf 461765157637))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 141303419363537)) (leaf 53778831)) (.fork (.fork (leaf 61029808365639) (leaf 140202833862863)) (leaf 4506085))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 138001260044443)) (.fork (leaf 132505178595533) (leaf 134705544192197))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 475188568873)) (leaf 114912724066449))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 463107498759)) (.fork (leaf 141304358772929) (leaf 86322065875085))) (.fork (.fork (leaf 55528894341157) (leaf 911196409186092210183895384112)) (leaf 31339772813337)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 4276553)) (.fork (leaf 136905372803273) (leaf 58384705))) (.fork (.fork (leaf 120407060602907) (leaf 54368727)) (leaf 4596271))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 440556167885)) (leaf 44535388905541)) (.fork (.fork (leaf 58022805) (leaf 1178586625400023222798062420060)) (leaf 96218610196615))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 9 7 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4424117)) (.fork (leaf 121509793800269) (leaf 64328745918563))) (.fork (.fork (leaf 4571523) (leaf 26941189365801)) (leaf 4530727))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 4522489)) (.fork (leaf 134705007239381) (leaf 458677773053))) (.fork (.fork (leaf 58203051) (leaf 95110776004621)) (leaf 54122937)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 100615582834823)) (.fork (leaf 101716973494325) (leaf 99509896421429))) (.fork (.fork (leaf 31339772813353) (leaf 92919001391241)) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 58384681) (leaf 4456911)) (leaf 464718308107)) (.fork (.fork (leaf 66526426865689) (leaf 127008827564131)) (leaf 35737416605713))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 140202699579551)) (.fork (leaf 136901614297269) (leaf 812149115899509319876720754696))) (.fork (.fork (leaf 4407791) (leaf 140202699579599)) (leaf 4210999))) (.fork (.fork (.fork (leaf 4506029) (leaf 886434585716887172541300916262)) (leaf 99517413531813)) (.fork (.fork (leaf 48051224604) (leaf 443375084243)) (leaf 46440415236)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 140204578693311)) (.fork (leaf 123710025162959) (leaf 4489631))) (.fork (.fork (leaf 51407077454) (leaf 70925010280481)) (leaf 250))) (.fork (.fork (.fork (leaf 4456857) (leaf 59930430972003)) (leaf 123710025179351)) (.fork (.fork (leaf 53332555767837) (leaf 4424089)) (leaf 136905641074869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 140204578398331)) (.fork (leaf 56630687948871) (leaf 139104664461493))) (.fork (.fork (leaf 94018647187587) (leaf 911196409186092210184164016176)) (leaf 639))) (.fork (.fork (.fork (leaf 58384713) (leaf 466194883345)) (.fork (leaf 54532587) (leaf 7129))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 1148880900271092483464258715728)) (leaf 85218258313243)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 72022508003331)) (.fork (leaf 130) (leaf 140202699514015))) (.fork (.fork (leaf 4440533) (leaf 1158785629216065251710269030484)) (leaf 931005867666333555936184696888))) (.fork (.fork (.fork (leaf 56679153) (leaf 901291679798411096616602468428)) (leaf 68725718556749)) (.fork (.fork (leaf 53008689) (leaf 119311307448473)) (leaf 35736342700049))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 475322802985)) (.fork (leaf 122609976533143) (leaf 57219891))) (.fork (.fork (leaf 4506083) (leaf 118210990497927)) (leaf 96210556149799))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 136905775554793)) (.fork (leaf 124801482793059) (leaf 4506065))) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 70926621089889)) (leaf 67626341195803)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 1188499817268455153417690808416)) (.fork (leaf 1059748007188411278803332268172) (leaf 455321920243))) (.fork (.fork (leaf 123709085573265) (leaf 140204578824415)) (leaf 129207851311203))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 51132995575837)) (leaf 35736342749201)) (.fork (.fork (leaf 641) (leaf 105014032031887)) (leaf 55827081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(limitC h true)⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 66526963769417)) (.fork (leaf 76425118900227) (leaf 58384737))) (.fork (.fork (leaf 129207851573347) (leaf 138001528610971)) (leaf 120407194820635))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 136904298930389)) (.fork (leaf 615) (leaf 4473333))) (.fork (.fork (leaf 132506789404841) (leaf 134702859460661)) (leaf 139105067180253)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4243789)) (.fork (leaf 105015105871919) (leaf 29139004465157))) (.fork (.fork (leaf 67626206978075) (leaf 4391277)) (leaf 111610833232003))) (.fork (.fork (.fork (leaf 55450203) (leaf 66527500509225)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 56187573) (leaf 114912724066501)) (leaf 56351433))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4440451)) (.fork (leaf 861672762837928402911926845516) (leaf 113810124972175))) (.fork (.fork (leaf 85216110829595) (leaf 4424137)) (leaf 141303419347153))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 41743278143)) (leaf 54494462076)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1257824460501553204927940493436)) (leaf 72018749874179)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 106115288703145)) (.fork (leaf 57449295) (leaf 62129856897071))) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 99517816152117)) (leaf 4571537))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 58384719)) (leaf 138001394393243)) (.fork (.fork (leaf 464449839883) (leaf 127005338443943)) (leaf 132507191861423))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e0c7b1857e9f4338441ec8f211c1e2e0a7cfcc891f3b30047cdcd1f08b13e6646e876e9f2f23bc3774f9588ba1bba7c9cadf0ddd3e4610486ee9f1f30143774f8d8faa1bba7c5c3370ddd3e264dc86ee9f0f15dc3774f858e7e1bba7c1c29b0ddd3e0627086ee9eff011c3774f7d99a61bba7bdc8a50ddd3de617586ee9eef1bbc4b3824a9eeb1bbc295824a9ee71bbc045824a9ee31bbc621824a9edf1bbc40f824a9edb1bbc1c3824a9ed71bbc502824a9ed31bbc2e3824a9ecf1bbc091824a9ecb1bbc596824a9ec71bbc379824a9ec31bbc128824a9ebf1bbc251824a9ebb1bbc2cc8a009eb71bbc07c8a009eb31bbc6548a009eaf1bbc43a8a009eab1da440d4f53859a206a7a8c94b10353d3e288881a9e9b01bc40d4f4b9a06206a7a4ca0111a21bba7a3ca0108861bba7a2ca0115861bba7a1ca010d161bba7a0cb8514013cfe1528a009e7b01445004f3b99b6280279ccaa514013cde3348a009e6b313c5004f3390522802798ca1114013cbe2e88a009e5b04b45004f2b924e2802794ca0109261712793ca0116321712792ca010dbe1712791ca01047e1712790ca011866171278fca011016171278eca0106e2171278dca0113e6171278cca010b6a171278bca01021e171278aca01198a1712789ca0111221712788ca01080a1712787ca01151a1712786c6ef04d60482785c6ef096a0482784c6ef002a0482783c6ef1a920482782ca011416127a781ca010b96127a780ca01024e127a77fca01166a127a77ecc7710353bee090884f0ddd3be609083c10ddd3bde0908a3f0ddd3bd609085ff0ddd3bce26f881a9de3206c02283829ddf206c66883829ddb206c45083829dd7206c20883829dd3206c17483829dcf206c4b283829dcb206c29483829dc7127c0698a009dc3127c6438a009dbf127c42e8a009dbb127c1e68a009db71a040904ed983aa048276bcbdf02413b563d381209da70c240904ed193220482767c4bb02413b3600e81209d97353c0904ec98b5a0482763c121020e2ca2762c12119762ca2761c12107fa2ca2760c1210c7e2ca275fc121033a2ca275ec12117562ca275dc1210ed62ca275cc121059e2ca275bc121129a2ca275ac1210a262ca2759c12100e22ca2758c1211a0a2ca2757c1211426127a756c1210ba6127a755c121025e127a754c1211676127a753c90710353a9623a881a9d472bd440d4ea1893e1afc0904e9f893e087c0904e9d893e30640904e9b893e1fa40904e99826e127a74bcb47093d3a56384849e9d27005c24f4e919a96127a747c919093d3a36242849e9d172c1c24f4e89893e06540004e87893e2e840004e85893e1d8c0004e83893e0b0c0004e81893e25040004e7f893e141c0004e7d893e01a40004e7b893e33e40004e79893e23240004e77893e10fc0004e7599ae092a739c419049539c6048824a9cdf092c6b086ee9cdb092c49686ee9cd7092c59086ee9cd3092c37386ee9ccf092c12186ee9ccb092c61c86ee9cc7092c40886ee9cc3092c1bc86ee9cbf092c4fc86ee9cbb092c2dd86ee9cb7092c08c86ee9cb3092c66586ee9caf092c44c86ee9cab092c20686ee9ca7092c54a86ee9ca3092c33d85c49c9f092c0e785c49c9b092c5ec85c49c97155c1c14e49817a0e0a723cc6d0705391642383829c870eec1c14e4194720e0a71fc5c50bee092a71ec5c502a6092a71dc5c50e42092a71cc5350b8938de04b85c49c6b312c2e24e33904e1712718c38f0b8938be50685c49c5b17342e24e2b82521712714cb370b89389e37d85c49c4b1b6c2e24e2384721712710cc2f0b89387e40285c49c3b0db42e24e1b93de171270cc5c5175e280270bc5c50eda280270ac5c511b62802709c5c515962802708c5c50d2a2802707c5c503ee2802706c5c513522802705c5c50abe2802704c24b031e2ca2703c24b17362ca2702c24b0ebe2ca2701c24b057e2ca2700c5c5101200026ffc5c50b6600026fecd35070537ee5948473049537e65948af3049537de59486bb049537d6594821b049537ce0ef83829be32f941c14def8f5e0e0a6f6c311070537ae4cc83829bd315441c14de798ca0e0a6f2c8430705378e1d983829bc328bc1c14ddf8706023440d4ddd90420e0a6edc3830712206a6ecc383165e206a6ebc3830dea206a6eac38304a6206a6e9c383022a206a6e8c5910705373e2d38b289b9b040c5944dcb996a2ca26e4c8811651371e67d8b289b8b232c5944dc3965215540904dc1965202ec0904dbf965231a40904dbd96520edc0904dbb965228d40904db9965217cc0904db79652053c0904db596522d840904db396521c7c0904db1965209fc0904daf965213240904dad965200a40904dab965234a40904da9965223cc0904da79652118c0904da596522b940904da396521abc0904da19652190c0004d9f96522eb40004d9d8706108c40d4d9b83820e0a6cccbc90705365e17c83829b2b25ec1c14d938a760e0a6c8c001105a2ca26c7c001072e2ca26c6c1d90001362e5f080009b130c2c0004d87932a00026c2c01f0001360e000860f093d36060008b7b093d35fe0008739093d35f60008043093d35ee000889f093d35e60008a9b093d35de000865b093d35d60008bb9093d35ce000877f093d35c600082e7093d35be0008527093d35b60008089093d35ae0008c41093d) (ReplayFast.packedGroup 6 0x273c36089090eaa181c403823b1b5a39ec6608fd11f97339c1814ff98e5e3fe45b782211f953fe67fc823b0606400673d8e811fa13eee7dd900114020b242e25001a0021bbc31c824aa0031714424824a9f773eec80085c5077a092a800c6ef1502092a7ddca010ece17127facff51f7643e42cd82bd1fea40048768e0f17063c447918f75083a39648798fe90daa222428a87bf0bf623ec4e3817b1c260e427ddcfbb1e423dd41ec8e6508393eee5c18e151cd23eea7f4c7a91fd140068008f6b1eea2704730841ca0032e0c72f8e6913823db420e50f9a1f224443068e151cbe40041e784dd1f460f643e88f6921e943e65c18f211ec63dac87c90ed1382394c72e90f6a1f32444306832f0fa20f3c26e8fa2a1ef15fc1ec8f9b079e137287ad0ed13813fd67fa8e0f17053fd60eb8f111e46384c1c8817b138e23ec2fd87bf0a2a16bc7fa8488a1e70cbc1e784dd0b3613fc3ae8cab170635047b190f18c1a1f442bf50ef8552039c5758b67134e341c65e86d50f523fcc2f284890b5e14543df85fb11f6271c0bd8e13072143b668f88ea9f373e6c1014f9d9f3a0352875caf71f953f160788fc49f932e4c7e450e991ba2fd2873c0c718f5439642983c2a1c7290430150e182b62da286fc72b051943762698034a1b734cc48150d988e22bc286bc6b90431435660b87e4a1a70d244e550d18b0e03aa867cc9b10d543361ef8a6aa197187c0c050c989d60152863cce1116143162138aa8a18719b40e150c197961e5285fc2fd12fd42f629f80a4a17704cc5a150b98e06099a85bcd47122942d62408b00a16730843fb50b186b62782857c6c51f5d42b61138faea157307c7d750a98fde3eba853c3551f5d42964ec8faea14723743c550a191ba25b284fcfaf0aba206a84ecfaf018a206a77ecefd1f5d426e3938faea1330a247d7509789a23eba84ac0311f5d424e6988faea12323fc7d7508f88de3eba846caed1f5d422e35b8faea113085c7d7508787323eba842cfaf142a3ec2841cfaf02623ec2840cfaf167e3ec283fcfaf0e023ec283ecfaf04ca3ec283dcfaf095e3ec283ccfaf00223ec283bcfaf1a863ec283acfaf12263ec2839cfaf08fa3ec2838cfaf15fe3ec2837cfaf0d923ec2836cfaf136a206a835cfaf0ade206a834c8dd013d419e6288faea0cb20ac7d7506387263eba830c8dd1a6d417e46e8b90a0bb23743a9505b91ba13c282cc8dd00b1415e46e8637093d415649c8fb0a0a713dc7d8505199d23ec2827c8bd1f6141362188fb0a0973ec401b83829bfb37f47d850499f6224141c15047993a3ec2822c86d1f61410e1f08fb0a08329b47d8503f8c423ec281ec1831f6140ee5c68fb0a0731d3c7d85037855e3ec281ac4ed1f6140ce7d789171f6140c67d784831f6140be5818fb0a05b3ec43668faea0573ec41ae8faea0533ec44f18faea04f3ebc2d08fb0a04b3ec407f8faea0473ec46578faea0433ec443d8faea03f3ec41f98faea03b3ec467a8faea0373ec41a78382a0333ec44e883829ba337447d850179f620dac7d750158b623ec2809c10b1f61404665f8fb0a01f222c7d8500d88023ec2805ca891f61402646e8274a00f326c435811aa00b21a43598725134e0c745b381b915d62e7c2c18098a00729947098390a0033e6c68f832f11d6080c72b8e5f1f493ffe7d78aaf09a22c6c4268ffd801e3fee24c868c9f3f3e7c7cd8d1f00821cdc1e783d9065e080c4758fa69ff33f2c7e286c115ee328c078875519ce3eb27fbcf231fee222436a8ff31e4e1d742cd8ff91f36347c7cf8f271e2a0cbc1018fe311d610747d385af07b2122439b8357031a075c7fa4ff9879e137470883d89fef383c5c14ff5907a3f9a7f9cf150f523fa27f8c34913963c047828b5c9fdf3e6c68f8203079e13742cd875d1fd61b545438cbd185610747f68f6d127a270465588eb1a821f443064fed9e2e264c0a28fe69fd71ea478b8fe9944a3f9e70584e49fcb35c46bb8d7b1afa254a7f1cf9b1a3e398472c832f040623ac7d24fe19f8a36dc6d98dab1fc236cc6d58fd706de3ac475a8fdf100d3f866608eb31d760dbc403890901e13f7e7e8890906063f766518fdb8eaa339a7ecc7eb00763f327ebcfc508ee03c44e789090eaa201c6738ebd1fab0c0c7e84fd398421fdc1b94fd198b63f446b58d6d1762191c05585dc9fa33e645a48139143a02ac5d88d730c8d3ece7cd8d1f065e080c4758faa9f9f3f2c7e28fcf0d82328c3aa8af701e23eb4673830301563ecc3238da31d6a0dba7d9c8710d82328c3aa80f115ee3eca7e7cfc51f962bdc36080f11b4e36bc7e6c36f1d62201a7e5c8711f8b0acc7e4cab10606316c7e38fc91ada35cc7e24fc99f920e7c4c38ab1085a0c0c66080ab1cfe191a7e4c1390bba2d247cc8d6b176239dc73c8647198220dc21689869f8f35bc6ba8fc59a1a3e645d88fc3943a2d227e0c3cf09ba166a7dfc2d7141d3ef66b88d7712a608ea7ddc3d91ee210727dcc8071b460dba7dbcd711aee34347cc8bb100f22d2450e8fb58a8a191a7d9c8071f5a3af46738647060602aa7d7cc551f5d3ec64188faf935615827d6cfad1b4636b41b78eb319813eb64038eb11d760dbc6d28cc09f573d847b48fa98afe394c4e04fa79caa39747d2c57f1ebe27027d1cfa31e423d845c18e570afd3e8e1ec8e151caa)) (q (ReplayFast.packedGroup 6 0x462e8838920a31337dc6fa851b141d461e6869019227e27c48a190bb0d86460a8bacea51e1a3c1c8ba51838e8a256a8c0c6ed035e021c6f2888d23023c3c686913b1bc6379c6f0865f114e460c5228a0f14c2123c77e913d0f9e205c6b385a5001e35548c38de714c216e440651878132203458988030ef20c8421d82ef04b6038c3c69184a30325c46f38de1230146162ca84e312dd460e6f38de114c211a4247518194c24514247517fa18e1b743c689a0a2fb138c8b2517b9c1613928bcc499173145de317818aa25b3a948965175912e1d648878240a2e741ac12351719cc636f45238c810f9201fc0d385b70dc62cf44bc874901ce2bac5b389a71a0e3fbc11d4ff59b7a36d48b690ef083a3fd415480e715d62d9c4d38d07150e30ac7358dbd22da43bc20e8f751706399c7b883d91cb63d942bf8e631eda270487687d10c1a3504655893d132605147f38e6b1cce398c72d8dbd1b7236a47888f131e2a2e0c1ec91670a2a1efc2fd88fb138e05ec1c88fb717a613cc0c387eb06de3ae420e90ef0eba43cc8b8859a9feb3b0c660516da2da166c15e875d1fe945b67338e631cb62444306916d1cd6398c72d917121e545b61ec8f611ed245b28b8d0ed09ba27041e78f5f1f3615fa7ecc58f1b6236a469c8fd8a2df3d9c7b7916d8afe270487687d0a2d72cf437185b7034e01fc3e483c51faf36d46d88da91fad45a67368530a2cf222436a8b53132624f46558d410c1a459c4e090ed21e61f443d4857f0bca3d9424485af0839375e5a78dd70745459e7af8f6d0afe10747cd85af079e122426e85e50b361d743d45165893a047c0418e35017d458e8368f171e2a123449083f7196629f439d90571d363a7c779515f8f9201fc0d385b70dc62cf44bc8d711e2a0e443a480e715d62d9c7338f1307b239ac7888b8320da3c3c72d8df91bea36f4819908120ea41f485390ab215e3cbc2bf916109360fdc07486a322be438c8b18f9b079e13742cd875d0f52179424489a71a0e40647b68f87083a32f487785af0daa1e4c5e3851516a617545f88993092a06e449e89f5202a32ac5478d410a3e183442f87d101c61a94207869b205e41048228a0f091e1bac87e86d8a2c72ff40ff90bd01ca29a28afce6b1e222e0c7338f1307b2396c855857f1f360f3c26e859b0eba1ea42f28489215e429c83e907520661b8c59e89791ae23c541c8874901ce2bac5b389a71a0e398c6fc8df51b7a40648af8e671e260f647358f1117061b8c59e89791ae23c541c8874901ce2bac5b389a71a0e2a1c6158273016201941f6847b16f2396c855857f136e42bc853907d20ea40cc6fc8df5203243b456d87d1081e18345278d4101c632ac49e899316a61b5444485150f7e2fc42fd81b911f640544e3902f02f640ec3c9861d1fbd457e4e08f6d083a32f487785af0daa1e4c28a8b530baa2fc44c9892b037224f480a8cab1a82183442f87d101c61a94207902f2076187412d51619cce3c4c1ec8e6b1e222e0c3e4807f034e16dc3718b3d12f235c478a83910e92039c5758b67134e341c5438c2b04e602c403283ed08f62de472d90ab0afe26dc79790af214e41f4819906d1cc637e46fa8dbd203245847358f111706399c78983d91cb642ac2bf8f9b079e13742cd875d0f5217942448f2f215e429c83e90330f9201fc0d385b70dc62cf44bc8d711e2a0e443a480e715d62d9c4d38d0720da37e46fa9019197a43bc2d786d50f2614545a985d517e2264c24a81b9127a27d480a8cab151e350428f860d10be1a6c3e880e30d4a103c817904522bd458620e8f6d138243b456d87d1081e18345278d4101c632ac49e899316a61b5444485150f7e2fc42fd81b911f640544e3902f02f641143c985d5092a27d4547851f0d36457e375848e9fbf1754495825a9faf3f5c1b78eb11d663ad44038fdf19813f5e7e28fd71212330475d8806a2bb0184530515ba19a07f40b48a6105de3d2c3ff8060a2b31bac747837ea2af07cc6e5831ea2ab40648618095201240540dc5153891e1f3c37551519a2a123a8a1c48f17a21f3c8a1514f9f96330289ed091227a3784247514da0da3d4c7528ef2a297430477e8d5b095632cc1b0873b0012444a8a4ce770c8d451e3aa89cf06dd451652283010f9e3a948368469112e44e41235143a0da2c941239097005a27c489f8098a20344046b35141a1a20e345cf9065036944fe8068d9920321b74804513da03240c48489089091e096c60d8776a277366480c879b130a02644f886dd201a402289cc4a12252090289bd121173144d607484c3093544ce25281a5176544c68708be30ffe33b27e3d09716493ed66bc8fb51f8d3eb623b88b909e61d5465189cf12123eb288dd0c1223544be3e78b24a25b225c120512b9cfa3a0c7e8512998460982893cea50816448c8878c34a24b411c07151239d4a3d542ec840b14e5448624c8d66a23f3a947818eff186a443c5ca511d94aa329288dc1f5162544660c5862f0ee5445e1388b511966255434b51158986159a889cb130d523bca888cc230949443e6528a551ab5443636786fea217225c539510987f2441e52a829ea20b25545d98cb318462d44252827120f6200a881c8832203126400750ff895618bc00450fd9ace12646aa4fdd9b4636944038cc112123f7287dcca30ea93e8e0b184771f8a) (q (ReplayFast.packedGroup 6 0xd8465b51a5a1da1d748d1c7d10b3618344885185927a264a8c4c59b0eb9453684f8b7ea2bb2dfc219861314aa1d6a7e3d06b1f8d460e26183b4a277069c03f87c8a333069c03f8bf6a2c342f48b0519f997a341a8b0c54113023ec40c88fae9f6735441d490f983ae43e41ab8f9f80823e7c7d983cea28723ec4e3519591f614548c9c7bf0bf545467f48b11009d44961a180989f3b13747ce80e2a213308c53b51658d9e234a8a9ccd5210a22a2889c9f5151d45062db81a700fd463e26181daa2ab3d947ba857f1f832e0c7cd8fc10eb93abe7578f051e163d6c12a513d828a30aa8c5c9ad02261dd4689513f944a1b5287cc2bd031a43e42cd518d83b6130c246518785323bca8c8c09d19fa46444ba515b9e8a12e28bad0e10bc13fe605084ad101e331c16d88e10aca3fe28d0cd0d176146067908fbb170545ee0dc809917e2160c8b8cb6715d5459e86a8a1918ae1fe27facdb1100e3fd43c985d5092a27d4547851f03f239ac7338e631cb637ec6fa8dbd1b7236a475c8ec51e0e3c247858f0d1eca3db47b88f7506de191c2bf89c107b22e0c7e287eb106e43b48b38909030e1f4428a84f30c1a1efc5e98d410bf63edc65588fb127a264c5a991711d1244ac1818ce70eaa273c01d8c81047545c61c891710076273c3aa8fc919ce0c0c3ce8fd11cf6343480c823b078a1f2434d807f034e16dc371892b167a25e45e3874901ce0d0c5758d2f16ce28f44d38bf11a0e2a1c6158b1104e60514058806507da03ec23d8b79149e26dc56d808712c606bc32c8ccf164e45ec70b906d230246846c98ddd1bbe45d432c8d0d203237d46fd8d931bba377c5938a99035e258c043915b0cb2343480c8df51bf6364c6ee8ddf216641b408f81af12c6021c8c38d0d1b2642cc866918d01020bbc53381f2a31b43346c990b3013207cc8c690c11dfa364c80c913f0dba27c48049093202e40540dc90af23161b7486684e322fe31bc177883f12ba013a8c5c0e30876064c401918b082d46364b8844f2319461e8c390e11bbe34346c990b320da40648638ae9227a45548c785a501e62e6431584330e1e0e94679831f2012013c5ea901513e206e40e490af173e450289ed0c71a1a406489e91130b4a359c441915321761b0c3bb9027208a410c80480e313e2430c43e81c919f9461e04c91871bbe41b470b81af010e40648aa91650b4a1d041799109201212440dc90af0cc2027483290dd08d21ac44f8848f224a34528b2d0c11dfa377c0d78087203235540798b990c5644fc36e870f13e24024849902d204e200c8b290e119e610cc86e846922a14596873843b009e038c271883f22c9461e4b8913d2326461a8adca611c8a25c489e8cff21823bf46c990191bf637dc8aa915b0b4a1d048849009232a18ac4398ca507ee32cc2b38921162617a4514832104b600f413c8a6702ca0bba8adccff21823bf48598d5501e6200c31590e7219a375c0f98cd914ce026434e82eea2eb283c8ba919b091e456c6868a0f23361c3c1d28d0d1b2642cc80c9155063e40243cf910913e218548ce9142a2b71f3c8aa915b196624c48b0919f0c5603cc2d282f3013a4374234802d1a5a298404c80e319fe114c0a68dd6a2b7364c8aa9019194a0a7c3159109232a40228baca0f1a1a364c85990191bee37d44b88e4514c2465c8ba848f08d234346c990b30cee1e7c02789f12286126c6b383f70b4a159c5cc915b03e642c453382ef12ba46628bac771063e409c2439008a3433dd47358b831cc6396c6de8e671ee20f648b3851517e23d942bf8f6d138243b43e8860d1a8232ac49e899316a6269c6838a87162230ac13980b100ca03ec1f6847b149e2de44db8adb028a021c0d78659199e047c8bd8f0f23022c9c3768d0d203237ec6fa888d148a468468690191e1a3c1c6fd8df51ea63a948ba8d99227637747228a61112e44b46ad8cb3194a455453951759d4a3d4c6868f0d1e0e29148ba8d0d20321e6c1808099091e1b0c8c15175a2ea298467f915d194a274c6598c231ab624843088241219a102c327804f013233646eb90e71466283c77e913d229a1aa436c515d9d4a3d4c3ac82b7219a102c32788e321860254027809905de06e466c878d0e321eea8d0c9711b3244ec6ee8ddf1c8a29848d08a611a1a36646ad800f04c232cc2d28c2312ea359c53b9187013216e45308ae920da385c80c915d14522d5c8af809d218631240dc9015201146868d089311ace000c65985a506c222ac4ba8d55158a24bc40685b90ef227dc04c82ef009e44fc36e8ba50f1a27c48c48efd218244f45898803064210ec12d80e3007a46128c4d06d1c2e37dc6fa8a0f231224d47df9031208240d4071825b0d62429c457809d18e60c6c3c290a2a313283c8368e171bee37d48c4877121ce17c481880e30d62429c08e809d0326428a8d0cd0d2276461c04c85b91019467e85990cd03e60c7c533867705de2b44027519d8d9e09328cdd019217640f4716cd151c5a1dda8ccc7ff02c9465e85d86c3207a1dda8cacd93216643340f9831f14ce0bbc568869d009e02645ea849113e206e485790650cc1464e8909112a213405c80a81b9215e19828a0d141221233f28c8ca5507f1463e863906d1c2e34346b3888305e602748b08e8f1d32250a889d0c11dfa0a445be8d5520c2444a8c6ca6705dd) (ReplayFast.packedGroup 6 0x1dec3265297a07a466c16b864d0ef62a2a94ad0bd0f2d4a169428bd2a2772a9c2ad52779b6249da949cfeb1c1e4a4a7eccb3d0dc63f642db913b148d4a4e7088fc0a5233a247f283911cf636c46da8df51bee3fbc7eb8d0702c6269c4d68b671a262bac3ba80e702261d2461b897904c649dc17b848f141e40f47df528f934e2d9a946cdd105b93e767ce83d8a2e332f43a48d0701ce269c8b8528b9eda35dc6bf8391047645ac4bc874901ce2bac5b389a71a0e32f46de841ca513432c7808f03078d47267948f251cb6398c7338e6b23620f648e48b82a50f185c8138864a4c742ec931510b9e9e442a942c4f319813fce3d485e50912042416881f1077e00bc3ef8b8914ca271c1c888fb1fe64a0e2fd86d50f7e222428a4fab827217745a48bb11ad63e627f4d0f31f8243d27f3ce891e2e3f947f38391091205ec4e388fb0bf61efc28a88890b5e1b5420e8fe91c1e3dd27d3cfa71f554a064c68516a4ff1d2417b527d8eea344c4d6527b9c2e42ec80c8d150352322c5aa8923201240b458a4fe38c1a380c7038e591cc23f8c8d8885f0702038c828824ea28345043e45279a18e33f47488764a4ef3a146608e811cf63f441818ce70eaa2cf437185b7034e01fc5fb8da902c63f328dac57f13822b6c8da4fcd88ee328c4e789091f9938b685d8dd11c5949d636090eb1f8a3f32939d0bb1ba20a8c82282dca4e341b4412809ca4df390c263813c9fb73bf48608b129fbb39f48b5823a9fdb3a247f28fed072230ac27483ff10d2235435980c30e493e9677e90c118593e6e7318e5b065e3e6c8768fa49fdf3c947358b831e52399c1ec8e631cb636f47f7857f1ebe3d9420e89c1197a43b436a90f31fd53eb67628ec31d823ae423b8fad1fba2f4c1b78fb5139e3f6c660526d810640a45694fa99eda3d941978f9b21da3ea2935c62f095549a66ca8839158d473e8e780e8a4cf42cc76f8edd101a49968808b24a4c72abc7e3526180ee2c3c3d5525f8b7e41f461d525da1762abc9275251a1824124928525b9362178292cca5d104605ca92bc00906c2062c92ad0e11e9e0d9405a8ceca4a743847a7836518c633b2928cb4b207e1dc2927d06b164a44047e9524da482440c7e95129894a44a47e9524ba16637943a581f2a3a319648e85249978e283a923c32f10bd49161088ad91879490e77e880303422c4a920ceff1e020b1a91fc3f71ab23caa91ed0b514c548ee0fc8c80a473430477e8b12a32b12645915003883a3ecc16881f1077e00bc3ef8b892006271c7fb91949f833d7c7b48f6b0afe3f041ec51af9ae235b48d752378a2e26342015179a2f22c8a91ac4c3086947e60fa920aa3fb430477e8cf323f247f2919d0c11dfa1a4c05a83650db233b4918d177001148be30390eb100d48b618d922b9ff635528e6ce0b239947ee8608efd0d0617648fd5229a302394c87951559d763af40fa920b091a35541fb85a514fa359c82b87cf1f8d3dc63bd83849eeb3dd45c18f710eba45542cd51998b6e4664247520da17a4832913c4c301d145567b69154a44b41945cf884ca2ab45547298e5513820f6487691a589ba0cbc1e75155a34a45528f3ce0b0f5228948f384e4a447414c6b152218c1a15c43e88adb1f51487e86482caa43b29ec63951db9f1e1eaa8f1ce111c16478a908cf6f2422476a90dc9a702ad48661548bc705ee45ac3a48e7d0721485e1b287aaa42b439c2c4899aa4272d4c36a516fa2de1832908c3cf138243b419751f59ece47d48ed520b9dfa482a907cf451e921eaa906caa714d1482e8608b12a3df3bfc7808942a2bb02048ae51819f56166c27f875d195646045c191ef07b13f9e78b90f91fcd48268688d62a40f350407d52058d9e095a8aed06b0ffe1c8c8ae8060a4073fcc36a5201a1c626ca8ffc7bf147a0bba8c4d189170547f66798696a3f71a5c8fcd133100547de071857f1f36217a8fac57f1f360f3a8f9c97d210d47c67f586d4a3df35047b591ed8c1a27048f5cadb0ae13eae352832f079e244426e860d07b215c43e88adb1f5547362f290f90f5213947888f13239947a63158ef1031139468688e509f3f3e7c3f84fb39f660da287cd0f91079457689b837ea38f43cc3d485e51bbe0cbc1e786d5123e3fa48e3804f1e2632ac1ec8d4109ba18344ed87d114c215fc549846917c6427c2ec90ab22b946c635291b0a387470c5bc51e7a38e3c4c8f2ccab1a820f628e3cb531fd2264c78891c6a3c73c547918f2709ca2e0c1ec81451a82264c655893ca397472c67e51e1823a000c317892ea3bf0e448eec74912f1476e7b98f772399476624c8740a3af425c4268b2523ab2b148e9c62f0005474671d8e3f1bb9473e261851ca39b0f645c184dd2311472e2d4919d1879472649e860d1a8232aa8e3c93d170547165758582a38727048e0cadb136d39467268e51000946fe08291bd834a12828ddd0cf1d5d46e62eb87c5055946de24c8882a34b397470a8f651eda3dd42bf89c1234a2e0a8dac9b719562de457e4fa78d4a15c43e88adb1f4d46ce30691b18ae21f4456d8fa4a35f43244a45191989246428d1c49918cd418674d9060a1e743cc1ec8f61234646027d0d0f307b23e847b091a38eba468c2bf51ad93b629828d5c3c5121145567b8915507b146a634785faa32341b48578ae92321449647d9124a34f)))) (q (q (ReplayFast.packedGroup 6 0x446e77e911aa5a337843619272a59f424c8fc51f5a42247d28b8d1710a314b3696692cf0dde143409052cfa59e092c18a86eea59f2ca46958120a59b4b349678b2911ee0482967c24b0f721bba966c6ef128e0482965d0c70d42336405f52c99dfa424c8f152c7a1c210ca962d0dd1a294b0e8658c9917820a543f652c19ba2410c68a52bfa1663c0c77f8857224d4af60dc8bf116cd4aee31787caa573133c82d52b7a16e203400784ab093218bc346877318e63b5456652b5a1a230c42f58d62a567430403d83230ee1443e88791e8a563437451d4fbfa0ca3efa7e6cfb50eaa3a247e683c504753f5e7448e7d1fae0f1411d52afa17a29a2956c8971d4a3f4a949d0bd0c393fd6859854b075a20327f3cd551dfa10ec8f1512fa0d642ec180912ea1df3d3c5ca516d9aaa49d624c89c89ff32dac6f192509f5328648f451cd861e0ec48d851498cca2d9c4a789a6a343415c2618a7c9ae7432c0b24fab906e0e7c2ee8fab1ae635b48d04faba2923eaa91dc9f5151e147c91d4fb385a23ecc0848489239a0f3c7d485e51ff21ea293ed27d0476098c61b81130eea344c4d6860724e93dd67ba916d21dd3e6e7ba8f9b079e4734761c4890b5d3dd67ba8ec31b7a10727e1cf751d853f867058fe11e2210dc0588fc30e2613927f0ce0f1fc2230c5c14fe198be3f827bacf75019621640fc851f151e27d424a85d50f263f9c11d51dd91aa400e0618e698e4a3fce359916b90d235ee6bd853924fa45aa7bacacf12b2224c1ba8d5d072a06fc7ba8ff31cd2400a7fcce6908393dd67f98e0f1ee93f8625e8fc390023f0c0cf88d501861c94359886922d639ec6bd853904c630dc08987751a2626b40b18fe09f87067c46a80c30e4a1acc4348d7b0a72098c61b81130eea344c4d68ec5083a067c46a80c30e4a1acc434805312f23f0c7fc83dd042a0a1c63a8641088d3fe666f8ff8a2d708ec6bd853904c630dc08987751a2626b430392749af7014c4bc84e91f853ef67de89790e923a1c6bd83909f7b3ef473c916a9f7b3a1411d4fc39f863ef46b88d0d22d53f0e7ee83909f4f24447d3860ca4eb36c46d492749f973f2c8ee8fc29f973a0c7e583909f873f0c73b916a9f873a0411d4f999f863e626c0cd7d030e163c23b83c51f7935f66be8d7b9ae235dc6bd85189f9735c46bb80789fdb3fb47e58d811ada3fba7f6cd7922e233027f7cd0d1fa13f767448fdca2e345c47f7812117da127a7f7cfef16522b9c0904fef8002303424f5171a2e23fbc00087db093d3fbe5948467024145c609081e9093d3ede3eb833115224a166f090bb1ba2306c81b87769afb35ec6be92851f6d3ef66bd8d7d1f79486686e83f514f628ea8f3d0e506f93ed689583031d0e3a0c45c8ce717a63ed46604fcf9cfa3eac7e78e890c0e08ea876d0dd18e1478e8608802a3633a247ee897900a621a435987250186235475c8dbd083a0ffc61591b11c1e478c30690ed0fa2396c2bf51b19cc62702885cf031dfe442a8c0cf031e02472686587309f7f43447828eff032642a454f52779d463ae475a8eb320d642cc77b928324ee15d46908b1b1252356c1fb8cb314fa1e0439d90571de63c8c7938f7d1ef149de2f49264a50729143e79264a39b384470791cc9d873b0c6da92831981499685d906b2166499458d4fd99cf63a047e883031d0a33046738edf1fb249dc313848f1f8e27c2732d0b3001e2e6440683ad00c139a67348e651cc239647f452ab9cd642cc7d081f3063e1b7480c92ab1f7e40646b88df51bf63f5c6ee81630cb226b46898775022630dc131853923923f5c0b189ad1a261dd40898c3704c6398c73390191bea37ec6ee86592302396c8d8860d23ce1b546b88d6f22d625e402988690d661c9490c8cc11d0e3b0c1c891710839472611d8e8923923fbc1c88fed1a0e10744d38ff516ce25e457592929feb2cf437185b7034e01fc3e48a471a723a147608db51fea3302955cdf51bf637742968bbd07a2300c5338ba709f246bc3d24fa1a032342464589691bea37ec6ee529381ce1d227f5d0bd17993efe6b88d6f24ea39e473d8e7d198208ec1c88607135a344c3ba8113186e098c29c84e910d21acc39292198186235436e90191ae237d46fb8dfb1cb6398c7338ddd0a5a25a41768783177a19641e88c8b0ae60cc4601918123622e9c32484410f66051c25884f91fe6183480481bf23ce409c80a83950daa35741ba889312b22b3c0659283083a0ffc65e8b111a0e269c18e8b6703722bac0739219141e3efc33b90e7009e1c1c365867d235e45fc2718cd913353eb6873899a9f8b3f141b750eb9d3a3a7c3d54fb9a16e0c6a94fce17203240a494f4fa3a09205746f182d69fab439434f8e2911c93b160b184770b1e061c7628fd51cf608ec7628ec31d823ae43038fa321d63ee27eacfad1fa94a0e7608db11fea0a4c4034fe79d123f941c88fe702f6396473089c725063fac9498e0f138243b47088fa0a5074a0c47d527d9cf6098c61b8fd7022649f40b152a99dbe3b7414190990dd53abe8678b311d5d4a9e7528f4f112e090421992a5a2120982951cdbf0589484672b8e551ca6484292dccd924b54a864d2907b18e53fce7098ff2a4f3339c3ce5271976e49c44ba8a55104a0fe493c529f962a409c12c90090d4e0eaa94ecc8b12d2377294dc0af2533) (q (ReplayFast.packedGroup 6 0x293a923d24701c552e64a78664a96f25c404c8d7b1a5e160aa5ac9711a5e039a8b5d16b08da25c28e2c099238a35ea7cfcb8314c23e7c3ae5185a30a2e0aa59cb8300ca02c2a58c04f0bca247aa57c04f16a62c426eec98d0f063772804c98d0bce4022a56c98d1a7952ae4c68a82a953263429b54a7931a23f2a52c98d1a01528e4c68a90a05f1dec259902ea9431dec0a39008a93f1dec409549d8ef6233aa4dc77b013552663bd8428a92f1dec19d4f79834a2a747bc4f2b834a1bf479551f3834a47ca779c1a50c223bcaa4ac1a510f1524e0d28d64a92306943f0548f8c5e097c795548d8c5e05bc7794d7f8c5e31646bf50578c5e279c82b548b8c5e0502a44c62f0f79521e3178d5ea90b18bc58454838c5e132aa40c62f009551fe3178438a8fb18bc4ab547b8c5e1632a3cc62f0b2551de24c84a91e55421e24c80a3210d51d624c88351afd51ce24c810120ad51c624c8454a8df126418c546d89322c12a35c499140d51a624c802aa8cf12641a05465893203baa31c10d03663772a30c10d07564022a2fc10d198551760868894a8b731e4382902ea8b331e45de8ddca8af31e4343545598f20c1aa29cc7919c5514663c888ea89f31e4204544d8df20bec843544b8df229447794ec98df21b4c76454498df208bc82b54478df2084aa22c6f918294b6e261802325b5510e26187811ef14dd6261843526e9510626189ed1d9150fe2618a1b1afd50f626186a2a877130c137543989860872a1bc4c3024950d62618c24a867130c47a543189861912a17c4c30cad50b62618580a857218c646542990c611e2a13c863174d50964318532a847218c35a542190c627eaa0fc8630cdd5076431871aa8371e1c009902ea5471e1c5d192a2a8331e1c5aa9008a82f1e1c6a254158f0e280aa09c78706f550463c388bea81f1e1c626540d93e20d341f3540b93e2163c313540993e2328c7e452799982223427981ca9f57330444692791f55501e52a8bbb1ef1501652a800d1e55500e52a8c53210d500652a873b1de54ffe52a83671d914ff652a887f20ad4fee52a8aaca7f329542e453f794aa08c29faca5511554bc66b492f0a09706dc82553f39266412a99cc41b26714fc63769338a7df09a481753ed881e40ba9f5c2ed1bb94fa632c8ddca7cf065c95153e58efa4a8a97cc52525f14f8e5139008a7c31c5480453df810e40229eec5ed25b54f6e5ad92daa7b306c47bc53d7882a3de29eac65d1ef14f4e59c8f2aa7a320bc84353cf8a7a421a9e6cb7d1de54f2e27e9374a79333bc9ba53c780c64dd29e2c2351d914f0e6148ec8a78302a46bf53bf8ff6415a9decafd19554eee6788992a77309cc61553b795d6039a9dac5d509294ece59e86e2a763058c23b53af8b1e061a8fcd1c102da08a27ccc6751f3149ee5e98f998a8a3e627f4ce631cd6399c72d8fe89ccb4384732524da18e493294fd29f24f5457685d915ca3f7436c8fd5127a166449a960d0bb2581487685b921ca2ff0a548bf511fa166447a95ad051256948b685b908520fa48b48fc5259a16e4962934d0b324d1455e8599156a4df43849375225a16e4892911d0d12445434e8698a52a75b434c39e53aba1a200129d4d0d50b454e9e86a89e4a74b438467653a3a1c224ea9d0d0e111814e7e87084faa73b436c03e539ba1b611329ccd0cb078d4e5e8658608a72b432c5245393a1962dc29c8d0b719254e3e86a835ea71b4354658538ba1ba17e29c4d0b30dc14e1e8598c34a70b42cc4065383a1662c6a9c0cddf17514dfe86e884aa6fb433468d537ba1ce02e29bcd0d506194dde85e817ea6eb370455a5373a1662b1a9b8d0d300494dbe85e8b8aa6db42f4155536ba17a1d329b4d0b714b94d9e872869e9c9b393415c5365a1a219829b1d09d04e14d8687289fca6bf434454f535da1a206d29add0d1082d4d6686d88dea6af436c5665355a16e156a9a9d0b701814d4686d8696a69f436c688534da1a613129a5d0d302954d26869827aa68f431c2845345a18e33f29a1d0c7058d4d06863806aa67f42dc426533da18e1d926bfcd7f0bb54cee8728d18a67338644b753379dc603f299ad0bd03894cce8738552a663439440a532fa1ca0472996d0d50ff14cae85b8172a653436c1455327a1b61ca2992d0d1049d4c8e8728450a643431c05f531fa18e156298ed0c718dd4c6e8638316a63340cc57d5317a196165a98ad0e102794c4e870870ca623439c281530fa1ce2e72986d0db12014c2e86d8032a61343341bb5307a1660c7a982d0cd0dc94c0e86387baa603431c4d052ffa1c2287a97ece1716294bee8598bf2a5f335fc55b52f7a1661a4297ad0b30f814bce85981f2a5e339bc52d52efa19a2c7a976d0cb01ed4bae86587eca5d3432c1a952e7a196275a972ce3b133d4b8e836809ca5c3431c4a152dfa1c2018296ed0b304814b6e7378d24a567412495952d99e0e435c5e752359b8219ac849856303ea47e455a92350919478e77e91e2a5af3c2486c89cc9f4743047d152d59bd638b2951cdfd25453f8e8688fe2a51b42ec946520ba126482a8f7d0c723dd49068639240a4874304921519b9bd6466a7e3d0bb1f8d454e8689152a4bf439492f5169a16e4a82834cea920d1402680c9008a097412c8b4526da1ca49b2943d0b7250d4b4e8688b2b205a1bc26ebd0e11bad) (ReplayFast.packedGroup 6 0x5ac9495545a12a3b347588eb71f0a3bbc6ef8f072b46569486b8e0f1e523b8c76e8f251e2e439c21d88c51082501ca21892107f226bc35e954527a23f6c33c8b4d131640cc54b86550bd228a4adb9189235a47c4ad48e1123ca48846f38f851bbe435c7838b2727e643c487a8e610a16467c97f9315251e07ac42d91c524364cf46b9874325ad48863529220ab6f24447d393f321ee56d68788e5d21e94ae67e992b9274156ce70590f8ab634eac91185bd1c0156be6de8fe923e2467aad6c1af250956ae9d99141148e3ac46d894bcaaef39ec7f695771ade35d4a7255a99e2e1ea4ad3ce0b1f6556967078f251e2e5672ad1cdbd23b956768c2959cab43003c7fd8929285a567e8318eb11f7255bcac5559d9c1644f2acdd0352abe13540d1941f2669433e7ad90ceab333c4c79091852279565ea5a959599fe496aac9d0af012a1c1c9ae55919c12380cab694b4ab1f380c7029329126a4c9aac6d4091f923ac48d5558ba0c64cfaac4cfb52aee5012ac3d1ad2b0b4694abed57d21ed560e7548eab1f7156067308e592aff491c8fb957d9ebe43d273fc5f114663e748d655779d0a55daab3d56723553eae7d58e7f111a22e40e54e7f9cf239fc7e8557b8c0a19ac9c18ffd1f7155e68318ea71f8e497449887a12aa555de8a79000aaeb5594a5f5573a12253caab8ceb1297a502c8318fb9267e55be64b9532aadb07446ed8bdaaad7424419683212ad353cc87e8fda9b5736cc6d58fccaacf531cab2ceb1228d43a66dd8db722e2254c16a90e8aac71a948d955619d6a3acc8a78feea5533a944718fd2a56f436c95b51cba18e41ac8e5517da18e45f288bcdbf213a445a8ebd0bb20d6475a882d0c11dfa4412874cd0d00f243a27ffd0b71ffd49463cf90b31bde494491b8ac6a4cf42ec933524fa176493a938cf531c2e49c28f0d0e5213242945f1828323c24aa28fed0db23f9455685d909122a9464670b8f4b2321451685990bb228949ee03c864717623304279927a9f3301e43238bb1111a016c7cc513ba16e423489d525da12e4972aafd049218213543b8525ba1c2391492d5233a1c248ca898cf4d2261453673681a5191e45329c0cf430c5e0fec9c053199eae126469f9318a6c736fc37c83a726c555767ae84c30b3a4cdaaadce6d14aa184c8a655599eae29544879318aaaf3d0c52a863d270155567ae8a5513ba4cdaaa9cdbf14aa2d449b152fda036096497e5551a036092497e554f9cda05c48a6554d9cda0f4c8a6554b9cda035c8a655499cda21848a655479eae0a5c98c55459e86066c9c055439e862a149c055419e86221c9c0553f9eba1fcc99b553d9b7e1c449b1553b9b7e288c9b155399b7e050c9b155379b7e178c9b152a1a16e261433592a0a4a72a4c9295139a1764264752906b216622dc3278b6522720dfa922d06b217619cc92251979ba237a48cb55359d5642d41ed523d9d5648f2a99ceab216a05e2a98cf5921c60caa900cf59240154be7ac90e303fd54b68628f01067954ae8628f01041d54a66e890bb0a41549e6e890bb12b554966e890bb1a29548e86c8f0901d954866c890b1068937fe6ff90c30255487e704921eaa3f380c86b86caaa3b380c86b822caa37380c86b847eaa33435c78387989b3f42d46cf8b32aa2f42d46cf8a08aa2b4124860807aaa274124860851aaa23374485d8d14aa1f374485d8776aa1b412486082d6aa1741248608770aa133d648718bfcaa0f3aac85a861a9e173b7c85c8960a19f433c78586f6aa0b3c0486287d8aa07430477e86d8aa03430477e8c2ca9ff42fc77b82d2a9fb430477e8236a2b7437c8ad54fba1b23c243f354f9a1b23c241a554f7a1b23c242c554f5a1623a7434c54f3a0d642ec5925173a17645ca8acd0bb20d64562a78d0bb20d60dfaa77d0bb20d61baa896d0b3225953b686b8f0705fd53ae86b8f07038d3c3678390d71305432678190c91e1a27a2a74cf0321923c341b14e019c02433c6d08ccca0c33674317872d20c141a680b849905ea41a2a73cd9d0df2058483054e580f2191c5d888b924f5538e80b8a5512ee41a2a70cd9d14aa135c83054dfa02e2f1483454dda02e1e4483451afa1764aa2803ce011b42401a850d0c31dfe4282851d0c31dfe428a71ece3d1c1246ba972cddf131a079c97254db9bbe31e434492e4a9b3377c3c387b725c9535e6ef8abf25c953566ef8beb25c939368198787172e3932a69d03314ea3932a68d0330c5a3932971ce17034a2f0c97154cf9c2e18bc3c792e2a99b385c24c82f325c5532e70b8a5512ea4b8aa64ce17037a4b8a889c48f2226147c34d51ab847646ac403522fa45e08ea91dd23b0475531e11d83c508ed531611d86070d81530e12d8b3d163953061b789f10fd6189a7e4c36f13e2273c7e44fe186de1fac0c351c187b215fc07189c123823f840b686c69fc329e47f0520787b2481c53051a5a34a0f6293ec3d908f60fb27d9c4e5009e289458850f989ca013c87c891ea27f44fc272513da27a1392801c41d0cca400c65e80729d8710742f28ec2a33f467c20e51dda3ba0ffc20e4e699cd20c740dc51a983723ecc8d4521b85de486c7f9527f8722283c93f927ca2870e448a1817aa97f201c0b18908a97b00ec40351f98afe038c4e091f907d952ee2bf80e30fa2293a8e1d1c30afd47ae07189c123d6))) (q (ReplayFast.packedGroup 6 0x37dc8c593b30cd6582c6fd8d93203241246ee8dbd1cb637dc6678a8b2ac657e48cf866b2946364ca568e231c36528480b91e1204e54448cc54ad8cd6158ca568d9320924b9494b8cff23321f3c84b8bd129e6126c8e9943f158a43147dc901720ca402473484912be6299c06792e8ac1754348189035207a530c8cc844b04022f44b0191e0ac0b46ac7e29605252e4662af8c4032a1a40c481a903d2986466410088af17a23f1cb0291e11262126c83993ff244e581a829cdbd1bf637e46fb8db11b52462c6c99019276645048249513199e068c2018a8b2ac6528c94094a91bba57e48cf90531bee544c54594971b26100c940945f0c92068caf89372a0a746ac7e290532162299c4dd95fd2332582c947916b1d4e42746fd8d93203241246ee8df920c6566c6ef94a51cb641ac3e7909717a253cc498849b23a650045628f490d52583491390b72436364c6b58e171c4652848139517298622bc9b5943f1eb2037ca02560da5ca50fc9a990c52be643542298cd92641582ea04900d207e40249838e23205d414e6c99372ac135314b048d930bbe2dac0be951320a6100ab04d22f1d6236a47e2560788964abab02d063213a36f46fc8df7203241247e18fbd20d61f3c84b8bd123c23f1c45789312986555481a94032a1a40cc66786492836558c80a95f9233e4a3c734916b18ae577ab01cfc720e6580624d95ffa44e4aba8f0c7cf212e2f44a7991d51f715636a63958ca05f525c995902f092e4782afed03d2a1d566e85a88af2b36530aafdd5af1f8d4eee6de91dd1cce398c72d8f111ec63dac89e91c324fa4eeaafccfe90f52484cafb8e0b227d57de7358e671e223c4cafad1e5230957ce947921b02ea4712af8c9bb0d56158c7588dfb1b2640648248ddd2502528c72d8da923164ecc8a094c7260e57b48cc87cf2be240c48139035207e4024a618fc91c46112c5538bd125ca3f1c6a6849b244e50fc9b590c521c64ce2af8ceb1295237e46d48d93203235acaf887cf216e425c5e8866b29e6126c8e99227158a545ca61844b255e41cc7dc55f19f92403499590092836125c71191e1899a37faa8bd425283e37e46fb8db1266a3fac0499516a0a74a049b955b1a0a656c271fce3b1c7e4a72adad03f265556bea1f849aaaeb55d466795daaaeb4ecc8248fc31bee5434a899031204a410481a903d207e177c2a386772aea462c8cc94c32bb236f48ee8fe91cce398c72d8dfb276645045238d391e5256bcad495a5251e4794ab195b5228e5304a5e957f154e3ca47338dbd23ba56948f28ee31dbe398c72d83f523ea43d48d290f1213e0c3c85291e1235a57c47948e671b7a4774ad291e52ac62c9c08f95af251e3fa48f88ee320d61614913940317de09148329169265e479c7348ce521ba0f2c8e2900308a6081c6eb8e31264157c622592aeabdf4dcc4dd95eda07a543aaf5ca7b212e3394a79919d23a6192c562934f1daa4872af4c2232a1d579ea0095e4abbb3d3caee55e59dbe39ec65089312bc753ccaf0d4ef07ca4172aefcea72aa5577689093ccabb736a46d88e671b7a558caec91dd1e524794ad255d9a1f64ecc8a095d71d6246aaaebd4c7228d44d672293e8a3eb0fd4685816b07624f449138bef048a44ec84291e6ab6b3ca48f28ee31dc241acad5940b20c656d487a8f5f23ee43dc8fa9135213a41ac7678a1922d6365ca008ddf27d144d6aa98d9d1d4e4fa48b58e4511b246b49e89135235d47d62c288d927a156d684e924721e20e7418790a523e6421caa68ef12a75558e7318e5b2ac555d69d890fb0bbe151caba52119ede3d9c90895b523e957568c993b7296a574cadd92bcaba7464c9db94b500164af2ae8d4bd228d573e7b78f67244153d6a6394f4ab9b42648ac55cba45e53146d18fc4a9eb3f24a7a9408ab93426489755c79d7e3adc6be923b2b8b4ebc69c94bd1b463f82ae1cd6f1aea570668694e4ab7f4ecc8a094c71d7e3adc87d914729eb368c8d555bd9ee63dbc7b38f772b7a3dcc7b78f771ca6395472b90f5230a46948d655bdab7a43c487a8e5d1cbe43dca7a55bda7763dcc7bb8911240e46b470a9184a9eb46b48c251dd9f86477295cccff115a4bfa9c0d0552aa156ee6cc901527bd51f6947921b22d60a548e255459d9a3ac475b8f851dde3c1c7948ee31dba3c9473d8f17212a55148f189211aaa48149fd94072806519c7fd927521521a4c9e8947d1fd256eaa3ed55729d60d94a3e83f526aa54cc1588b7727b951f684a8f851d9a3ac475b909d1d723ca47718edd1e4a3b7c7708e7b1e2e231450c947d212a3e147788eb71d723ca47928e7b1e2e231450c91e30012248493591d322ee51ec9c09407235e0d944fb92b8a8fb478c0048921240a45dca3e947f2702501ca0183650d261eaca7a895d171e4e844af93dcab7728647a78f851e523c1cad195a51c2256a4add8f291e0e568cad28e1123ca42547928f851d6e55148f18921280e355493a8693001251fc8e98ddf2b7a06bc59395bf11ce216cad790011fca3a147448edf1dc24a3c90d93b7161e477c3d595ab01924ebcadb55bfa3e236f49e88eb12aee43ec7f28e89233e4a3c9db91df276636c4a5f918b2b7e379c76f94ef21ba33fc8ba55bfa3324a14a6155bd9f0a1a9472d90f0ab7746b472d90f6ab7303249c355b79b6a49e29e8cee31dbe) (q (ReplayFast.packedGroup 6 0x1dccb7457079b2e0ca498357058c96188c9ab5697ad2e4cfab81d50b204a4fa2b80cea714325934b7fd4792a6d5bf6618931aadf754041ce96f98d2646c2b7bc54f0d0646c2b7acbe318c646c2b79d6a726a15bc684891e2addf28647538f4f2c9a0d444e9936322124214929914d23615bb66f296eb82fa4dcab74d35726a22e3c1ce91b0adcf1c8c53d92f6adcb3844ac356e39f8658f2b70c0b503ba10ecb3756bd8b724244b5e5587ac625674793846114661c74ac356bd916e5af2b6fd4c7281558f6b1e921aadbb3d548d856dbacce444ab6ccf011e060324b4656d79bc640fca8a50ef9d4a3c0c77f889721dd5b560ee9406ada75aa45fc56d19e9e4a5ab67d01313be4f92b66c631241159ce7da8e891b56575c75c919e9fbb3f7492482a9276e59cc94756cbad2a34e49d78fe11d6236c4a5e56c9a3fe182c89256c7a0864caab62c365273d5b0e21d82832d83540cb5fd0fd2c3d5af63919659acb247bab5dd0452a2145b68b6936aad734034b5bcd992c5545766728f4f22b95ad69d091372c3d5ace80795b4ad634104959951521ea009c7e056afa51e1e4c9db82a8ad5b435c38393e5202639a2b55d6952d1d5aa688493a4ad435a8488956a7a23a2552b52cce522b95a8e77a8efb1e063bfc5ca8ef313a55a8681e9510ad3f258c6f78d9702fa4dcab4ed02727bd5a6e6dc8db525ea4c1c6c9874b05a95a669a99697a10a4cbab4ace892cae48eab49d3b72d23467c947568f9a7236a47f0568d8ffe4e5ab45c6ad098e2d7cabf52f79e023bfcb2c93469bab251498a52f5a5ea375497b4f659eca3db491056899b2a4c1ab43ce4522e95a163fa967ead0744249e2568185065592b3bcf6f1ece59dab3fd00b1b364f92b3ed043035e3784716567ba01a0b52b3ccda91b625742b3bd1a52cdb59b487b56759f6a43ec7449670ace736f4966919eace346ac6d195d6acdf47dc923966d9ca643d2b35cd392982502cb34cda32979599e6f092c0accb366c65693e4acc7378c5b59512acc343d4878565f9e063bfc7a78a72acbb3c0477f93470c4a4cf2b2dc17d25e959668df94f0a3671a9438e84612365595e9da96559eea1e4ab29d63b297959466f78db12c9f3a249da923b1d623ed4a5e940b207e37dcb1a8ccf2a1559367818eff1e9e2a4c539564b9d0e44ac73e9649a4f235bc6ba8d791f31591e00595baac8b4034b155643976e417ab20cdb12979417e8d3947b1e023bfc73e9241267a0f9482f563f9cd258f66de919eac7737940be92faac731eb48d855a78f5258c478a95a6ac6f37b42be9312ac6b58c4ace8f271cce58ceab191e4ac6336f48ee562f9e0a3bfc8569364ac5b396c7318e672b0958ae36e93deac534074aae5627aaa6356c9c1559d9c1e3c8c78a959cac4b382c89f5623a7225886a4b8a8aac3f0cb4a77561d9ea60254a67539d8e0e2b449ce561b9d7a3aec9fe5613a01e4da27c0d09929dd3bbe4b18de527d2295c97955099a764cd2b0bc857270558663499502ac233ad47599056aac3502cab08fc89e132ffca7755959bce5652aa0c4d52a1954167ba92489f1b3e247c9939a9f2f3e5c7c6939a9eb73bc484b8aaf1fa6003c7fd9583212e2abc7788fd3001e4484a788f2d221a192ca378d5b27f64a0c927832d2b4249ac4948b57097e2ffc38b8edf1e863d6c7818e831e4e5414aa08f2d1f0a3df47a6935107ea29ec8765541aa822f743918f0921663c3483280491ffd3c269cd8f092c223dbc3119440ac2350e488a94332c2a5842a82ce83212e4484a788f2d28da3feca1e95051eda3dbc7af94412a822f7414187232c3245a42109616aa0b3c0c88a8f01272e3c9c7828e831dfe425c89094f11e5a4654a37946d236e3feca1e9439230650cca1695052a123cb4a3794391dde3bac7a18ec11d7e510c7c08f4d266e421c235937529f6019c67b90ecaa1355bc7dc934b2a820a0ca848f051e060a0c3919612aa0b44549cb8f2d287a50e48c19433285a425c7a19169267e4d0c84295051d823afc210944324023df47a691e721d9541679694f72a665414a8482832696555a7add097224253c4796864b28da3fec9fd943923064454a19942d1dde3bac7a193fd247e3a8475e8f5b1eae3d647b08f691eba421caa0906517ba0a0c3918f0d2c22584c8b495332a0a53dc22f9396ac2b3b0475f9442ac3350f4b0c906508d6585499656199f72325cb0bced52a624f72b0ac86f26e94cde80e8f5d09320d6499b534b9eca3d9c9e155059ae654149a55613a0ca11ac996961314b24e5ca7b56139ae654149b85611a6a24e6c21e95232a5a4e5aab2d32f22f24b1ab07d3b12c1e55dc87d940b297e3174ab2560fa98a48bca048eb118ba3f12b06c7ff25bd4a5e3ff93a4a5cb47149478fc3233d52b675b8ebf2c1746ac7e254ab8e0e2edc1c6934322a6581652f91baabe355dc6d88da920a753149178eb11f8945ee1fa957e9fe73fcc39289a7063a055c0dc82ef16b218c450b87289af735ec00586dd22f540168028d7aac133ce40d68c912a5d580e457820117a2425c8f0844b2c0555d67e591df1b7249fcaba95c31f7a453c7e88fef2aee4ecc8a08fc32c12462c6d48db11bee414c3cf958d2be24ecc8a095752aee462c6d48db10f3e56346fb8fcb1b72570c7de914f1fde3f448248fc32c0a39ac6dc94ab243e) (ReplayFast.packedGroup 6 0x5bbcad34fcd9e4e58b2b48d16b1b7a5a42bc4d7892f063f347ee578fac5a46b2bbbce0f1e4e3c8c8c48f9f2eee3e727e6d6351bc6439c6678df72a255c0e87396312b3a3c9c8e696f5235a3e9c7ce8ccf20825452bc4ce112f063f74b819788ac9f193cb2c5787955e55e2926c8b7249943a6831811f1d4e3ae4bc18d831e063bfc50c840b2aa654dc88b895528f2435453d82c1087a4e6c8918dbb2c7e46c46188b8f2c7a4c6cadd82f1178243a48015651af0636fcb65964b1d7259447ee575b94f64d0ab81cdf11e4e58c4ace91e52f0636fcb658eb91c1e3c047918f032e06592c751975b219a1f345ba89b12f0e58f46dd91890192569c9c389291ab6443488a864b272e2c3c8d8839d2aa64d4480b906720c6435431a963f1fc6467c94793b705521e4c6d8964eaeb73914bad8a331f995d6eb1a8df12eb62c9cbc18dbf2d965c0cb258df11e4e58c4ace91e51d72383c791978f1e4e58b2bc7d1892b4e3824bc7575b9b62593c7ba87929f9b58d4885cdf1199e2c9ca89820b2629382616f81172c7a36ecb57c94524b55e2e8ea8fc6ae0737c47228d9703fa58d48248963199e4bec6038a572e055e26b18959d1d725e0c7078f232f1246248d6978b1d4e5abcad38e09112e442c39997152c79442eb18959d2f1246b4bc596af1c1e3c8c8c495a71c125e0c7ee910b1f9a58d2885d6351d725e0c885963f2b4e3ac47ee96951f6a0b946d894bd281640fc80781492655442e8338c5722153f366df8ccf1f9a30fc75c978320c6442c62b963f0a8646c486b88971e9e3a9cb8a83652c7a4e941cd83eb2652443438c92ad085636ea7e6cfcd1bee418c88585432362225c7a7965706ca4e941f5910d255a2abc8898de9207a542a885cea72dfe442aba7cea71d725e0c86a87192e9e58fa704d7831b7e5b2c7ee964b17f6365cb1a8def12c64c1ab57d6312b3a5e248d696ef2f1559466de919f2d5e5942bc5d6312b3a5e248d68e0f1e46462475c97831fba5e2c7518e09219a5c54b1e8733052a569c6dd97192eb53826bc596312b3a5e248d68e0f1e46462479391e52f063f747048e051e4e58c4ace91e52ce658d2702cde31b62593c7ba87929c13569c7049634aeb7378c6d8964f1eea1e4a6ddcdbd25c959ce75196571d6236fc75c9783111214548c99695035e333c61f967313fe170c75c9783111214548c987790b7258f46dd975aace75d6c3c982a9276e4a3cb39919f2e5a38146d98e032b1e3f4c98594bd21aa356c2f8924d220e5604bac9124aeb7333c0d7906321b63a8c6f196571fae4504b968df71cb6398ca859031208240d481e957f1fbe444c19682831f8e4994498919d075a441c9fd955307d65d6c9cf4e09af063ae475189f72e2a58f46f18eb12d2a3ed466789ff1c1227dcbc74e099b62593ca5e879328160aa481f93b72a164a3c1058c07233e381470492e69b771e4c15493b7224a36de947919f1c0a36dc6dd8e092b224b0c36e82d4af1f418c66781af1d46378cb2b8fd72e5a37dc72d8e631fa6542c007903120823fecabf83f5267d5e2eb18959d2f1246b47078f2323125e0c6df96cb1fba592cbc58bfb0652569cb1a8dbf2d96592c6cb8de31d625a547da8963199e5e3c6678dbf2d3e3f346de8de32cae5e0c9728df72a1640c481e978caf1f36c4a5e940b207e542c6039372af175e0c6df96cb2c96365c7ee978b2c695e3688996e799ca5b9abc5cde312c64c1abc4cf272c595e1e793962caafb4694230871d2af95e1683183f5222d5d6e7df975aaf073fa49015781a0f23bcab36d1a503ba02d4b36577fa0f6554abbec3211fb55dee8d288410f5a59b2b44cfb5275e5a248a35639908258e2bbcc1dd016a46c2bbbc997145a46c2bbac78d25955d4e00494791d4a5d4abb9cfe12c955dc661895baaedf4454bb6cb0f272d5c8e96393a11de25c8abb5cf031dfe3d3c5ca976986a2274c90291092a0228a49d256c9a3265b249db57679d4e3c0c77f8f4f172a274c88493a506ca46c4852854322995d969359382aec73fecac557599f6a318438c975928155d863bc96d8ad533d3c44b90ef223e274c1d696a8aebf3d34baed0a52ab5495e9ba848caea7225c88592572ea55d6e7a694eaaeb33efc95e574fa0ce315cba793630c295d5e888953aaeab299c97d57538a8646c2ba8d4bd275d5d3643b8e4b1a4e5d32ba7cf051dfe419c854935eae9b41349f95727a09a5c9aba5d26b27a95d2642b8623270e4d5cba3d10d0c955a26b258df303fa5a22b79cf031dfe5bcc8f456a79d4a2a4c88596a727355ce6b9c91a4ae8b3efc7ce574397820b52ba0c049215a552ab67cd9b2d9d5cfe2109530ae7b592c6f2973bad12592ab9ccbe318c659b2899d13326ad5cde5538aaf22d25cd67fe8fd2ad433d3c8bb92c721ba0a0cb505733a212494ab98d2b1258d5cbe4fb90b310ae4adab96cde3155e444c81e95ed01b2542ab95ca191f525ca6b878350ae4f23c49f9572598624c72b91c3ad270d5c867c89356ae3f2c9c0d791750672549ab8ed10526a13f9e73e909523c63f9c0049465224249ac7e9938720b61c5c14194eeae37419c09a9116ae3327dcb8bca7b08564932b8ad6d92e2703240fd910d270d5c36b8691a4ae2317649eb570fa40a4d8c83d91e2ae1b153c341966cae171dcc9ab5709aa16301c9b956e9a0be))))) (q (q (q (ReplayFast.packedGroup 6 0x58d466797831fba378c88596512cae5cdc8668fb52f123a24aeb91412c6a333cbc197672d223f746f196951a72439c6fb8e5b1cc63dd4a8587932062410481a903d207e3f7cabf91132982112c1968aa707ea5bcc2ec90f121ea188c0b59357239e4daa885cdf72a255c2e8bb970aad233f0cb4857379f6a5e2474495d7228258d466796951a723f84bb397832c625674b288ec12d225cdcb1a89632f063f746f1969aae6f592cb998ea508165cdc8d652b7954e4dd2bb3ce112c6a5d9cbc18fdd256e391451987cd22154ade6d497832ece3c9cb18959d2f125a5469c8fe12c5a46b4b508ec1256e43345fd856b0e66592c6dd963d18fe3ed4bc48e892bae595cb6c81fb221a5cb295bd7832f123c9cb18959d23ca5d9c66796572d2a34e47f08fdd1bc6258c95b964b2ce65a5469c97891fc2258cbc18fdd1bc63c9cb18959d23ca5d9c66796a11d82595c7da8e892bae450495b964b13fe170c44b87790b7258f46dd8db705521e4c6fb8e5b1cc6544ca8585f1206240d481e903f2afe3f7c88994c10506112c1968aa7155e53c424d91d3244e2b147035673ace6595c6678df7257d36ceb4a8d391f6a318438c94c11f7e58fab39cf4f1f6a5e2474495d72f063f74b4a8d391bee396c73195132a16439c2f8903d207e55fc88994c1155e0a0c95696a7a54a4b1ab69d7150ffe5b6477896d2a57f3ed4bc48e892bae5e0c7ee8de32d2a34e4a89950b21ce40c481e903f22263d6ca604e07a55e41cc7dc52b79b2e4c1ab50cfb52f125a54b3c5767ac6a5e0cbb396a1136236ec0fe8b75219a3f5c7f495a71b525e24bc196951a723c047818fe12c965944760963d2cae31fc0c2939503f64434b96574bacfa5302b96cccf035e5e24bc18fdd2d2a34e47da93852e5a22dca609777acfa444ab28d7892d2a59e47da56a1aece3c9cb18959d23ca3f5c7f4962d2b4e46b46d496a0acc722dc6dd56a1a2825e0c7ee8de30702333c0d790cd2f125a5469c8fb5228e3f84b50964b2cc6594486697891f6a451cb4a8d391fc25a84b2596631d7e3b04bc18fdd1bc6333c42b97772cae5a5469c8fb51e4e3c8c818903d207e444ca608aaf1eb64e146318be32e955dde6fb950aacc75e0c7ee8de3199e5e24b4a8fb5297a595c5b58ff92cc6542cb3590e7206240f488991b91eb72abc7ad97032eee53cab50d7892f063f746f18ccf065236ecb2b96a11bee542ab97c2d520324fa2b50d6951a723ed4818903d207e444cb7394c0aecf5d9cb1a5737ae6e3dd43c95737af063f5c7ee8df12f125a5469c8fb52e6e37dca608e03a07e542abb3d7671c0636a479396312b3a4794bc196a11d823f746f88b272f125aacb97964b1c123f5c6678e452d2a34e47da910b21ce09f40a68ae32afe4adca60903f1bee542a701cfe92b4d39860269524ae6f595c6f88df71cb6398ca89950b029a40d481e957f1fbe444c1fa9736a56f215cb2b8ccf035e0fd484d972d256d5cbebc189631fba37c46cb9306ad435e24b4a96791f695d9ebb396349cb3318c5f19220ae67102c7528f271e463c0c77f8857224e4e1c49482612e665852bb3d7671e4e58c4ace91e51cb23fa4ad3962d235a36a47da97891d12575cbc18fdd1bc6333c0d796951a725a846f196572e5a37dcb9790e72a255cbe6fb8e5b1cc6542c818904122f65cbab50d4c1207e37dca854e59af063f746f197892d56258cb258d97260d5946b288ea513ee595c76097832e3236ec72c919f251e4edc15487931bee396c73195132a16439c8209035207a55fc7ef91132d420fd45538aaf1cc15946a60903f1bee542a730cac522d1396672c8e612ca2398472c8e031c0e27dcb2b8ec12f064afc87890f50c465a9c383963f18624b4c86a85eb26ae55fcb508772aca3318c5f196609b6f222428a91931b6e4edabadcf011dfe5d6a880d10129e55d9ebc496952cf23ed2a91c5ef2a455ac684b96e6ad5b3c1c8cf96acaeef2d5c38b93a5254a4e12b81d19d22420fac0078e651fea4e92bc4d7831fba5e24b81977714665ac2b81d7831fba5e24b819635219a5e0c75c96911d4e3ac4b4a8fb51c1e3c8c7818eff05ca333cbb38f272c595d9e8c495a714323ea41a89363202e418c6d894bd28165b5c87396f321aa56d2b81d7831fba5c0cb1a90e7199e5d9ab81d6352f063f74bc497771d725a447538de31d625a547da8e0f1e460b9459397032312569c50c8db1297a3f341a89363202e418cb28940b081659ccb79576f8192447c9c38f5512525dbc8d85673a1aa56d27e6ceb92d2228647538f031dfe3ea415b8bb715a2377c6dd963d128a33648ba57039e4e58b2bbbce112f063ae4b488ea71b7e5b2cb18959d2eee5c0c7e68f272c593f368d68fcd21ce5d9c6679634ae07378c7078f271e465c0cbc18eb92d223c9cb168e04aecf378c6fb95129f9b4334bc196911e063bfcb548f4f2c962e5464189d32c7a442494b5777aeee439cb585777ac6a5e0c75c96912c62567479397772d5258b48d65777999e258cbbb8f272c6256748f28de31b7e5b2cb258fcd235a5d9ca898c0725e95ac6b1a8de3199e37dca89576792c65e0c75c969108c21c742f8957f2ece113cb1e8a6725e95dde6f18e0f1e4e3c8cb8197831d725a44793962d1c095c0eb8195a723125ddc7d391a5199e5ac2702d6312b3a383c7919189235a) (q (ReplayFast.packedGroup 6 0x3fa4ad396f72d2a36c4a5e8db52cae5cf47518eb9023e0b9479396312b3a47947da89f72e2a58f492a800924d645dc9c383ad274a4e847a690dd1b7a36e472d9719281659f488996bd050636ecb4491f6ad4346b4b5097672dee5a546d894bd1d4636fc1728fb51e063bfc73e840b143243a4b8e970f220a4e6ca0590d506a217bc89191b11f2e3e44a8089211aaa554ca33927520f6405c83995352ca24caab50ce452f06595cb9e8ea31d722c9c0d797671e4e58c4ace91e51f6a379c70496a1001249ac8e991a7270e3f4c06487172c7a251498a917508ca4374bbb9783221610acb6a9112aeef502cbbb89ff0b864edc6db928f1b76467cb2e86352b015dde15487932ea253bcbbb56a1aece5bdc751950123c61a4c2f4907b23624e1c1ce96a0aca34ddc81c9655acaa3f7ab50d5531ab55a26823854d26424cac5e0967aae3327dc92a800922ee5d9cb7b8ea324d64e1c1d693a51e9a46c49d090dd240a192ca4491d31d725e0c78e8f1522165c6490c8dbb2e364d5cb1f82b11862400c103931ca4ab5d9cb7b89f71d4654048f186930bd241f48d893871e9a0e749359548adab15f46dd510b955e498c38b9382acd341144df9510ae7b5e0cb6597672c625674793973d2cd24334b258bfb11ce320cb4896e322163b0475f81f50f8e5b54b1691aca2175a547da96792e7a59a4bc196cb2c962fec56a8dbb11ce58c4ace8f27221658b48d656d5aece3c9c7808f231e061ffc9cb81fb135e2fe490291092a024954b6a56cb9b525b2ab34d66912c658d2b34d6691d625aacb258de5260e36d46dc8d9305aa1d2c97a565381664caab2dd2cf2c9a502c818900b18c24caab26d1e3248607749105587891a3f6ab7cc2f12005363e6fa93e8acd359a4b25963512c637949838db51b1e364c16a874b25e9442ebc196911d4e5d9cbbc81ab2e75417eaa98930aae355acab85131a2624cf2b56d0910e465ab48f1572f83561c8c9635789986258fab9ed73d2f065e247608eb12d56592c75f972f219a5d9cb18959d1e4e3c8c7818eff20be5d9cb18959d1e4e07f4b7c910aa0bf5a440fa905f2f065a448668f031dfe0024490947922ee4aecac391e8a0bf5404967970d19e6153c34191ad2c2a4f5422988731b7647a463e905eae7b3fa4ad35789af123fa4ad35789ac6a5e24b97973d2c9a59a4b25972f2c62567479381fd2c5a46b29bfcf011e3a3bfc78a91a729124cf492083e526fd5d468a090912112444c9428fdeae7b4334b958fb52d2a59e2b95d7672dee5caab26d7892e5e5d9c679964caf135cbcbc497832cd2592cb4881fd2ece58c4ace8f272df25cf2bc4cfe92b4d5be6b868cf323595cbeb9789632c695cbeb978eb12d56592c6da8db91bca5be2974d4292c6256745498ad1176e46b4b1e8dbb14ce25143c692e8ad371a0ca03572fae5e5a6cb1a96692c963794bb396951f6a258cbc497512dee451cb2d94bcae5f3fa4ad3569bad365e0cb34964b2d22365c79396312b3a4794bb396952e5e5c34b7b8cf30a9e1a0c8d6922112c6594cb44572fae5e58d2b4dcfe92b4d561e8668ebf1d825d9cbc196312b3a3c9c79185d9280e4954bb6963d019e58b48d6576d9e023c0c3e3976ca217442c8668ec12f0607f40b4963d2b0e061475f8ec12c625674793962d235a5a6cb5055879fd2569ab4dcf4f1e4e3c8c0048921240a45dc32593a5273627ac2ec9406ad435d9c0fa9500a217433476097672f06383c7808f231e065a440fa81fd02d25404b1e80090f8e4aec9cb93950ffe06147cf95a6adf34c1c6c982d50e964bd2bb4ced324395ab691892c6ae575d9c7538f031dfe5caab26d0cd2f0659a4b2597672d2a3ed46d894bd1fd2569cb268dbd228e3654b56976904da0ca4b3f8dbb2816424c53d91fcaed33d3cbb38f031dfe5da48f4573baed65d9abc4cf272c625674bc496692c965a547da89632e762c9c4b18f272c625674bc496692c963a9c50c962d235a37ccb7c8d97260d5ceeb1691ad1be65cec8a3965b29795be6bb397832e523f32bc4d6352c9a2a4c4b196692c965d9cb4a8fb52ea2451ca5e963b1b3a365cbb5564daece3a9c50c970f06a25932b9ed6692c965cf4b1a89631b524334bc196912d96592c0b497891d7258f4bc18de52d22365cb7c90b126e55e26bc196911b2e5a547da91472dda52f2b9ed7832d2258c4ace8f2703fa58b48d65669ad2a4ebcb3496caa263469c004572f92c65e0cb4896952c6256747da8f272ea25b2cb258d971bca4becb1d90b11b22299c3a58a57297a451c75c8fe92c5a58f4ad3972f164e258cbc196912d2a58c4ace8fb51e4e5b2cb258d971bca4becb1d8a670d5652f48a38eb92c5a58f44ae8d17235a496c6dd572fadf246b47228db51bea5cba812d02520464fa2b7cd7671e023c0c3ff939703f62fe490291092a0244c4b7c5751ad2a368cba8973caecf38446d48f272c6256748f297832ece5a447ee8de32f125a5469c8fb51d123c0478195d71fc23fa4b1a962d199e442cad396a11d82595cb4d8f272c6256748f29635199e5d9cbc18fe92c5a442cad396911fba378cac38df72a255a6eb25969b219a239c56a8c83235a36ecb1e8f4f0f8e1ffc9cb8bf9221258349d2872321ce5944889569bac6a258cbc18fdd1bc65a6ab28d03d2a295aa65579264ab0f439cb549586a217) (ReplayFast.packedGroup 6 0x473eb9e8f272c5a5c5eb18959d1c1e3c8c8c491ad13ee569aba2d6f91d825e0c7938fa7035e5b3cb3497452c7d5be6b9e8f272c625674bc196951f6a5be4b8b91cf2cea595cb1a962d035e2c9c87791ad1bce59cc6dd92bf22265d3cbc196911d4a5d9c7438e831c0d5d3eba7966a9c0f424c2158e06a1df5e0cb488ea52ece3bf4877973b1e9e274ca3c81dd223e443c22d9780a39f5c5cb9e97832df25a4475296952c6256747da90fb1d12473cb2b96a1235a379c6d894bd235658d40d796392c6a2c9c0d797832cae5a447528fb519b25bcc00496ff23465b6ca0556399b7658e4894940b22265d3e8218e2ca25322dc89491a2ad433c9cb165717ad2a3ed4b3c97832e7a5be4b48864f1b76225cb18959d2e2e46b466c88e32dc6251486696a11e4e4794b1a811f164e375cb45974f0f1a4b2ab8bcf272c595a86b9e97832df25a447528f272c625674b4a8fb52d425c5cbc1973d2df25a44b50972b1fd2569ab8bd6752cae3fa4b1a962d2b4e06bc59397172f065a44bb38cf32e755c5e8d696731b765c5cb3592bf22260134b3352bfaf065a4475297671d0e3a0c84888b71c0f3f4c935934b221d59ceb2b96752ece5a547da8e871d063364b79934b221e42448499113271a59aa887c0092f065a4475297671e4e3c8c7818eff24863f6c77b85e927aa4e1c783910eade7379cbc196911d4a3c0c77f926b28f24aec9c38b95224603246ef96e3149645d28e7d7832d225d9cbbc973aad43102c7f495a6adf35be47da96952cf15c568218ded1c5949562158a7b248216a488680c927095be6b7c92550f9a58c4ace8f272e2a58b48d65715af065be492a87332dc65cf475190cd2e294956b1a973d1d465be486697672f065a54b18959d1f6a3c9c0d78fd71fd258b46d895a7297a5bdc92a972d28165a84bb396572d7a59f488956a1a35a2dd4b7196a1001249ac0649386ad43595cb5052559d6e4334bc196312b3a36ec14a89b12dc646b48e79254ac733a8cbb39063212610acb968fd32dee58e46ad82612aa64444a4a96f2ae5b4b242159128a39f5d9cb7b8ea32592002493595b8adf35be4b1a52779fb6490c93b51a3aece42448d191e2ade7490c7bf930e9eeb4c7499086dd266f2a8c16a5737a5a60bc47005333a1263a8c2f483212b424e0a825d4a320953f9e95795309dd70e74a915255a4aa00248bb97672dee3a8c9359387075a4e947a691b11dd617a438b8fd3240a192c6aa946d28f612344908efd1d0e39f478a8fe720b6424499997371d9a04d401c955927524b6c84380d1266d4cce8d8927528ce5d9cb7b8efd1d0e39f478a93512e364d5c766955905623e44843953526655cde9cd95532f130ac483393a8a6674dac99b56f9ad2a3ed4b7c9678ab0336ecb5e9112a53f219c94f50e9a1b6435438c8fc327f6441c7438f051d063bfcb1f93ff22a63d9ca7656f9adf25cf487496952c6256747da90fb1d123c9cb6a962d1b6246b4a5e91ab2b0258c4ace8f272c5a46b47228db52cae5cf475c8b27023e06bc17291e51f6a4ccc873968b2d4200244908d5524d6474c8838ffb24ea5e24bb390952cae3a8c88591132e6e10ac43e958aae6f379cbc18dbb0afa5c7abc4d40b2f1259f488955819c8a595c7518b272f06379cac0800924d64aec7e9912322ea496c6dd88b7293d56066f39657164e06bcb5090e719fe4c52b2ecf031dfe150c7aa8a72a71b410c6f6857d2a215bfebb396ff2591527e0269112aefb4224bbe5789aece3c9cb18959d23ca58b48d6968b212a5cf4bc48625293d5e26bb38f272c6256748f297832c5a46b4b4590951e0a3bfc6dd8c611b724a1cb3d90b52caa0cb4b0f8321255e43749b5907520e64c740d6935f2f11527e5b294f0a667379c67f9314adff5d9c7818eff20c6424c92191b11efa3dfcb7f8a72a3473a8cbb3906b21223f6c92185e923624e1c7be914aadab45047eb56f9acae43a4b9e8fb521f63a246d891ab2df23a247da90fb2f065cf487496d51b6246acb4a94bd2ece5de487096571d463ae461f8381035e3c9cb18959d23ca43043bc85b92dc636ec6de8db91cb6398c8d191131bc259f4a05906325922484883955321ae59a4abf8fbf2c7e1c646189329261a4b4c5a093331c02527c5f356f9adf23a8cb8a96d52ece5af46de8db923455be68898dd11d463a247da90fb1b6246ac6da97672ef2595c0d797191bc200249359177270e0eb49d293a11bbe4374a8895272046088c14e8db905aa36649f451a3af0636ecb7196951b6252f46da97672ef23a8c86d82e51f6a3c7484891e3001224846aa848d24d6474c93a91a328da51c4a1c910b28163184943967b2df242d4b2a91b129ee0cb4b0f832126d63d3495782832a5e41d47f8955b014e4e32b7cd7670d264244bc18db51d72047c1729287216a59ecb2a832d2c3e4dac86e80d12df24c82b3dd2872072122cb3d932aadab45047eb56a19bce4504bb391e32062424484496552226306c026928ca1d35a84874502da08e12741728c950a9a4d9c816932aaeef410ca875523a6a2548c9cd56519bda0384a8851239e023c0c86f89452dc603249cb4e099bce3f0c70450e99f6a5a54b3c5719a28254048f18321212259549429112ac7b4e1495293a0ad435cf4b4a96312b3a3c9c7eb91411fd258b46d895a7297a5a84bb397831fae))) (q (ReplayFast.packedGroup 6 0x52f2b8acdb51b7237ec6fa93e92032492c16a5767a3a653c2978cde51b2e4334b18959d1e4e5cf46f28d97219a5e0cb4a96312b3a3ed47938db1297a38447f491e52c6a258c08f92f3249642c46c88a67180e1aacb71895d019a569c33b89891fba451c8498eb92ef236d48f182d50012248480c86dd2b764f7c8bb92bb220e58fc81591811f7e3bbc86c8ddf1c964e7c86e931d260238d4577883f25e255fab9ed62d235a58d47228cd912c62c9c8ba96f98d564bcab39cc310e324c72ac0ce492aa136ce7828eff026a0b048a957839c225e0aa17c64b2735442e8498ea3155e4cccab58fdb2b4200248e9910aaf075e0ca178dbb1b665604b3996f92cae3ac4b9e97672d2a34e47da96351fae36a40d794c11f9e5c548894fcf90ae424445b911b21fe4e12a17d7672df2595cbc18fd72b023ed46d98eb12d2a34e46d494c12c6a06bc9c6911321222c9c66c942f13623914b39973d2236002495d8de7224645d26d9d581285e3914b3996f92cae5d9cb9e97831bce215c967800924d64e14557842b1b7626c4b1a8fd719b25c7c889566590ae4b3c877d0ff270d5606bc196f91b5258c4ace8f272c5a46b47eb96352cae3ac4b9e97672d2a34e47da95812df25cf442b96312b3a3c9cbc1942f2c5a46b4b1a811f1b7236d47eb90ef2ce6595c7588ec12ece3c747918f1521264b3c0048921091a49ac8bb92bb2912441c9c393852db23bc4557842b2dc648cc8898dbb0e6658546f0874503ba59947ba92c71b664ac2ac0d4c12cfa5604877942f0ad63f3cb1a811f05ca5be46dc8db51fae595cbb3967d18c25b54889967b21ba4244b5f542face65be475f8ec12ece5cf4bc18f271e3a3c8c73e969103ea215c752911f270e3ba47aa89291ab609849359407285e463c888910f1f4a42448448f891e161eaa7e7cfb52df23ac474491412bae366c8778cad298e3704b9e97672f0658c4ace8fcf2d9e3e9c8d692212816402c95181a9137a25acb638fb52df23ac474495d7195a366ca6392212816402c95189bd0c025cf442b976703ea3c9cb18959d23ca15ac630965b26524a1c24690d9239d5b1e6dd96bd2332378482196c7250a543c9c88d230446367a910c6a52df25cf442b96732ece3c9cb18959d23ca5e0c78e8f1521264b3c004926b22ee52249c393851de22abc21592331b76488480981dd21ca5cc2b67d0ef1f6a5be47588e892282575c65694c72ce63b04b9e97672f063f3cb67967f2c7e502cb8b8db72e8a36ea877d6f92e7a3c9cb18959d21de3fa4b1695a7235a5cccbb38cf32c6a06bcbc196f91fae59ccb2b8eb12e7a5a5469c8fb510ae5c64004926b270a5c3479196f91e4e5d9cb9e96312b3a4794b1a81af2cae59ccbc18fd719e65c64246800922ee215c93593871de24e941b296151cda4b1c86e92bb2db25b8c9c2947b023e0b946dc8db51d625a5469c8fb51cfa431c14a8e7520b60a0c6d48e6329825a24abf570d9b765af421591131b525d2a6dbc42b1b6d43beb3996f92ece5cf4bc196312b3a383c7938f232d2243bc0fa88571d4a46b47cf93872b4e0984b8691112a0139d6b39976719e65cf4b7c81f52a0200248bb885724d64e1c77893a516ae0d9496392050c9635548ca947124ea3feca448f1d1e2a424c7ad921925624d5c85287511daa479c9aa92011f8341cc957571790ae4b3c004926b270a2abc6f09198ae8b5be476097831f6a3ac474491412bae5b3cb1f81af218e59ccbb3973d1e4e58c4ace91e51f9e3c7478a8857259e0024490926b22ee52248839387270a3efc7788aaf23324ac4ba29669235a5b849635673adf23ac476097672e7a3c9cb18959d23ca5e0c86696732e2e5a440fa840b11c6193cb718dbb128a3f04b1a8cd9023e2c9c6eb90e72d1654043c68921220e4b2c6d48db29f8325146f38e0f1e4e3c8cad391891f4e46944ff8b270f1a33648ba8dd71c863f0487a8e751ce64c5c4dd93f0ae2f59cc86696f92cae5d9cb9e8f272c6256748f297831c8a5c5c6dd8625022e148cb718de703ea25147eb8fe92c6a569c5939175262a4374873968b2a02425400491d329e2527a6dbd093259e48ac9125717ace658d45938cd91c8a43346f38cff22e95b566308f74a39f42d49ba5665835e599481395109ee32abca785673ae7a5e0cb18959d1e4e59ccb9e97832c6256747938f71219a5be4b2b8eb11d825d9cb9e8f272c625674bc196951a723ed48e796d52c6a58b47eb8db51b720b940d7811f0b8627fc8d69717112e1de4b718db705521e4c6d494c12cfa31847ba9751222659ec86e96be9ee35a4444b962d235959ce6dd85b92c5a46b2b5fd11b2d7e59528e7d1cf219a5be4b2b8eb11d825cf479396312b3a4794bb397832ce604449678921220e58d4b168fd71b6a36e40d7811f235a36a472d8e631ee23c9cb18959d23ca58d408f96f91b7236d4bb392cf0012474c84994f121ba0a0cabf883f1ee93dc68898de10e8a59a4abf8db31ee94f9e7249380a02732b4bb396f92e7a3a94967892127f6441c6ce90db1d623b0479396312b3a4794bc196e1248e3efcb1f92d918621c64809975f27ce43c47b89222ace7473c86696f92cae3ac476097672e7a3c9cb18959d23ca5e0cb1a8fd71b6a36e40d7811f259e0024490926b23a6441c8858da91cb6398c8898de10e8a59a47ba8db32afd) (q (ReplayFast.packedGroup 6 0x57247169198a66f39a483291e11f7246648469336a34349fc96781f52cca00242469111112e238c935947f29164e0c4c2828523424f2c7708edf1e3e1eac7c9915a9b6f5bdcadb97011d623f14b468ea510ae3f0c6be91df1b7a467c8ee93b31b724b94802864f085633dc43e93872cca400c6ad800f24fe44848248de31b6e36f48ee93b31d623b7cabb8fc71c0936dea62961b1b6e462c6868d6b203240546fb8df91cd655c4ba28e6b1bee343480a90191ad6462c6f190491b7a47749d98db91b825dac5a089352a1a517c0d1840309b62214a51921f25d95d16a8581a308061924a1394292946506c90f937f16824bb26dbcde31d623f149d98dc1298a586c8c58d0d0cd657cc6b594751bee42e43e784572332530c81e9517056a068cb6e57179e8e3d0c7b195190eb159fe1eb943eae63383c79295a923123e9c0d787452a21404e2489419035238b2bb8d1ad1b673d3c963571190ae3a942059387221a192c75f97492e224d428e7d4c12aee56326c8cfc5276253148a39576ad53425cb5452c5aa165aee49a950c9e0f261484b9282a3fb100ca518e2cabef52bc7f487a92bee382c7d95337a50a530a976cba5083e4bb44dd95172986580ca879198ae87558c7d38e6b1cce4ee48d695992776481ca59576b9bf201749bf945b0c5155c6818903d225e46629bfd4af1fd21ea47318e5b20a24154abf95f71f655b76a86955f126a0172b80d68d1d4a215c7e196f71afa477c6de919f23ba36e46e08fbd1f965c04752885723be4ecc758864f08564e1cb328d5b001e49fc7fd9121254245a4b0d90b5154e3b7cabb9263228e4ec48c59199298640f46fb8df92bb6306c44e9334ae034b94b8090cd112e238c90d8fcd1fa258c4aec8ee11dba3ca4ad28fe92bb658b4ad48b27235a25146f38cd91bae45d45198ddf24fe3bf4b6e92ceae03215c8ef8dbd23ba4ecc75893872cca356c007927f1ff644846f192a12c363b7cabb92631c095b76a008920ac63570c8a74fcd930a4a847fe93829c0b451c9d89199207a37dc7f495db2b52333c94896fb926a542ab7bceb11b523f82adbcda91afa477c6dc8fab1b823ef47e595d91cf656dc7e84fabab863eaab46d16b251e3f0c6de919ead2b015c842906525b2552ab5fd7831e4e3c0c77f96bf2d2a5a34b1a8b272dee3fa490156f7ad965a447f4962d2c963a9c5ea879f1bca569c7ee96f72df638141a88fcd219a3ea2b4ad6bf2d2a3ed4b188fe9240558c6b65964b2cf25a44bc196952c6256747da90fb1d123c9c75c96571b6252f48d5940b20c658d47f4962d164e5b7483196911d4e3794b18959d14325c04a9b937f235a51e46dd84531f995b76ad384490cee3f7484996dd0a86315c8d8963f248600246aa917728ce3fecab897830cee3f742249635023e258c6da8db92d223a9c6f28f4f2ef25dac1b2844f03564e7cb718dbb21ba299c38c92f32642364cba15571a35a55c4bc184492c6a047c6da8db919b21c6498e932109224cdaab8cdbb2ae2444c026971eacb70f2497956b194f658d40d78de51e023bfcbad933d19ca437488986c32a4d5c7e0d789631bca5c7ca938ddb2ee726ec97956dd9d4e3c0c77f95532a6e2484a3c92432dba0adab46d7832d2a3ed4b4697832d2a34e46d1870b2ee55a36a5e93af228e5ba641c964aa39b28acb9255bb801656eaab8d0932d2a3ed473e8ce52ae14dfe50c8ea720c654dc5db8a7b2e2a47349bf52f199ca21f497b5715a1b629ec8319116ae03418cb8056bfaf065a54b18959d1f6a3c9cb5f90b72e2a4bc47f49202a5e358b4b658fe92c9658d45ea88390f3e1c2c6cb8de512c6569c7ee94bd228e3ae46dc8db52dee595cb3e91132122478c00491d322ee4bc46dd96e92e7a1c8c9d08b5729dd5ba68d681fd24964bcc16a8a672c8e5b8cb1f8d170a0a5ba2978c9631b2e0ca4b22924b05a95cf66f290cd12ba4bcc53396e2ae1f3794866895d2d8d5beeb7b92052df65c3a910c9ff17824be419c9316ae2b5e0c7da90fb1d12531c8d593af0e16592ab5fd6951f6a5afcb65964b1bca365cb18959d1e4e5c54910973d1b765b2cb258de51b2e4bc4bc196951f6a3c047818fe92c6a258c6d894bd2d1a3a247da90fb1bca36c48d58f272c62567470891e52c6a06bc6cb8f011d0e3a0c77f96b114f6596c7ee909319e647f48f18f07001224848d3933d21ba133cb5d90dd212606bc1ce96572362444c9198dd1258a549c6ef8d90ad774ffcb2b8f671ede5aec889568dab4e112433b89891fba451c849977923c6002495d92f32162299cb4696e2ae2b58b48d696351c8a07f44b197149b230a74812565bac6a595c88981af232d5aeeb5d966eae7b5b2cb258de51b2e58c4ace8f2706525cf491096cb2c960ca46f28d9725e25e0cb4a8fb51e023c0c7f4963512c6596ca5e92f3249642c46c88a672dc61ffc9cb81fb135e481488391cf2c6a3fa4bc18fb50cee151cad391471b663ae46da963f2ee20b528e7cfdd259233ccbbc95a71312451ab2dcd970652455ab63d1ff2547299c97952219fd2480ab67cfa7035e437426795111e1741147ce510f8e463394b2c52f1ad2a3ed49788fe924054bc6b65964b2d7e37946cb90cd2c62567479392f11b7658b4b1a8963221e58d44b18de5219a0204b718a6725e5443e8d68e452e295afea05967b9b62) (ReplayFast.packedGroup 6 0x29ec5db93b31d7e466467295eb1fb217648ce91212e0a4f62aa7c89d1fd548de33b8c832a1648dc97d51f59e523b8c7928edf1d7e40d482094c32afe2a9c22592af23ea489c93a93d90bb24294aa7506fa1b63fbc7e890190cd6158c3e78bd12f16580c8f08fc721aa0b04a619017093639a481a943f0922431480494192942078c9f7844127d6414498f891d1f595c5e75f8de51afa4304aba90e71d6236447e191df1b7a467c8ee8db91f7a5a34b8b8ebf1bca35f4860957521ce39ac7338eb11b22462c8ef8dbd23ba4ee47e1919f276636e47de8fcb2d1a431cbb8919920d6425c83793b31d6236448cc909721ce399c7318e5b23163afc6de91dd1b7237047e18fbd1f96376481a904129862a9c2259603065a3f44b1895d91e4a3b8c79495a5255e4794913944524ea55fc5f783f523ea4d549ec90851eaa51a26ecd3b31d6236448cc90e723163f0c6de919f1b723ef47e58dd921aa0b041fa843d1cd2400cba296311fde3f446b58d9309224054b0193e1298600f4a8b4dd9a7663ac46c89199212e41ac6fc8df71b6a462c6f28fc31b7a467c8ee8db91b823ef47e58dd9212e41ac7338e631cb637d46fd8df91bee3f0c6de919f23ba36e46e08fbd1f9640646c9907f17a23f44b1895d92bb63b847928f292b4a22749f491e51bbe55c49d89355227642d476a842129864a549ac900321c627543b982d92afe52348ca908123cd37666868fef24f658c43a595d92bb63b847928f292b4a258c44e962d266e4bcc6ec91a1243a3ca473391e52c5a2a6484b8e631cb637d46fd8df91bee421480b906527da39a4828957f09b209e467f91ad1e9e2a4cb40521da6aa44ec85a9509298541beb0095772c623fbc7e8866b0ac61f3c5e88fc71262126c8ce918f244e50cca1f83eb218a5e2c9769027206a343ca61844b255e4dac907906f1eba438c79f8c9129665014a958f53280223b490e8d931bca258c9ef9373260e0a0435589bb27e14876ab195f71466481c22793a4ae2f4b94b8b903d20b64d14b1895db035e465ab8bd0e71b6a462c9d98db91b823f0c7de8fcb233241ac84b8ce52e2e29ecbc58fd12c6257647708f251e523f648d0919d243a192cb86571799ca37946dc8eb11f7a3f2cb0096311fde3f4480c8d930cd6158c3e78fc71262126c9fb911d27f650fc0ba971720fd4d1653d8bb71cd6398c72d8ebf1f863f2c7f78fd11b2619ac0e49169158a07bc8b28ffb234e4fe4883864b29564d649a88e690c46176480a934523864ef4b448f211c164eeab44d3d92b33382cacc5345835e4f7ca8890c321ba4d1282dd03d1bee37946de91dd1b7237047de8fcb1c0a58c47f795ef0cee57dcab181af232d39d6afb95631bea37e4802887d202a4dfc9f655ef9b2640f46f2950b0806528c94095eeae1b3b549ac5717973e28dc0a8971721922e548f48f552a315c666728fc723a62b1424d9227231e24c484b844b255e483c83a90731eba4d4ca028c6b02a23d4ca6552ed9bca47846c98df7202e41949d88e692ac61244afb90090cee100ca855601a12e3fa47338e631cb636f48ee8dc12bb2381476f8ee31e525694ad49035208258b48f28a33298655fc8d68aa7089658048d7578b97a25e2a702cfe91bee5764aed95a9199e19dca8554698bb2552aba2d0c721ce399c7318e5b1b6a36f48ee8db91b825764aed8e7b1e3e3ca4ad2811f2c5a4794abf814d20a246b47a78a932ed649ec3339745030a1f1c3ff93a517320aeca3491151c095d1690d83c909c64c82702d52d27255dae6fa8df9203240549f651a19d7e45947fd95710c963d548d05337a19a0f24229921b235a06147a787ff26b25bee88c93a4a763405c83293df092239a2ab8cebf158a45947fd948d0c96427c8d0d3590c464f6283fd09720d637d46fd8db51b7237047de8fcb2f163f44b1895d92bb63b847ec93e91262474c6ef8ac5280241fc99f578b8cd61f3cbc59168aee337dc6f28dbd23ba40f4bb8903d21ce39ac7588d91231637947e18dbd233e36e46be8fbd1f96465c0d78bb52bb6509ca149631243e3fbc7e88d6b1b2619ac2b192eb2cca530c22593750a3a36dc9ac5771a43219dc8fe950aa43357dc8cb81af2ac536de160946f9cd2404e80a9012accb306ca8b5359a6ae0fa49ac52eba33e43640c287512436400c53383c905e24baab80cda92d1a5bdcadb8ea510ae3f0c6be91df1b7a47749d991411b823ac472d8e631cce473cb80840b270e5994007826124fe51bc8848de31b6e3c5c76f8f251e3e3ca4abb95a52d5258b4aed91e5199e4a44873971107ea4864abf814d2ee136de6f188572d1a3a9420593871ab6436c6fb8eb11b224ecc6e0961b1b6e462c9d99031206a40f4a61919904020c049274db79e0e46648fe950b00ba18a4a279196ae035bdcb4695b71d4a215c7e18d7d23be36f48cf8fbd1f965c046db91a11bc6430442b8dbd23ba4ecc7588df71fd255c476f95772b52451caed93b1199e5aa48cc9291207a5beaab8cdf71bc63ac47e288571b7a47749d98db91b823ef47e595d9298a58c47f78fd10cd626149c1800f1ff64484ab893371e0e46648fe92c4a66f4eccab889851cc6396c6fb8de32bee558c0d78ccf2a164cdc80b91e11f72466484d96692afd4cde9d99571130a462c6f1904900ba18a4a27933720320174314944f2ed6)))) (q (q (ReplayFast.packedGroup 6 0x46ac7e290631d4e286497695532ae207bc84688af1b6e4d52b82ce7b1afa49fc8ef8de52aea439cb828dbd23ba34346c995ef0cee4862b82d71717a21f3c7e391d30f9e425c7e18fbd1f962b149e18ea720c634346c98bd11f8e46f4b828fa72a76315cb048e68ae0b4274753906b17a23f1c49891f5233a0fac8de90631b7a47746868d932e0a54ecac58c5721aa39a480a84911bb2110498e8e2b263544ee6de919f1b8635f48ef8dbd23ba3ef46dc8fcb1fa258c493f8de52aea481c89d921d20c63a9c50c955312aa54f4a9b909d276236f48ee95a51e523b7478f8f251dbe3b8478b90e71f7a36e47e58fd12c6243ec6f28fc3291a377c7aa8f4f28865a0c86683c927362e3c90d5683ad06418c7538a192a6e522486d8fbd1b723f2c7e89631218e4eccbc28db91f7a3f2c7e896312bb606bc8cb5785abb658b48cc8b27235a425ca7790dd21da45d4bc2894515a2486ab41cdb1297d44ee8738de52366258c8d092951f863ef47e5913b2d063a9c84e8edd1dc25c7c89d8f4f21015a068c594bea43b4ecc8a08a472cf1468668785df1c094206a00875aa52b36e46f2930725ea364c3a58db512a544ee86683c92e3e5b4490d571f9c1e3c9456a84531f3e56a2903cdb12bb151beb8b960197a25dc63e78fc6a2fb2f447e353b19f863ef47e5893123a64ffc8318ea7143254dab8bd3b323325c5ab04d0152e8b12449ef51f59e923d0ca005571a986462cb8bcdb1245d5c066d497012dee35f48ef93b3228236f46dc8dc11d623ef47e58d91239e462c6da971724fe424c96781f5001235548e992752ae235f4b8b927f259e48143258d5524ea0024a44947f22ee474c49081f521263bf47358db51d6236448c58de51f86477c6de919f23ba36e46e08fbd2d1a47d4ba296312bb2576c7708edd1e5256940d78b272c5a4834a6192852c123674a468f4f266e114c8d651f5a59e0024a3f848d124207d48498efd1fd2399c7318e5b1b6a3ac46c88de51afa477c6de91dd1b7237047de91f52c625764aed8ee11dbe3c9476e8ee31e525694ad48963164e58b48f28ad5266e50046ce924b12a64ec497994032162299c81987ab24361ffc58791ad2c2a4294856957f2d1639a45ac917ca3eb4b3c6aa92751ff60024a3f9205091a24840fa90931cd6399c731918b1bca3afc6be91df1b7a47749dc93b31f863f2c7f78fd11ad6364c3358563246a45548cc91f51b2635ac6f290e72ee25804a6190e71b2651bc6c99065202639a2a37cfb91d1e483c957936b1eba3e44a378f55280d47d68fa92350ac619ac6c992cf1aaa49d47fd800928fe4814246892103ea424c7358e671cc6396c75f8dbd23ba4ee4bb89045206e3e2ca618457255e483c7ae94b32c2a49f40ee87ad2afe47acafb920715aa15f4b8f51f5a3ea06bc71651f5ac02558ca618457255e4dac90790731eba438c7c894b32c2a4d5493e8f5521aa51bc0ee87ad240e47ac2be91f52cd155c697295712c625764aed920d035e530c942919919ca3f62ab8d2cf1aaa49d47fd81f52126462c9d98fef1fa235ac33581c922aa3ee48cc9073268a57aa83fcce52ae551a6686927a9bb31244a0c5705a19a2b541e48453295e486cb6891ad1c1e4612aa7c2852795596e533965aabfb4dcc98390b11826114c3d5921b0ffe46b2af7cde52bde301c06c93732bfa4a6403a5237889648328d9d5a51c1e3ca47928fa723123844ad491b323c95c6681a955eabd7530c976d0372c014d1622b92aea41b3b8c76f920cac13258c7718edd1e3e3b7c73d8f17218e424c77e93b31b724664a779609268a49ec92590cd0792114c90d96d123594d1686393b1268a500c80a92eca68b431c9d893df28061244976560999e6231487652ed9cd21c1c16090a926a22a4c87657459bca3f0c8cf8fcb1fde3f446c99235030a486c53383c925e6235ca139429243e4baa99bcf292c5a377c7a791ad266e33648ba53379dbe3b8486f89450f561f1c90d51f5a4da51743285601a50a59945da546fa55e4dac83a8f91280e552c419946eaee340a481390372986115c957936b241e41d48398f5d1f224d54a0390d51eaa552c86b88331cd21244804905b903a48228aace7b17a24552b8bcdb51d6236446f28fc31d7e35f48ef8dbd233e47749d98db91b823ef4b4690c12aea439cb8b8d9d20b65c5c6ce8ef11d7e37946be90c12aea439c7338e631cb637d46fd8df91bee36d47588d9123163f0c8ef8dbd233e47749d98db91b823ef47e5968d2ee2466484b960120de58c4aec95db1e5256944b1889d2c5a47948fa93371f8636f48cf8fbd21aa0b041fa843d1cd25d148015337a66e492c4a992ed25e642d455389bb266a530a976c9631bca4ec4979935514ce459490d864b030a4d62b00d0971de23b9c8738de51b7a47746dc8fbd1f965804abb96311fde3f4433585630f9e2f44bc58fc71262126c8ce918f244e50f4a1f92ed206a530c225936b255e1eac9078f591e7e41d47c794052c2a5824a658ab32a95416e972905b268a58c4aec95db035e465caf5534594f63f2c7e8978b233240f49a2505b9b7a4b946fc8df7231637947e1919f23ba4ecc6dc8fbd1f965a3482d919919ca5804abb96311fa219ac2b187cf1f8e126ca1f83d714be57ccb8c900314ce530c81a92372bee558c112803d2a9d57ae7948f251dbe) (q (ReplayFast.packedGroup 6 0x53644739306adb74d745989364a3471a748645379a0721b5c9c8574fa34e4d1a712cd931bca403480c90490f3e40fc6fb8df92a16100c3248a8b250252a4804941b260e3894817525182fa2dac9285455a69a2cc49b851b3a9ee1a4c7c59500a75b28ac248931ea2cf3a9c8338c572aa5568e82192850dae513c6059390a75743548cf90d718ae39a456e90031c02297c9d590c3268551d63278a5f25ba51d4007573b83764c7ab10d03f2c4156b67318e5b1b7a47747ac8f611ed23d74acc9293277a55c4ad691c2a3433ce49495623a07e588ca854e1d9fd21ea46fc95f71f66558c0d793ed1c3a5442bc0cb8f2725568660d9285266a507c5da513ba07e4034753906d2106589c50c8c57227639a27cccea7148a4e0c4948d5b1bc640fc84e8dbd23ba3e647538a451bc640fc8068dbd23ba41b484196271432315c7348df722753e668fa94011ea63d547a78f991ed2396c73190f521e22444acc93bd235a470c0268e069f33463c522923f2886347411987aa9c0f06bca8855999f76566289dd13b2c4307340a4950b2c4256d289dcfe90f5257dc7d9956320aa5daab80cda92e024afc89d8fbd1f9659ec6dc8e071cf63f447cc8dc32aee35f48ef8fc32d1a48746db927f2b42425cbc093d0ab4355dcad08aaf2f024f42ad0cde3213a3b8476e9063252a3a9c6de919f2b42566c7e9938325524ab4866840b0bd2486c8d091212e7640f49728ea720c64274ad195a51dc63b7476f8ee11cf6519c7fd927528da421c7dc933f216a325c86a956f20064a4c17890e305c6459ca9d8ef31bbe5cc45a093ad10320cd47d391b328aa58dc8d6573b9b6a3f628d0cea7213a54e44c593cc9c0f35f48ef968d1c0e370c8498db91f863ef47e58dbd2e0a481c8cf90631d4e3eacb188fef1fa2261452291a128de589c9c197172ae2435c50c854318ae24a46ad800f04c2306c81b8e69286a4454a1c911d1ff644448849495202a3ee499f8fdb2592490c85a8cdd1d2e435485f8a2925ae5cec97284912e9d381e6be91df2d1a49fc6dc8fc31f7a3f2c6de9705240e467c8318ea71f5658c47f78fd1130a2914783962727065c5c86b8c57001e39a47fd8e072e0a35ac9bc908d25da55c29bccc571cd2405481e90631b7a378c7dc90b5115e55c426a8c1b250a2ed40d4944f2532507ca0a850115164cd48b097192a1a408449a9378ac7358e49c156ff9d4a102c7e956f39d4a566cb1cd26b21265a860048fdaaf0355dcaed81af232d4f4687d93b3233236c4a5f4f99a4f235bc6ba8f98ab37193c7e955a19d4e418c84e8f291dc63b747928e7b1e2e24a46ad800f2b42489ca219553280623649e8959aaecb5d94004573b8c9e21f49c9930f1e9e4b7c5f48b951e8e4322971cf53104a4b8a703d0151ad65c142488e07211a4bb4ab84e07a07a418cac58fb921aa42d4457957109aa306cba7d285176a06a4a0f9415266a408490452bfa81a50246be91df27664504523949b1b4636fc8d5966b2aed526ea6a9577281656aca6054d5a76645046d8958ca27736a4b808fc32d1a59ec6be913b23be53546e18db6a9ab35f48ef913b2d1a370c6dc8fc31f7a3f2c6de92072e0a58c48318fef1fa235ac8d0971729aa5c148d097171b2636f48cf8de51ad63a9c831909325da55c419088af1fb624846aa95531ff6435c62b93551cd2435480a84912bdd535697281c928de4bb4ab84e719c4639c41f788e71bfe526ca6a55fdab4a3b7c77095fd231e123491c52239d1a4d52a8dce712a35527e8c787aa9ce71b0c02695269b6f55dc7948ee31dba3c947708f1721263bf490e90631d4e3814921929527ae4f649b1944b1b6e513294acea70a863d54779953a9c0b3a9c7718edd1dc23c5c77e800912423554a46955328063d546dbd5452b37315c98c5325915e4d126ecd0151bb14de6727942121ae315c73482250b2a4de47009324a8df424c19088af1fb64ec69158fb8abdf404c804905ba052416ab8acd9323ba379450c8c571cd240542488dd927be34249838ad52ac657da8d0cea720c6424c77e906b0f9e45f4498912123a647d4aa98d552f0a150c92193d4acf70aa43c993b5275e3f84ad591df1fca48ecb3d513b9b8644ec6be91df24fe3794b4695751b7a4b947e1919f21ce36e47de8fcb234236f497290e71cf65c1475397151cf65c148318d0d1b2636f497281c91f86467c6f295ef1a1a40640e48e7b1b7a477433b8d0f1cea57dcab181af2762474c8cb946eabdf57bcacd971712a2342484b87cf28a245f4b8c91d32ae22b144579353200a4054a0c825d12a2258c8ee8e5b2ac63e846db94daab3734346c98e7b1bca57bc98396ed26e65c5c91790b1182626ec3e7917d231657cc24d943f1bf2566a8d0cfd12c62481c90e915d1b7a47746f291a12366258c7029294ae1b09f48b7571fa5c205d48645555a03a5552bc2cf571eba4f3ab97cf4f2e5d5a0e7059742a2bb3a9cb8a4e05ab4a3ca487d93b31b623fa4702962d297e56a4818903d1466320c8cc91ad22ba486ab8aca19176e5c52b04c175064a50fa6dbca332bed51beb009716a76357dcab18ea720c62b14a9b933f18ae426c734937f2ed55c169d991411f8a36c48d5513b9f865a3489d8d7d24fe477c7e1968d1cf6370c6de919f2e0a4ec4a378d0d1b2635ac73d93b32282379481e95ef0bbe) (ReplayFast.packedGroup 6 0x4484ab891671aaa40e47348fdb04ba1aa49e68ddf1f4251649f5930712e640babc6d41927c606a4a2c8ddf2f1a5c5c83590910f9e55cc4989121280235543548fdaa6f700f47f593351c6a2a8498f5495a6d24c7c85a90c5287d52ae73485052955504ea0a94131fd64cd40498595154238049698e4caaeb3a949d9957503ea430477e8ea50ac6462c6e093b30c9e1e6cacd8fcf1252356c130919922225254821911b2a025df483c90952986306c9428bb5289e507c3149335117642d46a990db26ea400c7c594750fa64deca005575a5ca55d46e09043218235ac7168bb5289e5074a11862900da22ec06e86c30e8a4c7498f860b1c62599aabad19923d70c048489282a3f3354c888977d29854dee7aa8f4f261d5d1e9d9968d1d4a5e3c7358e671cc6396c6fa8df91bee158c80691411b023f0c8cf91dd2e8e3a942b18dc123ba4ee49d9937b03ea3bf47528563201a40648c593b30c9e1e6cacd8fcf1252356c13091992222410c88d95012efa41e484a94c323ea306c94294b3035e2ed40d4944f283e506c60593351fd64cac85a816726ea3e2c8fc91eb1ec249f29bdd2e525d640346b5904326f6382c821900d285228acaba8e2ca6f706a44de896b250a4deaba3d27f207e380c66784031516558ca5194971c5a4664894830125ca588cada90d5188e318451590032bee39a420587070ea24b74ba3934ea2531f3c8358ea50c9e1e6c96e8d5b001e09848909139225e45cc83b91f51e554dee9959391188e367a9c6d043201a50640d48e2ca93352645454f2b84221c8c0168f2b1ec23da4acc90f5277a43c4a5d91c31222333c8d6814d2a19599ea908278af1f158c8a08d811bc6378493f978f23314fe601e85951fd54bae8cc978f8f9e0c048489264a853410c806901928363934716854d2aeb513c605932aa7c339ac2b1900d276645046c08dbd23ba36e47e18d9327c2364c6f28e6b1cc6396c6fa8dfb1bf237dc2b18dc1276645046c08fc31b7a467c8ee8db92aea2f543cf927f03ea5b0c8cc87cf21223f6c004911123a651fca7994ef241e3a3433993cb25ca2494a1490dd1fd21ea4731919f23ba1aac53389bb2436061464f83e32bee3ecc87a90032ac634b492381bb01ea4fc2a14d4291fd21ea473583c908a6486c0c28fb3295e3c4c234978ea8534bcc46b9429284e487aa14d1dd12c6235cab1942925d657daabacd931bca396c6fa8dfb1bf237dc80c918b276645046c08fc31b7a467c7e5968d25ce4664aba87cf2186158c6e091dd03ea42447ed800912421234a3c91d328fe52149fc910729e6483c746867326ea4b9424896671cd21d440c28707237643248f48b6d22a54f869ef93e12832558ca13942903521924684921f2f1a46643e7938d17aa1e7cafb927f03ea42447ed8009091a474ca798e8d26f54e363e78de51bee158c7e1919f23ba4dcc9838a672436380c93f81f521223f6c004848d23a653cc746867326ea4b940c28ad52bed4dee339937525d64b92ad7d2e52be619ccad79572ad87364c6f2900d203235ac82196c3253a506c9bd8e2329b212449c6804d08a639343618bb5289e1534a0f9425181601b49b493211c6a06ec7f58d9ea6f7410c3cf8bd51b2637948069019281e4a74a0d8e2329b237fc67f804d1c5a1b0c8288bb528ba50743d18abb04f24dec2fe8dd6ad8706a496a5575a4fe55d481f950b080619249408ddd260e388c00d94d8accf42446c98de51fd21ea47358e631cb637d46fd900d203235ac49296672d860b943eb9563250244a2b61d287265640e482396c3298546d68da9688a34724dc8d182b6a9b7398c72d8df51bf63f2c7de8db9240e58c47f78e251b26379480690191fa25c146de94db17aa51846fc8ea7213a3f0c6de919f1f7a5ca4b8b906b212219cc97284911cd2419c62b91672a7254f4a9d89212efa490c7ed955d0d525a7aa30d46128324f8c0d494592f1a5c5c33992e51c162aec3d1850f29ae33fc66c8453263a375c2a6937aa9b73f2c7de8db9240e58c47f78fd11cb637d46fd8df91b26379480690192e0a3a9c7e18dbd233e536c7e58fbd1b72481cb188fef1fa2396c6fa8dfb1bf25c14753909d1f8636f48cf92e72e2e41ac848867325ca5c5498584911cd2419c8b395392a7a54ec490977d23c6490c7ed955d0d061aa4ac89086a9b750649f181a91a125164b9593071bbe5c5c866867325ca5c5422994db1c2e3884a2d90392ae25df4004892128f25204961578da0864b52b4fd087252a5642b94d0c317aa396c6fa8dfb1bee364c6f290191d4e36f48ee904325aa06bc5da81a928ba558ca0e929d0f4657dc6ef8e2329b2286467f804d0d8609e453385fd2436375c56890e72e5224da961d167214224daac8cef31eae3d0c7bc52e79b263794806901920865cac0d4944f281e4a74a0d89511816388ca6c93072656114cbacc4971bfd44a6afb8ad5260d4c2e72d8df51bf6364c6f2900d203235ac6de91dd124a599c98582e518161f5c4de956328b24a0489495f6a61742447f487a91cd6398c72d8df51bf637946de91dd250e4cac81c90472ae20c84b61d6c31bca4a74a6c8cd908a64c1c46b8075284a527498556c39a124c1c56a84532bee52bc7d9957f1e223c4cb61978faf1e4612985cd9f03764c82b33cc61099a57dc98389632ac55cae82192d4a253))) (q (ReplayFast.packedGroup 6 0x4db47d7822b1f614db684786232a5e4db29a2cea50f36566c4949435244e463c130800f0ac63f0c7e5844b09ce115c9a2936b26ea58249078f5d1f224324a3b8f79104a449a9bec1a90c92243432992852a1e5444a8694c321720ce44dd844b09ce5824a1f93752436431486c9317096e4df2712d3b3228236046dc97011f7a3f2cb469705240e427475396311fde3f4480c900d1c4a3f2c7de8db9240e58c47e88fef2d1a5c1475393b3228236046de8fc3148a433c7e58fbd1b72481cb188fd1148a3fbc80690192d1a5c147e18dbd233e4dfc7e58fbd1b72481cb188fd1148a3fbcb4697051b7a3f0ca6d879b25ca378c81f9049201a4064b828ea71b7a467c8ee8df71bf2396c73191fd2a1a542c8738935232e48640d4944f28ba102c50c9415282e506c6058abb270e54746ad910d2aa6192c8339351273639a486a85ef092241449b4900325a63eb420988a30afa1b0c67f9338a9b740fc522968d1d4e3f0c6de93831ab6443488e864b29b65a347538a451bc640fc8068fc31b7a467c8ee8df7286241ecb138a1918ae39a4b1095f72ac606bc71654319f8636f4806968d1d4e29149c1800f236e193ca368d5b223a24a488a9435244e40648ee90b71f9650c47748f490d5223b43e995ad1c3a209449b8b951432150c62b90c9288605d49c992e1268629bc47c93a69c3b1f4c47686a91e923ba46fb864f1d4e29149c1800f236e356c88e8929222a50d4913942d04c2378c81f9049216e3f0c7e5923f07ae50fc85a9623039a387450c914d11da3d247748d5b223a24a488a94351d4e28643ac978121914536b1387591ef2421483990c9229a4e4c0af84ef2682468491e54319b7a4034b468ea7148a4e0c7318e5b1bf224a4a18922724d6356c6f1903f218242748cf91dd1f3242fc25f913b23ea50047a98f552b423d647b48f5d2f0a5664a7f9067277a4dbc73491c3216a2e1c172900315ba4da2ad0c4bf217e48fca2183d711b250fcab890b52b41536e97294db1ea6378c75391dd1bee47f4a86950b21ce24d490c9197081628649a8939b289e24dc86a85ef00da430c80187452e75536e6de968d1d4e29149c18d5b223a4fd46f1903f23ba536c7748df723fa5434a8589352432102c50c9627126e419c85054dbad1a3a9c5229383221a192c1308d5b1bc640fc84e8dbd233e47747cc90bf1cb6398c8fe913b2a1a542c8fa9401126a3d5490c9197081628640d78f9723863de49de9598a6ff5c5c3e783011bc640fc8248ea71b7a4774932938320f6422c84c8d5b2aa655c450c8c5709aa39a4b108df92bee4dfc9f69562a19f49fc86783010f363a3c7488e8d2e2e4b94a6d90431d4e29148068dbd233e5cdc821900d1d4e467c60d92851f6e1b5c5218bb524b2507c86a8a2b09824584734900321c6459c6ad8921108a1af49c3934d0816238c8d95737aae20c84844977d001224846aa911124d6459c93a93871cd24d1486688e314561244839921b24b254ec2bd87d7137a435ca1094a5282a4c6c7289736a9b737dc6fc8e6729b6410c8598ea7233e306c9428fb7176a06a4a27941f28425054314806d266a3fac6a990e320063804a2a900d1456124499592d3117638a471a87e32601515673491671ab6248442286bd270e102c47191b328a9536eab8832121125df400489211aaa1234935947f291249d49c3920f268a4dac44b95ad20ea41ccaa98543131620eca21816b190a4e2ca66948ea19f5c147e58fbd1b72481cb188fd1148a3fbcb468ea71f864e0c4948d5b001e50dc8909167219e536c6de919f2e0a3a9c52293831ab6459c734826122225df4ab890b3201a35ac6f0904318364a145da944f283a507ca11806d275a3a9c522938304c24444bbe9571250a513c60590431b7a467c6ad91671cd2568c92c93490c9e410c7538a452706003c8db8d5b1b7a37346e4908320f64224aa9957118364a145da81a9289e507ca1094151816458499a92591c9e40849d55083827637246e6864f218e410c6f08ea7148a4e0c1309111001e46dc6ad8929216642746de91dd24863f6c8f1832121ce55c460d9285035e2ed40d4944f28ba3e9ca0f9421282a302c44d87a322c24cd492c8e4f20424eacb13908323ea452c6ef8f551e9e510cacc91ad009a4c4c97f8af9219a0b829a4ca2b25c94eb66fb8df91bf64cd47f590b51aa6438c8018e291c6a38bc13c952121964eb4522938304c244444949439230651d452f84bf26924dc4a8085ef1f1653da9d6d3ad25c9536eb8b87cf2ae538967d58de51b26389493f94db276645046c08e2524fe364c6f2900d2d1a3f0c38596ed12a2342403a944f2832525c80693792ae2422422b83211d4e36f48cf977d001224846aa848d28fe459c93a8e6909224b94bc686731d1a3a2cb8b934526d6483c82190731eba49649c89553188e150c80180d128855e369bc95712f1a430c6de90432b46544492c93912ae243745b190d5188e5df497290030012297cba7578daad65c5aa6dcdfb1bea536cbc694db1cd6398c72d8df51bf63f2c7de8db9240e58c47f78d931bca40647e897051d4e42747e18dbd233e477497397292e2e41ac84887cf2ae624c489091f51aaa490c7ed86a9279a377c7aa93e923694b9e72d8df51bf637e46c98de5201a4064b828ea7213a4b9cb8b906b21221f3cab9956b1262) (q (ReplayFast.packedGroup 6 0x5cac42b8ea52196466499b927f207e378ca8581cd2a1a4fb4ad490e708165c449c38929244e5b0c89c85052afe414473456c3a5ca435480695772bb6047c44e82e51dc63b7c9b490b52d86467ca0e8d531cd20c4c80156c3a986112c84592aeae57333c0d789631e523ac46c8962d1cc6396c6fa8dfb1bf237dcb7b8dc12e02403476f8e7b2282360485b95b71b264f7cb95879f2d8649fc8cc81f521223f6c00491d328f6578ab95cd931bca3ac46c891dd1dbe45046c08fc3233e5cac701919924fe42440fa95fd28ba4b92af3ce252aee43ec9d991411b0236f4b808fc32d1a59ec90e909d1d4e36c46fb8df91bf637d472d8e632bb652fcaf393f929b255dc87d8db1297e462caed811f113a06bc6fc8df71d4e3b7c6de919f276642dcbc794c320724a148cc90912e8e381497292eb1cd1536693f91dd1fd20734ad48a19081640fc6fb8de32aee576c667950d21ce40348c5811f113a06bc1728ea71dbe467c9d9919723325364bbf88b725ca52649b48d5320065074a118e68a9b347747f495a91432102c6fc900d203255dcaed8df527da40cc859811f15320b94753909d2b4a3b8c76e8edf2986422c92788b725ca52649b494d91e5258b46fd8df71b6235ac76e8ee1092238e484590dd19b2587caee91ac9c734c7c71c8e3103761e3413c8d9f2a42529c3c454d99cd2419ca6c53f9a01a40646b78fcb1cf63f4476e8ee12282360485b8fbd24f237946c9879f27d24f7c93f8ddf2d8650049fc9198abcf55dcaed8ccf035e0b9487d8db1297e37d46fd8df72d1a4874753909d276645046c08fc32bce55d48c58ea7201a3b7c6de919f276642dcbc794c320724a148cc90911c0a39a4ba392e514564caaabad27f207e55d2af3cccf035e40646b78fcb1cf63f4476e8ee12282360485b8fbd24f237946c9972b1c064fa48cc927f1bbe4244af356079dc63b7cb0350cb835e37848218e2ca66f07d477e8ea510ae3ca4b1691dd2b4a3b7476f8ee121225d1c88d92e5001249aca3f948d270e3d3c86691ad1bce4cdaa2ed2390012474c8fed4f32eeb0f94a77542386265c6aa0ecdf91bee4baabbfcfd3249e5dfc6ad54d9a10e54e2a4cd0d514565c6c73452eb892200f49bd8e291fd54fe684895e4aaeb378ca8557478c9e5d1a702cea7213a3ca476e8f251dc2419c62b8e0526c64a5492193d6ae8f424445b924eaf1f3b8c76f8e7b06424224bbe8d5528ce49d49f0d293255e0394a9a4e25a76645046c08dbd1b725c047e18fbd1f965a347128eb11f8a575ca62963123163fbc7e89019201a158c6fb8df91bf64f847d58ea52f1e5d1c9d98eb11f8a53147e58fbd1b724504aeb96311fa23eacb468ea52f1e398c72d8df51bf637e46fb85631fde403480c918b1b0247746c2957527f23a942b1918b27664bac8608d85218640646e090432932410c0fa8efd1d4a158c7e18fcb0c9e1e6cacd89291ab60984a1a911d2222446cbbe9079298647d460d9285176a06a4a0f929d266a377c85a8d53172a4dd480183e3219152669728491124a5264821900d203235ac94e941b29b2393471686c319fe15345da944f283a508c314806d04f222ecbba9520a93306a471653f9a4fe40fc0e693f9207e361472d8df51bf637e46fb900d20325264248892523fa54348cb81a928ba4a74a0d94d3029a5362a4ccea51b824b94327879b2b3624a46ad9435223a52646c290c3203235ac94e8ddf1c4653645ca8cff1e8e432471686c321962ed4a0e94232ccd52660d48e2ca7f3466483587cf060249949c19077211642646ad800f04c2530c8fa912122e6437479592e5092224949fc929d28365364726803d0b2a05347f594992a194fe6220864915561ecca8693f9007a4cd47f58aa11c6a1654990801b1f594fe66ee946327de4fe4a6955759b0a396c6fa8dfb1bf237dc80690191ad637049d991411b025a34aba8d851d4a158c80690192766503c9758925092240348219429035226f4a888b632655503e752918b27664b94327879b2b363f3c13091992222410cbbe94c3250a06a4a27940f253a506c6058e232eb24caaabad27f207e588c70181a308061924545941f284a3774a0d94971c4656d462384971b3e4fe47265747ae8e55d493f903f22524df40e6903f1d4a399c72d8df51bf237dc2b1900d2032467c8ee91fd2a1a439c8cb9219176a06a4a27840b283e505ca0d806d270e5474494910d0c96504c43390551cd21c1c9a8939b21aa0c4c0c2931f20060bc490d54138ac61b0c3a294132986112c27393750ea2400c260973aa6fb46643e7830125064e0c845800f298644848b990dd26fa4374b468ea50ac64e0c49481cd207e399c72d8df51bf237dca0b941b2a3a382c01e94131166507ca52857b292a15345158e4ca6fb1104555937aa25336f47588fc5298a3f2c7de8db927664504aeb96311fde3f449f08fab2e8e3604b468fc31bee37e46fd8ea52f1e55d493f81cd207e398c72d85632316467c8ee92e50f36566c894892923324df47528fcb1f7a36e49d991411d62575cb188fd10f36566c00791b71ab6441c49494371f8a5314bc78e671cb637d46fc8df71fde403480c918b1b7a4774a0b941b2a3a38b40d78bb52ac6507cafb934520aa52aa9a2cea50f36566c494943d244e158c6de8e190d86504ca61844b09ce115c9a2937528ea) (ReplayFast.packedGroup 6 0x4a066f28fcb1f7a3e648a78fd1201a35c48ef97011b3240646fb8dfb1bea4a04ab18df51bf637e46fb97050f9e37947e18dbd233e47748068d9920324244ad79091213a41ac8cf91dd1b3234247d094191bbe391472486dd00165d0c9728e6928ba419c498912123a65e149dd93d9215a029cb9b55afab5e2f54afb8fb727c65064a2c84411bbe3914724974319e6478c00491d322ee45648fe90dd25ca45fc90d895d252d56be3e78de52e0e4c1c9b992e502d242c44dd86732b5e55ac85a957120724cd49c8945318154a0693f879f1c06100c9409258a6f33f2c7de8f99229e3f446b891df1b7a4034b808d99245e4cdc38592511a1201d493f9419292e1b749bc92e52ae244ecb8b86732ad546ce36e9008a69b24c489091d323ea5e149ec5161a6ba4d943d891baa4b337748048487260d3ede8488df9213a41ac7e1919f1f7a1b7400584a725ca39a4339945d20ce55ac498849b2242474cbc2955d27764f648569402ae6f0774aad51a1a08637947e1919f23ba35c4b808d99203237ec6fa9563271a1b7400584a725ca39a4ad0929917aa57dc09a8505229a377c72284872e864bcc6648a67243646849b7ccf329ff4d443b99177252d4a666f2930726e6121c4dd93eb2532543aad0d04312a2513c716513ba66e2544a27904325a93e666b891df240d46863cf927eaf0333ccb56514da7d64a647164f938cd601dc2b190971e0e1f3c8978ee70936463c9ba8f930f554e9eb539384ac43258c6cd96209c3b258c8088d9b107237949ef9621a7ca2c349835431a0c651bc9429570aab3501c7889558a2af365c1949156a45342349145339a126490aa6dcf6b224e3d7c35290f31cae43c2908d1f51ab54e264c290632a6e554c93581ef271247b67498fb8a45322bc7dc563b8bbe58ea7d7c4ff1f5e43ce8798e5524513ebe72f91ed1f5d48667bb8f67224e48649084eaf9ab6441c494943726ca3abc9ae537fa2e61c8c8d650cfa122490a893c4ff12223ebc8c44fb1a12245627d7ce151f764792b80d701276e571c94756f99bca4c4c6eb8ddb2df14d169a293a4a92b40dca4a536d9f5a515c31454759bc206bc73952618f8e4982a55c1af23354d169189502a92b306c94654a59e9e16ac96f573ba0ca42dc16091d6a827595c91d565b9bca596ab63cde5219a1a74b63551d8d861d14a9352199cae397cb304ec79d8e36f48cf53e1a85a489c9f0537d827602b4ae85129a97a31748a357599dba3b8484f8f55280150a688493caa81f28acb0951db9dc63b7c770918f244e581c9498ed123b55a6e8f192432d35389676f91d32eea3892b33d32b188e4e42abad0431c59529e6aa8ffb24ea4d548399324ad771354b5d955eaa432b14ac557639d4e2864bb14e318f9e53caaeec66b259e48ac8b45763a0c65d8ca9c4e399b7a4b348cf514fac6235e48a75423a44e4dac1e58f3ea5d73784a884f3fa866489ca1f936b1e7e54aa702cf53012a24daba3d0e7264d53669668dbd233d4fe675a8eb32c623f42a2ec7cf2ee957f66f1970992c6333cb8455e3a1223af475d81f52c623f6c7e880090f9e474cbba4f97a19a2b44b635567aace43eaa9ac6832a9554ee153875126e9495e92b9238ab8f36f4966919eae030aa43c993b52e0234e452391412766477c7f2923aab7f0aa43c993b52b7e571c8ef52959aaa3f6aaf0c21128095c066e19700a66f37946c9817d0e164dcab75cde51b265baab80cda92e014406752864f116e440496e571b9aaa3f6a882c96305ca4f7caf3d307099a4caa712cedf1cf6474ca3d91c3a0ba55cabbad0912ee94ef69cd93511daa31aca1f567f9a3a59fa879cfa70d4a13fc8c490f3277a3d8c7b58e5d2385360669691592d1b4674a6452298d4a48a2b80d70123be35f4b7b967aae035c047e18fbd2d1a36e49d98dbd228247748cf8d811c4a39ec7708edf1e4a3c7c7718f292aee579c8828eb12dee36448c58db51bee37e47f495db24f606bc44e8ccf164e5b0ca8491992986422c225971b10ae3a9499b927f207e378ca86950b21ce24d4ad4840b2e224e1c494800f231e489ca1e91210f564abc94994ef0e8e06b47c7952eae3742dcadb8de52e36422c76f8e7b2efa55ac00491d328f65782b8dd08124fd4416af38e252aee43ec6de91dd2b4a3ca47718edd1e4a3b7c7708e7b276645046c08fc3233e36e4b8090b71f7a5a34b3d921d1b6a3a9c93d8db11bee37e46fd8fe92bb658b4a5f896305ca06bc54c889d199e047c8c5950929864414b61919921165e3c93f903f1bc6380c0e6950d2b52102c50c977f116e5c6c97251059f9639ec7e891411b0242dc7de92791bca1d2c8828de5208657a2882d199220a1e7cbc7927ea20b3a9c84e95a51e523b747928ee1216e3f0c70192f524fe433484895e528023d547a79407235a239c06795a9243628642a78b8f220a4e6a840c79f1c055c6e75390e72932286484e90b72e36439c6c38d8d1b1609e486f941d235a3d3c840571bac264da473490172e36459c94a953b062627142c289551ef254d47cb92aea10342049d2541d9616309c99056c39bc2410caf45509a072122ca84572b94325dfabbad7752ae5579e6de91dd1c4a5694abb8f291e4a4ecc8a08d811f86467cb80968d20324034af38eb11b22462c6fb8df91bea396c7318e671fd2576c8f28ccf164e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57dc8c2978521e246b4b8b81dd01025ab2804cd992032258c6f29373260e121c52b8d8ea107420c6d49008a10738e494793b71b523f2c7de93792537453c7f74dd99b321b746ec51f9a1fe3f6aa1bd3b31f86462cab491991bc2410cab694d525ca1e6c08b943728a64354342826126d247e4801556986021f3c8489568ac6f39146f6857d2c6e4a6ca885349a0ca4782ad1d0a3299537666ec9284a01340249db95c7251d55b636e900d1b32378482194192ad938068a78fd0ac13003c886912122e60844b0451b3a01a36648d954d5a086302ca278e2ca25b1f3c1808a451d4a225c8a2912d1ca224a48b9833f247d57d670794af2c0a57d2804d0091ae2477cb8294d51f963ef49bc914f1fa251547009716a75b39143e69314a8631b7475189851b322914b1c9383217e003c7fd943123d65c5aa18d09320c63ee485a92292ae250c45da81a9283e506460d9037203e4cd29c4cf392a5d5cb6751898521265cb484990631d4626143278117148a4e0cb138d5b001e09849fd8ffb222248949648f7f29d55cb6b96945327123dfc6ad800f27f63fecac5922514f646e4a7554559d463c1a700d0631d4635c48ef8985216e35ac5229383001e3fec91492ed2ae1416e848905a9ca34484007913b948a4b72b02cf1322a14e467889150a6bb3a8c8f55009911214548c98d7122861e4c9da923b1a724afc804900d1f86477c6de919f23ba3f2c7de9379229e3f44b808d99203235aca6a970526ba5c1475193912e0a40346de8d991bc2534497286dd283206a4bc25391a3d65c5a9aed27f209240fc6f18b4b039a37dc6fc8dfb1cb6398cab195f726ba5c5c9c892e50dba5064a5084410c922aac4de896b0f664faca868e4526f63eb2a1bcd990f36045ca2989291ab6003c1309437220e46dc888923920f641f484494c3250a06a4a0b94191cd2430c9af96052685514e5229384a6f7138c2a6937b26d24c7c0dd8d9ea7230c048358ea3213a045c7e98d5b001e09848fa912127221f3c8b9539196ca3caa868c201211647f29aecea31b324e3436e800b148a4b94734879b20ce04d4b1354d1a0863784751900d1b3240643cd94d0a013370c8068d7123be36f47e58fbd26f2453c7e897011b325354b828ea320124b9436e94190c9257bc93f935d201a366436e941903523784bc2535da3d65c5a804cd7123be5c14751900d1f8636f48cf97011b3240648048ea323d656b4b8b5009a4fe412481f8de32bde068c20186491516517ca0f94a32012505ca4b90c3094e39a499590d52f0a5c5c9ae84d5007a37e472d941b1fd61654a69535da0d6419c80c909d2ae237e48458201283647f48198931269a441c053935cabdf378c81f8df72a154c2620194a31c5956b66f090430f363a8c8068d99203253466fb8df91bea396c9c6800b094e45fcab8928518362ed40d494a3283e506c7f5859529a145fe52297652ef953566d494d4ae0f1b74b8394a100e955b60d48e2cad13072453d91689c7f4244bba912125293766a0c81a8a9ab53549db8e39251d504ea098d38a7df42344578fb6af0b410c71654d59b863f2c7de9379229e3fbca6a8d7123be3f0c6b68fab1fa23fa4b80978523725c02bc2ce9324fe3794b829063213a36f48cf91dd1b325044b8b906b212e2f443e794f31262126c89091d327ee445456297852a3e4b9419493ef0dba41246f291dd1b3240644a88d0928a2376471f94191cd2409c7d08ddf1c9237dc7339563277654348f2968921ce42b40539548a7df5bac951930725e64aac90d86772162391472491e12d064eec74b95630ffe53a4afb895d272d582601693d2a48b474c9229159005a523a82dcfdb28ef00246aa91d3248a45640169476a53f1b746cc8e49253d404e36e8d99202a1c64318900920b6404aa8fd0492e0a418c84e8d992032431ca8f92a3243658244578df92ae2555481a94032b1640cc802800b202a40249f7551f9a12505c9128e68a82f36640059015283150466f2970520c636f485b8d991ad6396c97692812ae2423445784572546486c7db92e506521b749838677232e2ed40d494272822505c6ec8e3d2a3e55b27dbc1c92c122fbc7dc52a39bca05a49514e93ae0a424c831909d1b7a467c8ee8d991d265c148498de520c636f48cf90b71b3235ac7db92e506521b748bf965b25e6486c85892ed2ae222bc22b946f06425df4748800912423554902947f290a4aeca438ffb24ea51c490794e926aa4c949b595ad21aa41d49eb930921ae029c73490152bdd4c26aa98ee71de21eacaa587ff0da21eb434193092a5e0f549ca4e93ae2e41ac5e887cf23c255aca798cdd1d263a5c498849b2242474c8019555222a50e46aa8ac52f0a4f3c9648fdb2b162a5c7bd8a2921aa4f54aac8f111e8e4344b9d9151200a4b5c5fd86dd2392486cb2d82f100ea527498d517f92a23424a279419204e4b527dbd70520c642dc6b581c928de4bb4ab857379ad64bb294ed0491b3240647228a33253a1924a8956eb8bbe5baaad7cde516d6177ca85528192a2513c8cb537985521e4c9da923b240e34e48ef967b1af953566b891df29aa35b47cc8fab1f963ef48a78fd11b7a40349d991412e0236649bc92811ae2477ca6a8d6d1f323eac6de91a12e094a068cc92811dee52b499b92511a1249fca0c90910dba4a54972912128b9) (ReplayFast.packedGroup 6 0x55a48cc8de1208638b29ded27f207e378ca85950d27d207348738ddf1c8a392499491990f9e581408b93bd0f9e1e6c7318e5b1bee181408b850528a624a40078261221a463c890864b2b9245cc9ab8f2b1db6483a9ded4531252356c0078261221a4fec890864b2b9245cc79593bd1ec63c32b02ce6b0f5252bcb028fb327224614b16802d235a45cc2dc9702a65306bc71654a38806528c8cb5665930a19ac8c590b31b7a47749d98dc12182424c8aa92cf03ea48d4aee91990012355486c90d524d63fec93a94531f7243345b6907320ca57dc9928e69298618c481b9665056a056427a9328a7770c043e78e671cc6396c6fa8dfb1bee366480c811728a6003c13091212b9245cc86e87231e565a0c7b18f211c8a4eec8e09463094e413c97e56239bc640fc8068e5b1bea37ec6fc8df71b3240646b58e032c46068c20186491516517ca0f94251bba505ca0d94971c92534cb33932b1b3e059c01e8feaa857378c81f900d1cce396c6fa8df91bee47746cc90191ad655b4a6a930925ca4e34701950d0f36430c00584a7039a439c73495f72f0a1b0c08b8505176a06a4a29941f28425094a15941b1c9a003c88690070ad22dcc8db864b26d23fac9a193571b3e431486c90d2a6933a4c75e8ebb2b6e453c9a48fd0abeb3844afa4fa1a332455493f55b79b523e629a4cda926923a4cb2b923b1a725bdcadb8d7123be571cb808eb11f32364492c949b1f6f19ac6b891df231637946cc81af12c64a3c9d98d6b2b764a8c734921b20ca47848cc92ed2986423422b8fb7238a0ca4b1592f3204e26eca8752599ae2477c6fa8de52e02366480c8dfb27d206bc4b18dbd276635b4b5c943125ca121c98392f30f3e26ec93f97772bc646629cec18505824e72a18d00d27bd4d266b891df1d263aec75e93491b523a4cb2b923b1a725bdcadb94311ae2477c6de91dd2b8e4eccb808eb11d763e646c8914f2ac649646b891df1d6236446fb8de52b8e36f49d997011b3235b48068fa117aa2fec98389511a125684a2894192332380c36e927f2bc64b927d0d00d1ae2477c7588d912ac6398c72d8df51bf637dc6f28dbd23ba4ecc6cc90192bee3e848068df51bf637949478d99203207d49f18df51bf637946cc90191ada578c8cc938d2086568400592a31cd2453490d85051bbe39140c28d172d0633ccb8553e3a38a1b74ab693e329424664a2c80752122377c72292a32d06486c4ae8cf30ffe4d127d0d27f0f3e3e8292cd49b0cd649646b891df1d623644ae393b32e02222428a906f0cd637949478d9922aa4b3c91a91991aaa06147fd921b2d124a8c8e28951289e5472837d27f0cd63ac46c8918b1cc6396c6fa8dfb1bf237dc6f2928f2766366475e92812546486c83781850cd63ac46c8918b0ac637946de91dd1b3235ac6e08ebd25da530c846844b26ea4f249e38bef24ea521495d9689264a3d648e2907306524aac94f8fb91c8a4eec748968329d225749ca506fa332580cbc591e1298629ec1609017206a47146bd941920de1924a865259abee2fec92c866b231639ac73385631bca4a3c6de91dd276635ac8499155259e07d491a919900123554976947f1ff649d4a3894c3264a3d6422b907323ca483c9b5946f26aa46141ea81c9238a404c94f8e69227a064c787952ea4b349fc33b8de51b324a0498353499fa2576c8a750059b32505ca0c8e690dba41948029354ae0f3664b8352819a124a04a0b9199269239a2b85d70b252d3e867018fa124b2100a7d0cd9912a23e84a2894571c8a542c90a95129eb33d647ae9376a86346e4b804e93a6f2370c74953799c724a3c9db8fcb1f7a36a47f79379229d59fe8b4967f1f722674a47908529954d766cc935ca10739249f457199bc65c628fcd08923f23f4a71fc3211c7d3a4eae38e92ac8f34b46079404a76b115c7db4dd59c8a379c6ea4e939d264a3c9db88890a2a464c6b891430f264ed491d8d392c8e4afc7e58fbd1b523e648a78fd123be5c146de90832e0250c493f972d28aa5c5ab96c1af232d50c6a18972d25c93a4e94793b71b523e646b68fab1ae2477cb8288890a2a464c8a18793276a48ec69c9647257e418c6de91dd1f963ef48a78fd12e023664841889d035e258c7f48de51d2649fc9f792e506524bccb15901f204e465cb8b94d19bee26ec8f090b5115e4cd4ab853ef999e06bc4b18e758392431c6f29063203239d46f28d992bda4a1495190b92ae24fbc90d4e75ae2e425c8f087cf115e45f4ab891d32e3240d456286772b1629ec73a535d86524c1a727d0272a155d566f281692ea93a4e94793b71f863ef47e591b91d25591e94793b71f963ef46d48f99229e3f446b891df1b7a5c0484196b925ca35b47f496471f565c14751909d23ba06bc7278da91ae2477c6de970121065ae49728fcb1f7a3e648a78fd12e0a4d74a6897169c9f49fc81f8de31bee396c73191972e2e57ce835879b148a4e0c6ad800f04c244843e795c923ea3cac8b95647a51e4edcb238e691cd640346cc93df21865ae46d48d7123be36f48ee8fcb1f7a3e648a78fd12e0a40640d789631bca4a8c804921b2be62f543cf927f1bf637d473193e921ea377c722848725e626ec7278e5b1ec25664b0290f1026a141468b891126de46b2727d62d1c9e141468b97772e2e19cca2e91bf2685393e72d9391295e)) (q (ReplayFast.packedGroup 6 0x40346de97011b323da47af8f6b1fd24ee49bc8e931cde57ca9dcd2e52c561a9494793b71ae236a48ef97051f963ef4adb914f1fa247ac93f8301148a3a8c6de91dd277240348d98403103a57bc9418e6b039a41ec84c8e5b1cce558ca59962724fa4e4486b94bb026a4ad2994cea31e0d4ad695a8e68abe735c48ef8da92e0a3f2c7de95b7229e3f448f5927f1bee378c751909d1b7a477472d95f2a8333a4c94793b726f256dc6b694d51f563f2c7de914f1fa229146d48d7123be5c14751941325165064994928f276e4de4adb8d6d29aa3eaca0c8de11f963ef48a78fd11b5235c48ef97051b7a5c048219309201a3a8cad6917f238a3764ab85309a4fe4c247fc942aa6534afc8319383001e3fec91492ed2ae150aea1593292ac550666f093b71f963ef49bc95b7229e3f44b808d99282626143cd92bf238a403482186dd283206a4716516daefa42248b650099ff648a2af0d06b12624674a0085a91ea6578497055b18b3e56c280fc1cd272147ae75191eaa9ab3a4c94793b726f235c48ef8dbd23ba3f2c7de95b7229e3f44b808d991b52504c7b48f5f1ed653548e283291bca407c352900924fe37dcb83928f276e4de46b89701282653548e29477203e402493f8fcb1f7a56dc8a78fd123be36a4a089349257d5c1eb8b87cf2e0e4afc8be919d07d64d742ef86771cd64aac6ef8e4b1c8a392487897431cce4794afb836518c64e7c8c2846922794d7636e8d9926ba254468494511c9e5062b83d00d0f3e5c1a80fcde506523f2c7de95b7229e3f446b891df1b32258c0d7889d2c5659149799017203e409c95f89bb29a2543cb8b5009a8ee4a3ca6a91c5276e3f2c7de8e9326f256dc8a78fd11ae2477c6de94132e024024a3b8e930d263794b80928f29aa471419493b71f963ef49bc95b7229e3f446d48d7123be5c146cc941325163dac9a492bf20c6424c99c80091aaa521495d927529d25dcc6f286dd1b322544684944f2832409c7165773a5464bcc90d90b1161e4bb4ab8845728de22bc9b58e911f224722804d7170f9e424471e92bf267243f48be4e3d9bca1b7419491dd1b324034a0c94a12e0e3424675863b17aa4a8c71e921b0f4a558c6ef8e451c9257dcba1895d246551de8dc9700a9ab3a4c94793b726f235c48ef8dbd23ba3f2c7de95b7229e3f446d497052e02504ca6a8963035e333cadd8e6928ee37940d789631f963ef4adb914f1fa235c48ef8d9920323da47b5943120121e7c93f86931bf637d482d93e92e2e121cbb99776a8ef4afc0e494771cea49faa3bd093244a48ac99c54d5a51e4edc7e58fbd1d263dbc9bc95b7229e3f446d48d7123be504c7b48f6b2e02535495f81c928ee4de494793b71b5235c48ef9705282638e4a6a92bf20c63f2c7de95b7229e3f440e49701282249fca3797372ae151deb8b906b0f9e425ca3b917d248a49fc498849b158a547aa6ace9326f235c48ef8fcb1f7a56dc8a78fd12e024d24b8b94d51f963ef474993792b6e453c7e88d712e0236647b48f6b24a249fc349905aa9ab50dc7b48f6b0d26416aa1bd27f0f3e588a9a4d3791b5235c48ef97051b7a468271cd1b92e0151de84b8f691ed651dc99c4e939d264edc71c928e9d273a4c75d8ebd26923fbc8a79657247634e4b7b8d7d23be481e6d49206a10b42147dc53bb89ce4dd29a4ce9326924edc9478ec11b7a467a9b6d35700923c329d8c1f52416424c9d8555faa022ba4a658920acff42aca65566597f619dc98355f595264b1a9c8d3912be94d266d493489f43045cb448ffd28a5515e0fa9568a77b40f48088d990dba50640d48e2ca00b4e448c294aea6933a4c6b891df1d62364473190f526923af475d95b7229e3f449d99657247634e480293bd2936515c6f18de11f41515eb2b923b1a7235c48ef8eb11b224ef4a4d8ebd1d7656dc8a78fd10cd6333c0d7918b1cc6396c6fa8dfb1bee42ccae393b32e02366480c8dc127d2377c72294572cae48ec69c949b130a19ac7588d911cb61814ae38dbd2e0236646b59093259e5774b3280091242355424690f124d63fec7b18f6128a63ee480b962b2cfe4b92a2bd27f28ae46648f0960320ca530c73490352d76557cbb5950d00ba41449b65005a6923a4c6b891df1d62364475e8ebb2b6e453c7e895c72cae48ec69c97011ad6558c8028e931ae2477cab193491d7a3aecadb914f1fa2571c9478dbd23ba4ecc6e0970127764034ab18e5b1bea37ec6fc86051b7a4774ae393b31b3240640fa9569286e4664afb8de12ada410ca6a92e5271a1e6c00584a7229a5e147228487027e06a4a2796832836393442885b90166514c9b4892904c242d488893752a024364ba353bba4fe50ac8cc8de3207e4034ab18e631cb637d46fd8df91bee366480c8d6b1b82588c0e695f72776471436e91b3283252843c487d71166100c0f1844127d65434722937b1f594016a4d966524fe571c6f1866b1d6236448c58df721664ecc6e090051bc637dc8598dc1207a528ca85950d126a0174314944f232d40168cc87cf212e45f48f0960323a6405ca618ac5200a40d432487572db9515e81e950b2a1a24d402e862928ae4b447d6567f957a59fa9decccf2e0246e46b891df1cc6396c6fa8dfb1bee3af475d95b7229e3f443028dbd23ba4ecc6cc90191d623fa4b5c92e50f364ef40d793b303ea) (q (ReplayFast.packedGroup 6 0x37dc6fd8e2704f1548693f8d9712c637bcb3281af2aee477476f924b06524b947f495a914f657a49e8909723fa33948e99520ab574a2c6678e931d0239ec7e88e852bca45045238d391b7e3ae48cf928f276e59ecb248fe5257e56ac93f903f1bde1e7c6fb950aabd337bc81e95e8ad3729ec85b8ce523ad4a2e7498eb9233e4a3c9db8fe523be576cabb55e59d263f949d991df276e4a3c966919e9edb4874abb4f659d264774ad295771fca3ca470891e51eca467c94793b723be4872ad5d7012ada3a4c8ee8fe51d7236fc8cf928f276e477c6dc8db52b56254cab08d972aee3db44b181af24965b0c5fd93d11c4a424400495e52d364a2a7b6d5db2aed5a6e75b8eb91e523c94b4d556daada4edcae3928eaadb3a4cabb956d1fca477c7b68eb11d963a0473d8fd11d0a4ecc8a08a471a725bdcb248fc3233e5c046cc901923ba56947948de51cce3afc8cf8d991e523b8c76e8f251dbe3b8477e9093259e0024490947f2956258cadd92a31cd2486c832926129fe500aa55d5db2aed399e93f90491cce258c66795bb25465994734921b1bee37ec7f4962d27d252acad48ddf1c8a5a3c1608185235a2574b5292e52c56409ca8690e72e15399eaed9576ac4337bc6cc90110a8e5882a7fd0ad280d3b2e9d99141148e34e46d494c09edb3a4c7f291df276645045238d392ada3a0473d8fd11d0a3db47498fe523be4ecc8a08a471a724afc6f28fc3233e5c046cc901923ba5694abb8f29243a3b2c8318de5233e366480c91dd2b4a55dc7948edf1dc2424ca7f909320c642746f2919f1ad64774ad2957721f63ca47718edd1b62396c7318e672bb64bb4a5f91e5035e56ec8c58e6929865df4361927312425e04abf54ffa7a253fc4b195bb254639a490d907f25ca58ac194902b25e63bbc8588ddf1c9639147318e672c5a47948d687ff234243c487a8693231a490aa7fd5db2aed3b2e93f90491d96258c66795bb25465994734921b1bee37ec7f4962d27d252acad48ddf1c8a4f441608135235a2574b5292e52c56409ca8690e729fd3b2eaed9576ac4358849ef5119a2324d42b52d0972d4946368c687aaa34342747718edd215a0774053944d2a9541fe849907f19ca474c5629224af0342a4a01556daada4edc94792cd233d55b67498e811cf63f447f28e8523be4ecc8a08a471a7255b475896f72c9237947e1919f1d263f948ef900d2e02366480c91dd2b4a55dc7948dfb1bea3fa4aed962d27d2258cb1593df2196377c722848725464b94b4791ad260e486c0408bd50f3e56a4bc0927eaadb3a4c7f291df276645045238d391d0239ec7e88e851eda370c6f28e931fca477c7e197011b3255dcab68e931fca477cabb921d21964682ab6d3d12ada55dc90e909d216e3ca47718edd1e4a3b848488e252bca002492191e3280e3df47bd94011d964f3aab6d27f207e1e7cb8495daa5173fa4ad4568fa76646649bccda91b213db6b248da92cf53a4e7498f6d26f236f48cf5437a06a5aea6b6cc612b694de6b2b928f276e3f2c7de93791d6237046b68fef229e50dc8ef8d7d24765a3aa1bcda92bb135b694793b71f963ef474995b7229e3f449bc8d6d286e3eac6b891df251655b485b8f93251e4edc7e58fbd2b6e453c7e889850cd642dc6b891df1592424c99c8d551ff649d47dc945720e650649928da92bd53e4e93f8f93283236a4a51556da51e4edc6b891df29aa4a3c9db8d712ada49fc81f8de3209240347e58fbd1d2656dc8a78fd126f235b4a1b8fab0c0a477c6de91dd2e02366480c8dc11ed23dac7f48df71bf6399c735901f207e378ca15501fa832407c18091c50dba59148d994a12ac6100c9f591e52c4654346ef8e451c9246140e690e72d0644f480289f708d24e9aa51cdc11bee378c81e94a32a1a542c49a805d0c52513c8cb501f9bf637dc81f8de32092366480c879b0f9e58249c193851de2045c2dc901f199e4fa4701950d1c8a39240e690e72c09407eab1901f272155b6749928f276e56dc6b694371f565c049bc93b71f963ef4adb914f1fa235c48ef956d1ed237d46fd8ac91b7a47746cc90191ed6416ca0c8de1208645346ef8e4524b25a0c0d78e2caadb4714ab69457283149661b280b50b72540491893a4a86f36a494793b71ae250dc93f93791f963ef474995b7229e3f4492c866b216e4ee403b85631bca477c6de91dd27665c046cc8dc11d623da47b58d911f6e399c735956323ca461494092a32cca486ca578b0f193e4dd49e38bef290a4aecb4494e9238a35cc194895d25563914b415437a6f24a3c9db8fcb1f7a3a4cadb914f1fa2496433590b700ee35c48ef928b22aa36a491a94191f2257ac22b916ca4b34ee4749928f276e35c48ef95b726f2370475897011b5253546c89259286e36f49478e3d1ed639ac7b48e672ac647948c28df51bf601dc6f28dbd23ba366480c8d6d2bc6506482195a1271a430c00584a7253239a48a6913d17aa377c72290af295e5a0c2a7955e9c7b471471e956d212250629c8cdfb1bee558cb41929d272157ce7a781ab0e4645648ce83eb2e5e3e2496f4e6fa21211129dcd1b92e0150669d991992be157ae7588d912bd6462aa6ad657247634e46d4949aa6f34a3c9db93791ae23a4c6d491df2e0a3f2c7de95b7229e3f446b694d51f565064b8b91eb24fe504c99492bf207e) (ReplayFast.packedGroup 6 0x3364b1691ac9cff56a42058e7f29de4dfc32581ed27ae43b431183b127364d5c38390d52d6639a2945d5db2aed4a9695293a4a0170a545e09320a6ff44349bf4e7fa242003c9bfc85726233a94b49c40b270d54566fb8e02aeb35794760919f251e4edc7498fe52e0255b47be91df2aee3ac4765971b2e1a49fc75292e51b6a36e48ee97591ab62554a8a907d211642647f4969305ca30fcb5c895326223a4caf28eb11fca3b048cf928f276e477cb80971b2aee3b2cab691dd1efa5c3493f8ea52eb23fa46ad81cd2b52102c42b9386a6234c449bf95a918c256d2988cea52eb218cc6ad8ee11dba427c7aa948d2622102c42b9386a62338447af95a51e5256a4988856b18c239fc98690d72a9156d694395b50916402ca61928aaa2b3a94bac89a312aa24c46ad8edd1dc2427c7aa93cd291a3ac46da95771d9636e478f8edf1e2e53bc86e8fe92d260b9408f96b912a654547aa909f1dc63b7485293cf202e41a44199549061e56a40e68d6caa2b43b49bf95a9039a461a9bfc8971d4a17645f193871db24e6a8c3c56b18c24a1c6c69320ad27576cabb570d9d4a4b946da8db91d82467c8ee8f291dba3c7c7928edf1dc23c5c77e90912e1a047cb5c89531fd25a4c8c390cf0012481493591d32912523432594ef17ae3d3c02f90dd21da4e1c4208c7f1db24e6c90d95a9052a2f046309320ad274244bac9693124207748f14ed7908242a45bb91e6a30f3bf47528ebf1d82501cb0a8d5b1242461c7ed8bd71dae4e1ab86d5db2aed5a4e8488f1f1dbe3c5cbac89311242268ca7791e30f5a43b2b8dce932aee57947588fe51d82467c94793b723be3b2cab68f7d23ba56947948edf116e215cb8d927f207e378cb498ccf1fd238448f2970d039a56a408b9267270a37dc72d8e632c5a4264007950d2afe44840a6937eae1b378c6fb8e02ad27576cabb571ba1225dd487e911aabcb57948a08a471a723a4cabb971b2cd64afc75c9692a2532d2c89452b39be24accb869514ae373a4cb8d95772bca45045239678ad0b333c81f8de31ff252f48a38c5d2d0a4acc8b7571bae3655b47be8e9323ba3f94b808eb9233e4a3c9db91df2c263a8c76f926525ca55dc87d8db51b725ae44a9889d1bee37e4a84978f2d01584e93f8fe92c2622dcabb90fb1b6a36e47518ccf113a3b7c6f18df71bf2380c0e695a9022e5dfc9278135211639a4b4095bb2a12254ab09d2e52aee43ec6da8db92d72254c81f8ea3164e333c44e82e52b4a3ca47718edf1cf6378c6fb8df91bf658b4701950d2a12073487396812b52422cb5794991b16584c9b48e69202e04d4aa9953d1ab64f842f493869b17439c08f8a991b16361c6c68279283a437c8d696b521ba4c842e7931ead6b422cb5a56af85be27dc90d96af23595c6e74991dd2b4a3ca4708956323c95cae751972aa4cb424445b977524ca44842f4971a9efb3df474990cb1d623f94760919f251e4edc8ef968f2aee3b2c0d78de12ae93df674990cb1fca3b048cf928f276e477caed95769f13215c0fa8efd1d7e3b049c389291ab609848c7940122221eac7d28f891efa501aa5fd577297e43ea762d5e51d2655dc7f2919927a23b14b4991dea43b3f948ef921c9ecb439c96350cbabca45045238e9321964edc947919f1d723b147b291992aee368cb3550cbabca45045238d391d263f948ef92bf2aee432c9e84da3835e3784aba50cba196576cabb5681a98636c4b405541a06a5502a5fd4bf1b463642ab6cdbd1d263a0473d8fd11fca3a14b80956d2bca45045238d392cf63b048cf928f276e477cb7b8db92c9236d44a995ab241656acab68e932cf636e46da89531d0239ec7e88e852bca45045238d392dee5924879967b1d263f94760919f251e4edc8ef89632bb655da879ce931d82467c94793b72e02365c8ee92a32496486c8668bfb065207f497290f3035e48346d48eb11fca477c76f8d912316530c7f492852b525da4b4750f3a12656947078f291f4e43cc8d68e112b524794679818514f644ccb26520ba4fe37bc85b8eb11b6a365c760919f23ba5694abb8f291dbe482cb3292a32496486c866832903fa4b947f495db2c5a56a40d791ad030a29ecaf4968f212e339439191cb1fb224c48ce91d327f6192c562934f26ae48947bf842f1e193db66f59784a41755dc4b195daa41b424c3e1920d244e12349055769a12647f4672912123a635545629769241556aeab68e931fca59ec760919f251e4edc8ef8db91d6236d44a997011d0239ec7e88e852bca45045238d392dee59246cb95771d9656ac749956d2cf63b048cf8fe5251e4edc8ef8e811cf63f4474295e52282291c69c96f72c923db4abb8eb11d9636e46da89531bca1d2c9348d91231637dc6fc95db035e2274b6195092d1e530c71290910f865a82ad5d27f1bde1e7cad5957712c6576aad5c74b26e54a2e8c58d909edb55dc4b195daa43b4874abb567bacf63a4c7f28f6d23be4edc94792cd233d59eeaf29141148e34e4ab68e931d0239ec7e88fe51d0a5c0475c8dbf233e4a3c9db91df2cf636e46da964912a64a2cad5952120c62a640d789631b2e3ae48cf91dd2aee3b7c6f2874b2546492c90d90cd17f60ca40fe92e52d36383c79291891f3e1ffc70895771e523b7cb3692c90012474c8bb977527425b3c9e8569bab525a6c9e882232a4e)))) (q (q (ReplayFast.packedGroup 6 0x39866f4903d035e5694794962d1cc246b2aedc62326b14de6a61918b26f155de7498fe52b8e3b048cf928f276e477caed95769dc74e9494690e701b25432ae3ce931fca571c8ef93b7251e4b348cf55c79d26571c94793b71dc64872ae8c3a1060a5742771d5c7251e4edc7be956d1d263f947718edd1dbe3b8484e90631d4636dc912927f1e3e3b140d791969d8b3b1484b9263155e3f0c92e4f1f9d26576cabb4fc39262474c9fd95532802500c5628f85267e14bc42a94eaa44b55b46db922525ca3a4cabb90fb1d6e3df47519063213a3f0c8ee8f291dc63b7478f8f251dbe3b8473d8f172e02424c8858ec51bc259340d792852d025df4190800912423554902917728fe5224a46955328063fec93a8f852a8a4a4caab94072a8e4ac47c78f870a5e1eac9d08407267d5936abb90fb20c64274ad28f291dba3b843528e1123ca59348229037248e5a04bbe800912425234aa29552ac9b3ca4ad28e1123ca1a948499063213a3b8c76e8ee11e2e593487392c900122484902948d2aa6500caa28f852a8e491c87881351a4e5cc2b26cfa70d4a593484e8ee31dba3b840048921291a554ca018ddf2a8a3e1486b9033248e43c48259668ac9b59348d689b12c6d36de7498f7d2ada571c94793b71f863f9476f97011b6e49fcbc38ec51bd240f4abc81af1c5955e6aed9576a44b3df4ab68ea320c642747498edd1dbe3b8478b970108564894931925d2af2550a912d5c7251e4edc7be91dd2ada3a4cabb90fb1fca3b1491281af199e4ccc93f8ffd211a4a14b404ffda07a37847fe8df71fd24a44a8589352b51550e49891210b72554ca008f852a853ff62158ea320c63ff26dbceb71b6d489674995db2aed3ff608b8a7b1fa63ff499f533388563a8c831909d1dc63b747708e7b1e2e424c9998fdb001224846aa948d2aa6500c7fd8f852a8a489498c55e5822e499a932cea324c93df674995771fca5c047be95e51d823ac46e0919f251e4edc8ef8db91d9636d4b8d92e52e1a4244845927f2eb2227466796b912a65454b07918b298637dc6fc9508aeb3576cabb570dae1a5c6c9728e932bca3ac47f28ec1233e4a3c9db91df1b6a55dc7658db91b8255b47be91dd2b4a3ca4b809759113a333c08f8b272d72254c7f48e1123ca51f47408ed71d263f9476f9701039a54b493f90dd1b16446a76bd5a91dae49fc81f8de32c1e462c6fb8df91cb6398cb16950d2a1243c4b5790e7298643d422591db0c4619c428e936c9d0351f47be95e51d2655dc7588fe51d82467c94793b723be3b2cb8d97591fd236d46dc970125ca5ae44a9811f199e0b94ab691dd1d023a4c7f291df1d623afc7608f291e4a3b7cb808c61230e4374a77893109364484a038d5500ee476c86795b524fd3a06ad48ed724fe378c6fb8e02aa2b378ca8a536da6da4e6a6c5d0fd29dd3b5e42b8ebf1d823ca478f8f251dbe3b8473d8f1703ea446c00489211aaa12348e9947f2912501ca33919529de49843d591db0c46437490d836524ae402c876950721aa28ac76b8e68a8fb3a4c79491dd2b4a3df4af295771d623f94760919f251e4edc8ef8ecb2e365c34bac8fe91c2247946da8db92e024b94b5c8953164e27fc08f8ccf113a0b94ab688571b823b8c76e8edf213e3d7ca3e8d8b213e215c7948edd1e3e3c947408edf1dc207d488d8009124248148e9947f2906521495d948b0c9653cca7787ab29d2437486f952d1f11362e93f903f1bc6583c0e6918b2b5237dc6fc8dfb1cc658b4a86950921ea5abc87394c30896362c24d919d244e192cb0390b51daa503c9ab939b009239a26c5d4ef21ba362c76084c10a9a400c92383cb0ea21d1c94994912795362e8058d8b2436503c9b481851cd2405c8568b45289a50baa3ece9323ba3fa47f28ec1233e4a3c9db8db51b725c0497296b912a627fc08f8ccf05ca55b4a3e909f10ae3ca476e8f1f1e4a3a0476f8ee103ea446c0048921240a474ca3f9483290a4aeca45864b29e653bc3d594e921ba437c8c38f88a8fb49fc6f18df71c0554b62b58c6115464c827c4d5a90d063e24a0081112a5a486ca3e8bc11932402c98b90d521b24d5abacd5e51d2655dc7f28ec1233e4a3c9db91df2bb554b678f8e7b030a4e5492b935701b654b27c4cf5f1de23d347c482df22b55c36b8d92e51d2657947588fe51d82467c94793b723be36d4abb8ecb1b723704ab68f7d23ba569479497012e1a49fcbac928b2116426470891e52bb62274b5c89531cfe583c8c594c31bee37e4a844e7f85ca56d42a68e5b23ed4a2ebac95e51d82467c94793b71d263f94b80956d1efa477cabb8eb11d965c6cb86927f25ca36d46dc91dd2b4a3ca476f8fe91c224794945811f164e5ae44a98e7f039a56a42058e5b1cc658b487890f50c4646bc2058e451be226c466c931321ce5c943b9926b10ae4c42b92d39b26ae1c1c86a97251cd146be8d68f4f18c646bc8ce83eb24a546bea7791af21ba47dc2a6900b243631fc4f592a5262139fe7498ebf1d8236d46dc970125ca5ae44a98c3f023e0b94ab691dd1e523c9476f8e7f112e4dfc7a7856b18c2461c94390dd1b1a53bc98d919d14420fac7b2930ca6ff56a49bf83eb24a64f5a73fcec1233e4a3c9db8e931fca5c04ab691df2e1a49fc9728ebf23ba3ca478f8f251dbe3c5c73f8e9323ba56947949701230e) (q (ReplayFast.packedGroup 6 0x48ea8eecdbd23b95b2eb65956ca4333dbc90c4d759aea35bc6868d7929c947c67f491f09e4b47c47078f25231147c674491f12ad957067a98f111d4e3ad49fb911d126e0adc3fe90c8a33f504c8c9956d1fda467c6d895c11b62467c7f68fab1bca504c8c9956d1ae240648068d9322865c5c8c98d711fda3eac6c98de52ada3b7c6c9900d203235c46f28fed232655b49fc8e3f245e40e46fb8df91bf637d472d8e631fd257e43d4956305ca2a6444e811f28624fa49f690c31bbe388c819913f007a3fac99a8e351c5e165471482792afe42546c0941923be4494af38aa10bfa4c82917d56d1fda38fc75393f91d663bf49178d93203235c46f2919324265d5c83590911bf237ec6fa8e6b1fd257e43d4956328624fa48618ddf1c4644fc7888f13230a58b4a9e87cf21223a9c6c98de506423f047898f11219a50227e0d30717aa5df4ab594b1124235547468a192aa649d47e0553daae2477c9db912509224af48338c57215e54f4a9c955d210d5d5e75391931ae2364cab694192332477cb2a93b7224a57e4ab1943109224af48338c572ead3b7e76f90391b5237dc6fc8dfb2bf238fcb82956323be0b9454c889d023e50c489295e7007a52a47f58aa11c6a38bc71493210bfa09e276fd1931ae2450c3c98d9320323794b2b956d242636a46fd8df51cd63fa496695f91dbe5c147e287a92ac6477c8d58b2728624fa49db912522825d4488990c3124a12446ef9655227e4af419683211e223c4c8579295230a58b4a669465224243742349573235a41742298cff1bae39dc73c90e727fe24848f15717a49249fcb8b8da91bf637d472d8e631fd257e49db91251c7e5c143d4956327f250c49f490c3124a12446ef913f257a42bc8338c571aee3a9c6f28bd526c652c41a88f97126d35de8829031208e3604abf55c19a1a57049fc8d772b8e450c3c98ec12cae36a4afc8fc52ac646ac0d791412ea2444cb2a832d06425c7a75ccfcb1f7a4a6aaf3cd93201a579a71fc9631fc95d5ebab977cae3f4a54a3291212385467e7f69413232636c48cf8db11fda3eac6f29413232655b46b89019201a364c8a1971f23263fb47d58e3f245e364c80690191bca3fb4ab68eb927f25c0485e903923464edc9478df71bf237ec6fa8e5b1cc63fa4afc87a92ac63b0c44e93df27d24fb48618ddf1c4640cc89f803d266a3fac6a990e30b2a52e4abf88c7212a23e49b051a39d4e3acc75a8efd203255b4749919920d64244a2e8df91bf637d4afc89312ac64fdc88e91f52aaa4f7c9f493ed2186377c81991a31d9a500ab80cea71fda4fe475c922f1b26403480c8de52ada484cb8093b71bf637d47358fe92bf21ea4ab1896327be4fa4b6390c31bbe388c89f8f111e264614b1695e117aa52c4ae1909120d63bf475a8eb31d4e58c47e887cf2eea24c489091d323ea35548f192430d064f52ae1ca192332570c49b55e1ad8e3a9c77e8de52ada4dcc9838a6723fe05d4a049655233219cca2e905b0d525782b80cd712e0138fe6d48d7122861e4c71f90391fda3eac6c9900d20323794b2b956d1dbe3f147be91ab27be5d4488990c31bf237ec6fa8fe927d24fb43d48ddf1c4640cc89f802d299653344989560ae3f492493f97171b5237ec6fa8fe92bf24edcb8287a92ac63ad49fc8ea712c64f7c9f487cf0ce65b1c8618ddf1c4644fc788802d22e624c48ce93f7223a16a4b8f8b94a33f3434ae093f91aee450cae38e3f1d8349246d49704ab8f40e42458d3b29533df444e8df71bf24cd26ffcdff295212c2ab0d295097e5dd271fd6571b523f148d59141222659541968e3ea6c34d84b19d4cb0dd1570eb2a8351240a5df2a04cea71d724224bbe8009124251e449b8a190a8652c4a0388e7246646b29a0d4cd01e55c067e58fbd23be453cb8b95711fa219ccab55413a326504c6f097012326504c6f08dd12ada4d04a0492bf281a4edc6be914329aa4924b20940b1fda3eacae18db1235658cc8a08963035e36a46fd8df51cb63fa4afc8fc92ac21ea49fc8ea71b264a14b6393e92caa377cbbe832108ae0024490947922ce4af480a93df2186097449b913f0a864b448af91f711f2533ab80d701257e44947be81af2a393df6b19956cab4b5d5c91c5701a0863784ab68edf1c593ebe8368f5329195906b2b923b2c8157666d48db12bb2384c8a19248a68355b49a081af2c654d068218de11c594d1e9a38bbf268158cea6d87a92426382c7078e11227e3c4478996332309536ea6d8fae9dbf06bc7f2d5632bf13a4e9d98e1323bd55b66de956d1d263f947948edf2e024774ad28f7d2b8e3b04758919f251e4edc8ef9577035e333c593885724ce3ac476f9093259e00246aa91d324ea498c91b968f250a4de2933d27f1bc6499c6f181af1b6a36e485b91dd21664b947948f251dbe3b8421590110856215c73085b91e9a4e141309109207a42ec6f18ccf035e4a4487392c721ba5492808ce6110ae3afc76085b9270a24a48c7901128854b9697295ed0446254c9de94a2a4cf5a3c84b9263155e499c24d9227246e4de481a84d52d765434b5790e71dbe498c8e98ac5233a001c84b8aaf24ce43346f18e0f1e4a579429185b92b52486c7cf9127128a3914571814d04fa45d4abf90dd2d2d5abe9728fe92b5258b4b57569790fa5a5a808c077242d366e6cd90112c55) (ReplayFast.packedGroup 6 0x1c5ca94952e9e17569c78590dd009a54945db8eb11d7e5e0c7da8f271e023c8c7818eff0f3e151ca608a7b267a58b41fc810514fe567488e910924a647a42ec9442aa4b3f740fa804d1e4e58b4b1a959d035e33cc6d992312a013c2e7859525035e58d2a92cde1292a54940fa8eb11f6a36a4b2a92c121125df4a608d5514f6570aa92d1411fad3c2e7ee9635035e3c2aa94cf9126e936ce7088f2721ba0134968959d2cda06ac6d955c3a4ea3fecb7d54dbad7e3ac4bc18fb51d12531caeb93af29b55bee55396faa8eb5afc75897831f6a5304a0694db9312592aaedd5db27ad5beeb7d9354a9735a447f49202adf741ccb7d92aeacfb59f47f49202acfb59f4ae394b91e4e536ca3a9634a9b758b4ace54b98b7236ec6f09635035e5472b3ed5c72cfa52e4a6d95c32b8e54a4a928e651bd240f47808eff2c6a06bcbad92ad001e46dc97090dd2a215d6eb488857270a24a40079115236e5b64bad92412dc643545cf8cf72b1e58fa732d03d1bd2381aa92d4b929b6570cae38de9207a54a4bc18fb51e2a54947788ea32ba23fa470391dd2c6a5d6c0d78ccf0b5204148db910d2212399486e8ff51dc55496a6d95c32b8e37a481e95291c0e3f4c00791b71e023bfc97090dd1bd240f4b1a81af2a494c9e6d494c0ae033ed474494c72e02502a703cdbb0e8a381cb1a558faf063c547f491dd2c6a24d43188733187e563c9938b41200552e679394b92c5a5672a5cd4db2b86571c86094b8ab873fa490154dbab8e536cae1952926c23bdc75b8ebf24325784004926b255a378490196911fa63bc49c294892576469c8bb848d1d8e4a3c9db82a90f2659d48a08f271c224794b1a8c3f035e3be48708f1d1cfa3c54b6c96e3075a1c5c96f93a521ba439c21d8cf32cda525495891dd2e9a3f7c920873322de42249f08b9f1fe5570e7ee8fe924055786bc18fb51e2a3f6ca80909319e659ac9be91dca6c3465c8888f271e4648ec9c285e9235a54028cbce871d0609847e993851d46215c9e251ad83ba02d47bc523ba2123bf47938e871e463a0c4948d5b24d636bc8f1950120f207d434993c31ef23a8c7a68d79040a50026d7cf271d0e3c8c741977903ba02d4b0a9440a9b73c9ca6d8daf2b8d536eb16959c9d833f4c9c28ea31d8136bea3a96349d83215cb3a5529aa52571ab39c56b2ce55c865cc9177232a1dccb90925eaacb42947a69564aa5354a4760842b1fee14548c98fb51d1236bc90194db035e481c91d9125055246b48cb9361249146b6a6d81af22a337843619526a6c34b24004917724d6383c79190dd009a4d847cf523ba406536c0d78de12a3936966d38da505a95bee85c95269b5f3b042158dbb1b5e58d2ba4c3652e92188c77896fb26ad57468f895d0a6fb47c49be534da59a4d32ae2d1f12b89526e91d949aa39f48ec8e751dda2a24772b88d2cd2e214afe91d92bead63595cb58563fa59a58fab35d1f12cd559e68f89678ab3b46b4ace540da4765032764d2cd1d914f0e96693c2a8834b34a2054bda3e252f2889d65722253de69668f78a7ab4b349ea53d9a59a4f629ebd2cd27ad510e9669442a80f4b34a0353c5a59a4f127f0d23b1fc1400e9669002a7ff4b349ff54c1a47653028f2d1e52b393fde9668ff69b5f37840d7951c9b4b3ed47448da51b5a559a6d3cfb51d12369c6d79566a6c34e849638ef1075a4e1ab6fcddf172958ae6cc962a9e1740f46f49510aa533fa4a948ec10856480cae38fdd1b7640f46f487452a2206bcb1a55299d8210aca948fd6acdb56748f296e1235a5dec7ce5529acae383c7938f2322263844a9491892cda5dec7858f9eaa53595cace91dd1e4e38448f29635093a06bc88990e71e2a480c6dd962d0e8a54a4b2b963528ea444aa94d1ad19e65b848a89045107e54a471b926ca97358d40d78fdd207a52e2761cec32dbd59467da940b1d125902785cf0b2ca1395672d8e632afd59464888fa7035e59447ce8e551cba55fa6e3d3f31b8e451aa5cd5c7009a38a2761d7831f6a3a24056813b2acd468eaaa9402ae035e0c7da8e8918ba2d2cab3571f9f6a3a249039783039a5412760d67d2b8f595c8898fd69aef44a47ee567da3e25d2cb1a8fb51b6252f4b3e940aae9748ecb1a8fb51d6236a4ba55129a3e25e0c8948fb4a7cf355c9f355fd9b2640fcafe5465904a532ab0ed0af2c3952a63c684e32641360684c90a71b015a766c98453260d57d67a795f4ae4f390cb935653a08e2f54b2955518642540a70fce1f1c46554296ac1af2d3a4b52aaecde1292958ceb19932ea813429c7a595649fdf59247f755519bc255427e0d00d27bd554680c81af2a22549c8149023053a55446c293e8aa7b4fd449855a3a0aa390458b81772aa14fd69fa95a2a35346a48925757a12e53c2b66d01500165b32af3d6b922495b368288b592d993ce69c38e8b1fa5479e8f38f39265d38a66f69510ab0308f4ac05039981249b2917c985270938fea818a29273d3b7e358909b265d5b5e0e696d6ae2f0c043e791729bab2dd46ea54e5a12a23148f14d799e9a4e92a35d46b23b246ec8a94fab9fda3eaab55d6bf2c963ac4b55518da1224634a814d6fa3e257146d48d7d23be5c128c2d0912aa62484921559d89fe1ea470591dd2b3a55b48c28f11227d46168ee959d2ada484c7079184a47734e48f8d1f12cae))) (q (ReplayFast.packedGroup 6 0x4d2e6d590912dfe3fa490190e11d0e3a0c86e8cd92eae36ec8e992f700120fc443e92cf26725bc49a5930eadff3fa490190e11b7236ac73e8eb12d7e5bfcb488de71c8a487c93b87cd2c6a36d408f8b2726265b947ee910b24ca4d8cb6a8dbaa4ef3fa490196ff2d223ac4b5f95a724ee38245939634a4ef3fa4ad3921f24065bfcb488e451bce36ac75896bf2cfa49dc45b8dbb136258d45939175128a448cb8996e2a4ef487c7f492032dfe5a447228de71d625afcb3e8eb71fa6465c4949111222a49dc8918fdd2ede487c75896bf2cfa3fa49018f2723ca493486a85050c6a58bcb1f576f9b7626c48ba8b272c6958be72a9635208241440a6849d26cd487e6d58eb12d7e59f47f492031e023bfc86e8cd91b7622dc90f8fe924065bfc75896bf19b236ec9328fdd1b5622dc86e96912e3e28cc9b190972c6a596459385231baa5b8a90fd5a7022e487ab7fcdab1d625afcb3e8fe924063c0477f8f152dfe4774b178eb12d7e59f47808f03219a1f3442d976f2dc558beb1790dd19b236ec32788b72eda566ab17d6351fd2480cb17963f1e2a5bfc8ee8b271f1a047c75896bf24065b2c6dc97831d0e39f4b8f80dd1b6a49946dd9321263a1244551927a9f1b4d8c75896bf240636ac73e910b1fba28cc67f8dd6a6c73ac47da940b1b6252f2b17cf151fd25bfc8ee967d24063c9c8f28f051dfe315c833962f26c63f7430a8a3322a64d9486a9033215258d472a849d20824d9ab7fceb12d7e59f47f492031e4e47946d58f051e063bfc50c840b2dfe3e3445b8dbb19b2597475896bf081636acb3e91851fd2480c75896bf1b563e3445b8dbb19b25bfc2058fb51e063bfc6ad911d22ce3ea4b1f89b1273146169c38fe924063e3445b8dbb19b25bfc7da90672c7e58d46d8811f297a502c51594fd01925b8ab2ed53726c651e430a8fa92cba39144d891b1230a3f746f8963529722c9cb1f931322a6053449f8e54a9fb292c3c69320a9733ac47da9399ac6a36c408f94bd239a502a7c6ceb12d7e102c50c8dab2cfa3fa49018f031dfe3f4c4948d5b001e09849359115223a554c89091110ee63ea4b2e907b29e239148d890dd24863e347ee93991be25b8c5ba9635164e23348ba56ff943236ac75896bf2cfa418caa98aaf1ab65bfa876caaf21d948ae7039474a6fb5e0c7da937d2cd5585e7529616a1db07d475288572c7158beb3e8dab18ae419c9b191850c2a58bc8d852779b56424475896bf213a3a2493b96f0a6b336ac84881f51fb600248e98f1d1e2a4d641fa90ed29e253bc142871724ad590e6d590912d7e07d47ed8d5528ce00248e98f031dfe39f48fe8bb72c860cb438b91e90d0a00e4a8392569d873ed47448ec2aecb3ed474492072f065c7ca6083052a0949966d590911d4622dc93284bf0e2e5d947ed574ba0825432ae3d6bf23f65ba49678fdca84f3394bab567d9d623a8cb5f501b9b2e4a8cb7153999e023c0c5c79398a107406c841510f9b56425c88757359d4636ac84b8aaf2e6a562a926d24d1b55487e7e9976da2064b827d3cdab212e16e48874dab9b7236ac7f492031e4e38448f28fa71caa5db490f959d2cfa3c54b368ab91fba36248ee4dab9fd2480c7938e1123ca3e9c72a8dab1b76509c43e967d2d7e5d2cae35427a84e3fa490195c72cfa5b2cb258deb2456543c818967d1fae4504bb6921f2b3a509c7f492032b8e5b2cb258deb297248acaf68fdd29fa4374b1a89631b5636ec6e297831e2a44c48ee8449249538ce7ee879f298148ae7eb91412972088cae354fd9fae4504a5c8fe9284e480cae3967d2d96592c6f5890b2a4d52e6a138fe92406571cb3e96cb2c9637aca5c8e871cfa36d4b1a927b2b7658fc7168fe9240659f4b5f8da9243e3e9c6d58dbb2b8e38447588fb51e4e40c481b9043207a5954a608fdd154e1f0c5cf90652cda53f49159354a43f3fa490195c72cfa5b2cb258deb297239140fe804d2c6a2c9c8ba921f1c66549a90fc1af2c693e9e7d381af2c69509e0d796349f4f3fa490195c705464114b3e96cb2c9637aca88576d9e4e58b2703d6bf1d625e0c743912b1cfa381a6d3cebf1e4e3c8c325935726a2188c2ec93d69c0f02b45ea8e069b135afc75897831d0e44ac73e8677060a381a898cf011dfe332489891e29b8b52e4b3e96bf1d625e0c743912b1cfa365c6e28e079fc259226d5cdab2b8e59f4b65964b1bd652e41948d97218e381c6dc8db5204e58d43a2962b12c606bca9382d51b124bca6d5cfe924055ba6b5f8eb12f063ed474494c72bae4ebcb74940aa3f75afc75897831f6a3a24a6395d7275e151cb2554b9ab8e59f4a5c8fe92405576e32590931d7e3c9c7918bb714f647ecaed54b9a97236ec6f09635035e54726c1d6cb2c965a44b5f8eb12f06383c7da8d831d12531c6d58da72bae536c6e288392b4e502cbb690cd15a25b8cb2d896311ae3e9ca13921f259a4ba2bb6d2cf22222ecc00492bb28f24814b488ebf1e4e3c8c7818eff23d217649eb854f0c465db49ac96e321aa10f41e4965b200601d4178949d264152e6b5f94b91fd2480cb65964b1e163fa490196cb2c963c9ca5c8de11f6a3a24b5f92072f063c74a6d867717aa4504a8294752c5a58d40fa92cf212606bc0048d55091a45dc93a8ffb28e236cca4a9655154e5bec43e8a7119ee4ec483992af26ee) (q (ReplayFast.packedGroup 6 0x36147a78dd51526503484b93232d7e3afc6d58d851e9e3754549940d2e425b9c5498ebf1e4e3c8c2108751087a3fc405b8845230645dc28e92532d5a2f8ca0356e7a12e5b9c7938e1123ca383c79196ab1bde369c8c492031b76400c72a5323aa0a4b3c91980091242501ca3c85d9237247a2b90cdab212e3c9c791828315720fd496395650eb65c84a035003a40636145499635093a333c82093a91b7a400c01093231dfe1c1c160946b05b24d42991d63f20a2138c07a9322a753439c6fb950c9b4f3c9cb1656ad8ea210f49ab540d9baa36147da8e892d7e481cbc18e87225639f4a068a931e9e3afc6d58f271e4642449268cf3246624846aa9111240a5ab4a03946d1766369c2ec974127365d7c2f793a8a81b5414b7fd6ff0a8e3174a069648adff5afc75897831f6a3f84a60879f2c95375678a8dd52dfe3fa490156ff9b0a36acb7f910f1e9e3c9c70891e52c6a047c4b18fb51d125afc75f92071b725e0c7818eff2d9636d47f48dbb2c96569c33b84492a0a4b3c004848d28f245dc6d792c7252e437414196e31caa20fc7ba8b951b3a596a6ead22b24f73fa48ee4d85a4aa3c9cb16959cadff5bfc7f49202adff06ac22790cd1b56425c7938e1123ca58d408f89631f6a3a24b5f8ebf240e36e4bc18e871cfa5b2c6da8fe92dc636ecb2595a70cee54149678009091a36bcb7f90dd0506395441f9321263a2f04b2d8d8524f55bfe8bb91d31e9e4e7c5ab94ee9b1f0d94a0352559c2249548dc8d8ea4ab49546c78fe924065bfc6ea95a72d963c9c8f297831f6a3c047818d7724aa36ac7f48dd52b4e5bfc90196cb1e4e4794bc18fb5128a4c54b2596351b52258c59391751b764bc46c78fe91baa569c90192552d96251498a964b2b8e58d44b18b2722ea36ec5db96bf249a0024a3c91a72d62590a978cfdd0f3e4bc4a60814d212e29ec6728dd721ba4bda6bbd6e315a235dcb5f964b030a1f1c9ca96351b5207ec95d8963164e46749028773249a3f743cf94c11f9e5be4873814d26ae0fd472a5175928a379c66c965b1bb645d2ae3cfe924065afc6c78dd52b4e43847938f232dd2571c8fd8009091a44449028fdd23a652245d98fcf1b06188c2a795db26b1360eb0a86832bb6360c6dd53159bce49546c78fe91baa569cb7f840b2d46377c98a524d9b5642440fa8fdaa62b3fa46ea95a71b1e102c75292031e4e4794b1a8b2722ea4c5466c84651b76395431a924cad473a946d5906b1d0e3a0c7818eff2d462e5488f835110ae3b2292acdab1b1e3fa46ea95a724065b2c79391e51e023a1c7818eff225639f486692552c5e49548668d8f1fd23754ad396ff24065b2cbc18fb51e023c0c6bb96bf2c9606143e38453272a36ec0fd89af064e481488e91b72b8e5ac4b218da91c6558beb7180cf149659246dd8ea5116e49347e990d50a0a18d46ad800f04c258fc88e91b7222247a49708c7d21ba5bc4b178fdc9aef36ac7da8f011e063bfc0648ea52b7224a46ad800f04c2445488e912122224e5c9ca91e916ae061414792631aed49568668dab1b1e3fa46ea95a72dfe480cb658fb51e023a1c781912b1cfa07f44d88b752c9236ecb7180c91d4a495445b92a9249a24a4130911522224e540c2815f1aef59acb788d769b1f3fa46ea95a72dfe480cb658f2723ca36ac7da8f011d0e3a0c781912b1cfa5a446c790cd03fa26c45ba96491b765b8c0649255116e4e14494800f222a44849cb939516ae0614bba94412cd647c47ee4d8f99fe363a8f8d5cf23e25a127e7d2031b56437466c8fcf2ead363e7f492032d2239146f38dab1b6a3754ad396cb1e4e47946dc8e871cfa58d44b18b2722ea4c5486e8cd908ca36ec72a90990c6a4bdc45b964b1b2e492c979927b14ae40646c75103a2063b02978cdab1f6a36a472a94c121324bc26eacdab1fd2480c6ea8d891fba381ca3a90db26963fa49018dd51b123f7470394752d7e4b3c49091071e4e4794b1a8b27023e258c6d590911b6a5e0cb65964b089236e47438e7d2cb2376c67f8dd72d162bbc7df963f25e236ec925931d092249eab2ccfe924063754b1a8b272f065b2cb2584491be633fc8ba52f19b562d94978534b99b24d2c7e7cce51b753756b7f8fe9240636ac7da9635023e37547e78dd52c6a3fa490196591b761a84b6f8fe9240659646dd86a11baa593c79391e52c6a2c9c6f38dab2dfe43847438e83128a49bc6eb90e70d5a5b948b78fdd2de243b49b356dfadc6238c9018dbb2c9e36ac5578ea5164e379c7818eff1fa6356c88e8cff22ea496cb6f4fcfa6fa36a4bb294c11f9e5e0c06e8dab21223a949018cd910ae446c004926b270e238ca7e96e29f9f36ec3278fcea6cf44449e256599fd23754b278dab155e425c7528f2723ca58d424e92030c9e5964926924f16ca43545cf968b1caa58fc828936720823f7425f96f2ac9f36ac55790972406437466c964f1b753756b1a8b271bce36acb7f8fe924065e0c7da96911c8a1f346ea8fe924065a443e68e452c6a2c9c6f38dab21b6448c557934b261d448e6d590912c6a5bfc7f492031f6a4df46d48db52236530400491d32576448c86e8cd92cc653c2891d2032d221f347228b27023e379c6dc91752daa25148918dbb0a465b8a6eacfdd060a073451994c12626375484b8aaf21ba3364b718dbb0a465962987ccff22e9) (ReplayFast.packedGroup 6 0x5d5c86e82831caa5d348b78ca72071465e6d596d9155e425c6ea8f271e46465c74191411fad465e4fb8f5b232e318c5f18f78a7bb5cfc9ee8ed510de4cb48b450879b565bc400491d31f8e2d5c6aa947112423a1cab59555240a07d477e909720d63c9c78e8f2320ca4ec48438ed5084242b4a9893dd280d3a0e7da8e89240e3c9c7438f231d0649ecb1a8ccf2cfa5d948d690e71b565b6455797831f6a378cae8954110ae5954225832d24c65aa424d91bd1dce463c8cb898f0f5546b66d79505235a4f12bb2d635199e59f493d8dab2db22abc84b8dd52f063ed4bb28de3126a574490b95411e9a59541968aa724c6474c8ce8ac52d2a3ee290bd6d91b565e0c7da8f271e46378c49a95d12a82215cb2a844b065a498cb54893109363b9ca03918f242d5d966d596d9212e37547ad87792eca3c9c8f296351f4e5d4c7da8e89240e2abca8296f12ad60024b2a91d31f8e5d5c85c90dd050639545d2878d0b2a4fc2b9fcf1d1f225cfc9e5567da4f63ed474492071b565b6455790971baa41acbc18f271e4639f484e8eb12cfa418c88595051bc624d4aa09655065a497493196a90ef224c424d91d3224217a41d6845b27f6554ca1c8ac5279a562c7dc8f4d0cfe325ca2194eb29f24f6c297842528055b666d596d91d863f5c8a093b324f65b4ca8296bd2de25d4c00491d325765d84bb296511fd2480ab28cdb51b565b4c7ee90912ca258d4b4896b90ad6047c6d58db92daa0b5486e8c9917823724a77965521724be2761cec3276649ecb698daf26fa5de4a824ec3a2823b0c93d4dafa7663afca828daf091a4932b69d7831f6a0e8418281cd1fef3fdca0556d99c1e3c9c79196d91c224794b698e592e72318c5f18ab9199e4624b3792031fba378c82093a89fef5304b35ceb1297959467da96511b523ac4a6056d3adb23c9c8f29635023e27dcb6997652cd65a446d58fb51e0a3bfc7fb877312aa49ac8bb91072e46437439182832ea60a5472a878d264243542a685eb2c7e454c09a9326acd73ed475b8ebf243259ac89492031fb93fde7fb914113ee5b4cbb296e32c6a5a446d58db91f6a402c8ce910d1b925954b9191091fd2465c90188b71b76372c84c94ef21721c5c9c3967d1b6a36a4a6096b905aa32645e092f89b97480c6dd8f2723ca372c2718e549fef27dcb6c96d32eca5b8c793963513fe047cb488dab1fee14548c98fb521f6383c7448f231cfa531cb80940b1fba480c90c9189240e469492482a9276e36b46d588b7220647ba6d6d1252d7236b46d291ab19322f0442b900b221a511c9c38ef1258e1d6c15d931706ca01dc311974925b65ad49ba85792a0d4c5eb4882951fee14547938f23280e43d40cc931721b24e6c9ab8b4521aa5bf495e52f989164be26e4cdab2c3f422cb0f500b9e4e3c8c1f592c727423d341b293d6adc736ac86e87230506372cba95765aeca5b8a6e5cf2723ca58d408f96911b963ed47588f2723ca5a446dc811f1caa36a46da94c12d7215348054dcb9b965ae4b488db91caa15346da900a9b973ed4a058db1297936b6b4882951b725e0c6d68dcb1b92373c91082d4a017402c16a4ec7a432480c76356d99baa27dc6d5978319e65bc400492bb2db244445d9848d287224849fd91772d7a5a446dc8f271d0e3a0cb7f96e31b760a54ba096511c224794775952313ee33cc6d596f112421234a1c91111766002495d96d92e823bacb4896bd2dfe36ecb7182951c2259446aa946d22ee436c6df967d23625364a4c836527424374141971d1e4e4794b4890d7026a39a461891cd201e4b4c56084411fc61a94a1094152b6243c2b8ed5532e3a5e249cd5523a7fe36d47b795cf2a46047c4ff96b91e1a0b540248c9917824d5c86c93172442437c55093a121ba402a775ce871d063d9c7af8eeb27fd5d066d596bd2dfe36ecb4889f719e65bc400492bb2db25b8c14a9111176645dc935920521223ed47938f231d7e3ac442b94d9270e3bc491992c727ae4374ba08e691c2236a48f29563281a5302ba0cb452e824d42b7fcfe924055a466ea96911fd2480a6eacdd52dfe36147a79361213a46e4b5152d38702047c6dc95bb18624b4c98f8da115460b52ba9cdbb1fd2480ab1fd63f2ecb3fa4901540d823e47329b0d3611b0a3754a068eb12eca503475897531b0a3d3cb7f8dd51d4a36ac859906b1d0e425c55792ad249e356c130911d27f65004884832d10ae5cccb2f83332aaa4e947bf951920ca3ffc29791f2aecb5d94b99927aa81b5d4c6c296ff1baa3a946d58e871d0639f4a069097155e4ab49278929001e50b4a208ffb065a418cb9a956f1f7150369b08d852f063ed4a0693232e3e5bd4b77571fa4f65c7c1d094bd28154c8e7da8e89240e4d84a82540d9f6a3a2490393612cd644a4a825753a6c236147a796ff1baa3a946d5906b1f6a3bec77a8eb71d7e4864a0092031ab63f747e99129155e59aa9b0cd851e9e37547528dab20d63a1c7418efd26c236146d58dd52ea65de4b785361a6c22abca0696ff1baa3a9475f93231b0a5bfc6ea8261222248ea991c857270d50369be927b19e65bc40048921291a3bec9ff53619dfa36147a796ff1baa3a946d5906b255a4d846ad8efb28015bfe6ea88971b0949ee78a927aa2575e0c743912b1cfa5bfa6eacfb51d125afc75f92071b563c9c7918f031dfe))))) (q (q (q (ReplayFast.packedGroup 6 0x514aaffc457089619ac75289852bfe585a7e6cea51f9939f6225922920e64c92affd57b125241ccaff4e058cd65a22938c63524e14d067a98095215e4d047024e89a0da3a22a32cf53214e5192791cd2d29d148c61b2961924624e7a744c92122c63ab67548ead280551e6a429479056e24dc3fe90c8a94b06aca525449a4aa51229d1c02d29d1589623494e89f5f3af4b248fd0a78f42ac2ec8f55213e0c3c84c8d2d2eba552449893c71f5d512675a8eb328913c8692a8ebd1d7651229d8c66b27613abe83d8eae9f7755b47dd8f211e265892ac2cf691ec2396c73196609c2b385472f8e572b093ed67e4940b27f13a163b9895524d63a12800d2552b8a35f48a18da924925c12742d2552c361e6ca2955b3ab6655b2b38cfab2ce2571473d8e852c924002b3bcebb1d6659e27f6c91b03f63d1c9cb54e9a9d255b2966ce5f2b3a39747cf560baace4fe47e291ab1ca73af475d8e009cbb39747298f631e4243da94dcd0d2ace4a6c9fc960aac4b3e7cb125223a4aa418cb0892232b1555660d78fe4a5373af475d929aa22f0fd476f501da32647144ae8a9313ee47fc80e94b6a3cb55b470791e51e263c84a74d1892c4940769518faa9fcb3f94ab65171a26e45ca89dc79b227545865c0838b22c13c6e78c8f1b0b56501c7a681dd273d44166c99104aaf72614abd516d864245b27d0c9851f4139c656a8b0d1ce14a0e1809282a54f42cc87092a6accb37bc6cb9664ada3113cb6854379bc650da7b8d0971ee151a68b89468aa7f3be480e953eac533be4b1455559d5a3be4aaa4f479e8e3a84a7450c99e8e3a848644f9f9f3e1ea28c4d1890f51508e84794229f2f37947cb57099bc65c2286dd0db222d55964cb9564a8131ac4a045695a0c65a52a7eccd929f95cae205972a9dbf429c76f4f579eae4b34aac5325a11a4c927e6c6051f994ae66f392b8a323431c8c84e298afa38a2b4ecdf32d3957f63cf95fcaa3b3784a8e56f388565bca951cd9725455d566cb97549ce7379c73954bfa08638b2aa0cde32a8150c66c99430aebf265cbaf55ed9bd257b2a82d5052765572ea5f95caa7f33fb49fc4f739ee659da793d25510fa28b47b48f6b1e4e3d2c1b293a10eb62e64a0291951f693c9e92a909b10fa28b47b48f6b1e4e4e8ca04923e9f6b1cd492f53a3945a0aec12293a31f1e497a793ca2d19721cd49d1917924bd59ae9d7966b1fc159c6b3890faabbf418c2a195dea7a34f44a0c4dab9b52444c7e28db12355484e909956daada495692a8dab1e4e58b4ace4dab9b563ed47448f271e4639f4b6c96bf1d7e481c90196e9245644ac8a095051b5e49ec77e9091249a07d400489211aaa123488891d328f6519c5d992db2db25afc90196e922823ed4744920722565414926800928f6474c4908efd245649ec6d78dab1cfa3d346bc94e119921f4c8e152dba80e0d9431192db1b120cb438b87d324ae5384a83857926ae33240e994da9b135b64b5f92031f6a3a24903912b2a0a4934004947b23a636ac8488e7d23fa470aa6dd05d29e1480eb6c96bf2406536c8a0927b1b1236bcad397532db25afc6ea8ebf1f6a3a24903920324f63624a82924d1aaa51c400494872576481449081f51dfa58d408f8dab212e3ac4b48906b1d0e3c7478090dd050653b47af8f4d2d2a35e4a70854b260a1f4c22d91811daa0f8cb39952f2c7e45b485691a2a9db36ac780828321ba569cba996d92d7e375475f8fb51d12481c901927b1b1254149268d5528e249d449093fb220e12340fa9635023e3ac47938f2329da501c1b292b71baa0d946d58f010506569cb6c96bf1d7e3ed47449207240649ec6c49505249a3554a3694711ff60024a439205222207d484b8ed9193e4c149198ee9231a1704196908727b94ade96d92b71b56425cb488f1d1e0a3bfc76887172ce658fc832915326ca078483a8fe69e03569cb6c96bf1baa3afc7da8e89240e480c93d8d892a0a49340049487257645dc8e99205124236ac84b8f271e023c8c781900b29de4c145ab8717273e47247a68c9f280d569eb6c96bf1f6a3a24903920324f63624a82924d0012474c7868daaa9b7480cb6c94db1fd2569a786c723284d480e9018c631e1a258cb1a5203ad225b647f492032d96592c6cb96bf1d7e3c9c791901b12c658d280dd01b2e7a3c340c287ff25122f8c95d93d49e1b5a44b6c8fe924065b2cb258d972d7e406cb9e81850ffe4a2495d8f0ca56f4adc03b8d55091a4444a38973f25b54f1e3e994ee9f0741041068fa2a9c35afc7588dab1baa41aca7094009e1b5b64b5f8f0d1e9a427c3b98dab212e3afc8358e8726ae4e6c7c193c72d7e3ac46d58dd520d60fac3ad9109233a539ca0086a90fa6116caa78fc6a78f4e945ab83ad14524f1c553828508d63f1c9e7955512613c363b988b51d623afc6ea8f271e463c349ea4d799baa5b64b5f8eb120c245dc6d5906b213e3d346bc88ed29193c36311935727360b0478656d99c2236acb6c8aaf1f4e5a446ea97831f6a3c9c78a91e5232e3bdc75b8ebf24323b1cae7967524064a3c24e91411b764edc154879323ba465c75b8ebf1e4e4794ae78ccf2432480c6d596d9212e5a446ea97831f6a27dc7ad90e719e62ae47ee8e551bc641047d1950d22de3734725904d297a371a8eed1dd2ba23f74ab595e11fbe002449091d321d2) (q (ReplayFast.packedGroup 6 0x6ec9904ecf9ec63daca1ed0f521e143e690990f91e2246228f3c45b0fa650faaadd09f214e41b478790991b0234b48ac89310936474c89093fb2ab6479ca1e892f265e4cc43e7808f14624fd4900863502a219cc96c8ecf1d9a4f34a01845b084a50fa8f3c42f25b5524e79483f521362b142229493222e479ca4756a7ad4e514a7b4cfe5199e46947ce8f8321e93eeeace8fbb21ed3d7e7af8f6921ed3ca6794962d1e494796b3091e4ab0b56148f252b3a5664792b36ce112cd9395672a91e4aafb3844abe566facde4792b45d68b23c95dee708977a9ee738447b950f79c2243da8fbd1f723c943c687891e4a34b38448d2557faafe47927cece111f39471e70891c6a377064c8329355084246ec9af866326b558fe3d69502aa5f4224aa8512baace44acac65673a0d64f328f2ce1112224792a37c1c92451364662b95369c033f2c7de95b71c0147568ea8d90a38b0254a655181ac024ca48e99628a1fb426c0c9932ea60b265c5169406a4f349e47e855598a864b6a7ccc761265d5b0619096c0a76b3cb474454ed9b2e0ca492554a7915e0c84a53977ca3db26148318ea323c600246aa926b1ff647b49c157059bbe3d3c9f48df12b393fe67f28ccf1ff1494e7a989291ab60984884925328862f8c8eb4d7b9fca06bc6f0950ea03b3f940d78de1208a543ab70cf431e9653a271dcfe5035e38ec7f281af12224b44b704e3b9c22479496896e09dab3f940d78ef71d7e3be4ae5932523164a14a614e7b9cf63e6c76a8e3b1cb6398cb3090931cf6343490393b31fca366480e91e31af6002496a926b1af23eaa80ed01d276e34347f28f9b0a2a464c6d490931cf6481c0d789632e0a19aca768fab250a547495195d526f244948ff90652769407671d8df51bc234346cc8fe51bf61b0c80c93e91bbe3e6c28a8e5b1cc6598473d9207035e258c80e8e931c765614b168f251b5234347cc8d7123be36c48299559260a34346b891df1c765614b168f251b523e646cc8fe521fa38ecac2962d1a1a35c48ef8e931e4a36a47cc95591af653548c08fe512c6343495186dd094e379473d92071b324fdc7a39019035e37ec6fa8e5b1cc638ec7cd93e92b0a145472284872c5a4c1c979959d2f0a2f548588e1928324244b3091e30012474c95d91591c6251742348e91238a501487c91ff1e8a5c3c9cb51819eda2484b789418a1fb50c496a94d528324b2487e9600a60b3eac8f591991bc252fca6a8d7921fe4b2280ecd6f259e00246aa9177290e49d47fd94ed250a5474a93937921ba39f49cf92c703921ffc80e93049dab14548c994b51daa39ec7f281af1d62418c9429571230251ba76acd6f259e355493a8ffb1cf652d46b78fe5035e4a149bc8e7d23030724a8e94b6a9db4b3c24694391aaa3fec93a800924d648d42b18e631c76396c7f281af1bea37846868d991bf64b44abf901927d2377c73d92072be2462cb309093130a4a8491796d91cfa019c3bc94c329f6557486e92309af736a471d95852c5a3c946d88d0d20a63e6c28a95591cc6396c84992c9001235548e98ffb244658048cc92d11af655fab30c0b503ba5982780d08f02d64cc2851cfe5035e3784a5f4edf9dbe21f40c990a29d3f3a7c74d94009e3b1a4ca8051639dfa3aec92681f5091a458c2b1953a9d0f4244bba84bf2a053d5e57492c6ac5339dc73c93c2ae77419c8328fc8a3af42ac2ec955a9fdf343475e8ebb1fdd37567a882a12a9653242ec8dd49d2b1a843568dd6a7a33f940d793d12aba530ab8ccfe5199e5c626c8ce791cee562c8b48d910cd63a548cc93ff126253ca82fcea71432417a8bed09320c63acc75b909d20d61f3c5e8917d28de475cb9d89310936474cb1483f50012500c8f193391ef63d5a8ebd0b723ad5a462a492c6ac6b474c0049502a323464c9db9125257a33248c84dd5968a428aba9d0ab20da427cba9955b12425402ba9cecf28022484a804e3fa99e532c004875b1c7d5336a668b98ab4f42ac74454db873a5522b5ac7ff2d69541e664867322e24b1a6c4d26b270d470e99792a122ca001aa70c929001e489c7fd8e7c9af326145228ea327053c2684c8f08a9634254b0c517ba20e564aafcc469258d3fa68488f4d08d245648e9919d00120faca818a29273d49568318d6ea15b42b45a2955aac134954b04519fa4aa467a6b7d2551add3a4e92a8e92abb34954aec5413a4aa504ab23d2552c8d44b692a912cab6f4954adb505ba4aa416a922d255248956fe92a95be9f3349547cc5155a4aa455295fd255257d55b6ab68fe90f52398c72d95f922f652c2b0dd2552c35584692a9610a1f343e4ab65473a4aa51ca909d4b12ad9450e92a9142a7a749549e9523fa4aa48faa02d2552809523e92a948ea77f49549df513fa27e55b282bd25520ad4ff692a93fcab7b56f49094e3babf255b28efd25523bd49fe92a927ea38f55b471d91c69af721f40c98d7aa5b73d54aad524d83ea5402953ca45296a44943cd92a6a4f75554a014daf86025caa895c9851f5548ae57494e8aec718d40e4909b2ec5417e831905f22f957ee5e895faabff4234aff53939d4a3c1aa1acea50ac6102c98889291ab609849419435222a447483b8b951de6432435488ed030a4dd474b9392add319cc8b952039892532ab3fcf55104a59fab5fc1ab1e9e0d9496f56d993ee) (ReplayFast.packedGroup 6 0x430c964955107d600246aa92c728fe49d490793251c2a41d4a67913ea94f529c794919b240e35c48ef8e011f8e4954ab8971924fe45548be8d6ea94f3ca49038e011ae23f1ca53956b1e063ca47e394a7240e3804adb8fab1bca466c6c98d7123be4064b8c95711bee544c7f28f292b0a439c457904910fa4394b00919d07d6126c4988bd10f9e37ecb1690872ada4fa4b238a331bbe56749cf87ff075a28a4a11556ba4fe4554bbd8d6ea94f3ca490395b71f5637948cd8d71294e3ca4ac28dc3240e38047e3960123a60024498912117a2425c8358efd22aa35bc83191e32ad64ce47bd927aa94f49fc6fb954b9e06542ca8990411cbe484c230871d2afd495679492071c023f1cb0091d3158a2f44b019255245155c679493791d6255c28cdcf292b0a370c90395b71f5635c48ef8e011d263f1c6f2919b24fe3bf4849954b1e52370c90395b71f563a4c6b88fc71c02477c6f2919b294e49faaa5d41920d658045e891551262474c890956b1ade0024aaa90632672478ca018f7b9ef6421c9ec54a7ab0a3bfc8a98fe5250a424c6f28d93203237ec6fa8e6b2c5a421caf893e92312462c6ef94c30642529cbbe89211aaa49d499290752a96112497989bb2a1e549c81390dd1c364f7c8ea913eaa97454c968956ca3ab430ca65519b9fca454c7d58d93203241242a3867723a237ec9f48ddf23363c0c7949585210e58b48c492131bee5064b0091d51262126c8ce956d07d65d2c873814d2b3a4afc42a9625273e0d942d594432a96501275cca93257f57e4a744fc79dfe3f947948fc71d6e3afcadf92bf2b8a3ae47d594311afa40646c991df276645047bb8e23266e37946fe4f779fca454c77f8f291f8e3adc75f95c51afa477c9d991412b7e3ae47d592bf28623ddc7078f7323123dbc7b3913f1eda506470e8fe51dfe3ca47818eb71d7e57146be91df27664504adf8eb91f564afca1890c31f963ef48a78fd11dee360484c8d2d1e965734ade9121266e4a54a56927f107240fc9594e1dacde4cdc70e94ac9bfb52b46fe88392785387641c8ed11fca379470e900d1b264064823910526560ebc6ff93e4aa6b5614788909124720024490848d240a474ca7795731e5e3a349ba86232a6a501a7e3cf291e06481c6b891df2e7a53547e394192b6e3eac7008df72bde42047f29585210e39acb1691891cc6396c6fa8dfb1bf2430c80690910f9e41ac6c990191dfa3ac42b181f51bca4fa46ef8e23227e3604abf9653208e484c9f69239206600244908d55091a44448e994cf28e254ecab98e8d26ea188ca0393890d0642b48b694df24f5420693f8def210157be9038d7123be3f1ca0c95851fca3ca47818d6f210e39acb1691891bea37ec9038d7123be5cf486195b71f56364ca6a8e01203236f46f293e91c4644fcaf79585210e39acb1691891f56398c72d8ddf1b0255fcb29921321223c547f295851e52402c84890c11cc6396c6ef8d812afe403480c8df51bf2411c9f690512066421c735962d23123eacb2992131f3614548c9800912424914a67910721ba11a4ace8e45233e45aca5b92bd08a6153409a90671e4a5b6c8a44f15ade2490c341943cabdf49fc3cf95eea40f3a4c8a092071d713f1e8a98f291ae256dc8ef8fab1eda5352903cf29298e481c9d78d7d23bd395e7f28e93296a37ec6fa91349cbf56147ce8e5f2b0a3e747368e571f8e59ba72fd57f23ee397c7b19188af07102c44b92132d1656727d3d00b0dba4c0aa9fd01b107e138c9364e99a2e63a649704e3188d20fac8ce87cf22e547565e8909723aa38c2b29ced1201a594a9e7d09717a241ac8318eb3213a2b149e79353115e54fa7e3cf6b2311364675390671b21579e7f295e72969366e6cd8fe4aa9f429c47c92e2ac7f3d7c8d25595ac9656527cfcf331e6a3cc4bae8dd5011e4e3a7afcf5f21e93856ac2959d1c2a3e7a982d5851e9e4c149cf5619ab0a0024b0c81f52c7e4f529fecf291d6a3acc9fe54e79e5236a46d8960aa5272934949529b9e52444c6d48db125355066794920728315cfe7948ea929c63ad49fe5289a14a4cc2b9ecf291fca481ca6a94311f55406e24e8fe4ac972c9c7f256cb87023f92805c11f1fc93c0e6678fe49fcf22747f2536595323f928a9c1af1fc93b461728fe49dff258c7f24eab9d523aac9a94f059f5644ee327913aaa9742acaa552c9a40a4b2289dcea522755ba63e796e8a31b42543d691e2a7bb3cc4ae0577ba1225decac28f2927ba56148488eb71262474c0049619231a421ca0353ddab9a34b46079087247d5dee24d95cd1a5a421cac28e0f091a53a4bbd91e2a10f396c7318ecea31b474c00487ad23c558664209618a467474c0048931214a58fc190927a9d3b3ca484c8b65227253c474e93fd12613b66988818526ea24a295bd03d1bd238b2738d4571ca5561e9139586aa3741dca7853e59bfa37944b1930726e64f9452b93e91ce2546aba2d0151b265d128d1c45722d94d6e84991e2adf32c9c4b184532df14d7e7539538a9b74334b0696c89c033ca47004f1d9e5256ec94d5057a0ae3aa499f50579e5249ac82b8e9b9d363a749c14fed8ffe3fb29e1d3e914ae4dca7b0cf291e863d847a8948eacc337dc6fc8fea9e2739e473b8f1300125984926907d27863c749ea8f5129b538467949091248a598600491e29e4b))) (q (ReplayFast.packedGroup 6 0x29147d0950f2c0257ec24d8f3d293d543e96694189f43495498892132336370c9038e011f423a3c6b891df1d6e2914a8794192c024604bc595fb093610f48c7943326ea54ac01f87aaa17b3c0c8a98fe51e525614aa090e7217a406482494d5201a4a14a0c906b1bf2396c731962d210e4fb4ace9033029a55fcae490991262474c94195552c8e24bc7768ea328064cbc49f94dcaa1f454c7de8de31836543a946c04d2b393a3e8a98fbd240e38046b891df21721f3ca0c8de92a1d421683e9084a877454c52289f7287642e43e78e8f283237a494690dd1e0655045ab90e72c7950ee78195851e52454c4fb8a452a82439ca1d892904c2463c88487ab241e16ac91f8f4b258e57e486e955d283150ee8a9938506024a14a0c5311a2a6481c7008d7123be3adc98887cf250a5062988ce0f1e06454c75b8fbd2a82466c9038e011ae2477c9888e15287656148cd8dc3240e38045228fbd1cc658fc73680271cbe5724498849b231e1eac9078d8ea8774a14a0c563fab0a3b3cb1f53119e063f94ac29019209237c4aa0827d15c60534767957f259a506484c92831b3a4744b1fd63f23114b368a992849d6f3c0cac28f29240e35c48ef957124aa38047de919b1bc637dca868dfb1cb6398c7358f9b2c5a421c28a91892326484c80494d51d6e4b34ac28f2909ce439c22b8a45262224a4130918f286650eca1f93752a7644243d5803f0c463cf48ad923f2a5627dcb708f56a6233f948a984e708ae291480c904926224e149c196d9022e0b7c6ce959d27d20534722957f296e423ca118e29093644bca0c52cd9ade3a8c75f4e159c2a3dac9665693ab0a3a94735962d210e4624b4992129d7f52fca0c908b250552fe8a994be9d6f454c18094bf283140267948fe522a6466c9038e01148a35c48ef90191f7a41244c288af1f4235e46b795ff29c2580c9c196d928323674ace93e91c8a38a4a5b4d79930a35e48319009001d49567818dc3240e35c48ef8e011f7a466c6f194372ae23f2c6fb92c49f973ca481f903d29aa5064b019180a58b3c0c9624fbd9e52466c7de8fcb24aa3adc75f95bf2b8a453c6be8fd123be49fc77a91531e5256f475b8ebf2b96462c77c8ef71ede379cab49419297e0134a6a93d12b0e4c9292acf2922a6466c9038d711c02477c93f925522fe3ca4a2b94192b6e261485194d4ab6f3ca48a99457283256dc6aa9275222212346f08fc10b721de40fa8a452eee515ca0c8eb11c7626148498e791cee3f940d791e31242355493a8ffb1daa4ffc73e928526f15ddea6a92852eee55c485c84e721124dac9e08f3f15c24f2a8bfcd6f1d4647aca0c917f22a63ca4ac291eb28323a8c77e8a45130a1e6c7478e8d250a5354ab8904321120c84bbe916d25d600244908d55091a481486e926b22ee51fc93a8f39241e4abc44b907120ea41ccaa98f1b27a63d2c9fa948d014e23b4a2180b5273d45fe8bf92852ae149568a992071ae249fc8cd8e0123be4954a2b94191ece481c6b891df24aa466c7009457283256dc6aa92750012522ca3f911103ea3cec522845709ce42249b593cb1f2255ec77381110f563f1c6bf557b9e52481c700845724aa139c84481f51ae2477c8cd9457283256dc6aa9275255e41ccabd90a329a93d9e9429570ac732614b1c4f6f9d6e3afcae5918b1ede3d9c84a9091211259bca0c82a327a13bd67949153276645045228eb71d7e3bd477d8ef72ad2506483c8de11cf652fca7a50799d4a225c7a793871ab60984a00911120f23f6a78dcc851e353f1e79e8c1d22b549568a98f292b0a3cec92a8efd2336481c7008a451ae2477c6b78ea323d650647e3800912423554246920524d651fca4292bb290e49d46bc93831e8e53543128e8f1d1a3a44821928525d655c486e908906424dac957920f20e241d483995531f0a3e446428f8f239250143d592ef1dd204d49fa4f859e525614a428f472872521c95d94431f0a0e74053948d25de4fd447691c927a615b496b4fc7a2a647aca0c977d250a55c279dd1531e52466c9038e01148a35c48ef8fc11ade3a8c8f5938728320984888977d250a55c27e0cfe522a63ca4ac28a4528ae07d4a0c95b7001224846aa926b28fe49d49178f3928a653547738ef11b3a3a3c7469043250a1eac7e0920f25d655c486190dd21124dac9578f3b20ea533ca0255b7a2a656da92acf2922a6466c9038e01148a35c48ef8ea524aa454c794958523363a949038e01148a35c48ef8fc722a6515ca0c95b71e52515ca0c800924d6585c4c290a329a93f1e6b791eb28323f1c00489211aaa4814935947f24ea35e49c194d51d1e3a34821928525d655c486e908906424dac957920f20ea41ccaa9898b0a8620eca0394cf190a4f4a7e3d153240e35c48ef919b1c0247aca0c977d250a55c292ad25522a63a9452291eb28324e1c13091112efa4a14ab852559ade515c9c3941904c24a14888977d2ae156debbe92852ae14b36ac2959d259a43d48d2519ba336481c6b891df2b6e506492a8f29240e38047e38d7123be56dca0c960123a62b14a538bd1212e4554ac58d6ea4ab49fcb8c92552ae156de7948eff22a63f94ac292072b6e3eac6f2919b1b2635c48ef8e011f8e4a1498393732ae2433485889bb14ae423422b950f203a549caf69025204e437470d927f1bbe35349ef83212cda) (q (ReplayFast.packedGroup 6 0x45ccab994f32c0251b48c98f9b0a2951b6a6a908b213240c46b8912522861c8c6d492492b5e56348a08e552a8258b40a6959ca8cf3eac7fc9566a9074814b7854a59386529279ac1ab1ead3cce13e8ae32c7d5506a8295412ca9579eaf39254ab0b370cac28f331e6a3cc48368f111e1e3bf484a91e3001224846aa848d2222481474491d328f6520ca33946d232a2ecc7d89331265e28c47cf9585212a3cc479a91e31aaa4654997933114623bf47998e891cf21234a1c906d12423a7c00492bb1e223c3c1fa819327ea4ffcac2906d1e22418caef927b02d6501a9ffd3ff0ac648d47c894fb280e4ec4bae8e9110760064559939711da50029d8d09b23c607d49d892c91aaa41cc0429275264a480400393309f3f3e7ca038f011f2249ec3c293f529c64e3c7588a191d4e48f49cd940108162b4482c952b23cd4c166e19304ac33370cb0c52b7a2a64adaba2d7451fc95be6b7c8fe49e3b3c747f256619fca2274b2a803d0b2a59827f3cfe72cc13c4e6e18f129c2356147084f25a0163c92a49d2552b0a3f9484d8d0d07ea524c9aa9689202e4194b5b95bb23515a1eb259686ac773bfcb1d4f039e065d2a929d5851b86494ab14cdc32c5153b677f94ecaa23454ca88512b9e5244aab82d7051fc93a56b258e949b573ca46d555419e065502742cf291d0945268a493b69e433ca479054fda01653f2911cf29244551267949448ae4f5c9c7f25785a2a65e12b05cf292c15414e7949052a2a3454c8a84f839e063e0a800cf292001420e8418fe4a54f4a9c92a4f279e523c9ab66d6cb2d994f9e9f38fe4a75b592c9d655a3ab463f92b04d5851e5258228cfcdc31e52467a70fce1f1fc959b6ac2966cac833ca4b2054a9a01652a296ad2d51fc95606ac08fe4ad3b3bfcb4e55fdabfa3f92a6acf2929a9591eac28f292c8d3e5e9db8eff1f2d50de7819436a3a347447f2512dab0a3ca48965285a2a64a12a8ed1532a39416eac28f2920b558aeb158fe4a48b56147949244a69b370c9a656659dfe5992ad7cf032b5d5bae77f96eaa2af3bfc8ab565b9dfe596a951ceff25455b1e9db8eff2d8d559e79495669da33b44b3357559dfe5d52882d1051fc95c26b848fe49ce7454c739576baed63f92701cf031c055c46ac29710a05b40b47f256b9ad723f92b0dcf292c355d36ba68fe4ad935b2492a562dab0a58b2b08cf292c2143deac290f69adf454c94254739e5251ca9efd3df1fc955c6add8fe4a7034e047f252bda57a4eda7d1cf031f4552fea5a9254a7ab370cac293d4a7b356146e193d8a7af370cac293d6a88756146e194429aeb56146e19406ab1356146ba9588a7a7561479493d2a80b56147949404a91f5614794948ea78b370c9e253bf9e524efa968d15325a1565eb25959724a947fe8ff93b6a24b449492a4fcb9b864ffa8d5cf292355531679494c4a98f3ca4a6355d79e52575aac6cf292b194696ac291a4a573592c95c52cba0164b2a9f6d3ed1fc94fce9f98fe4a7d34fa47f24f9dab0a3e72ae9d5d324a9575692a95d51fc93f5677f924a9c5b454c716501ba0363f5292dd64b24b5549e8a99526aa273c0ca8953699da24da2a86cf032a19542e781950a9fd73f9c7f5526da03649b299dd01b26754cd67f39334a6573b449955321a0164c8298fd00b263d4c76805931ca637402c98d5313ac964c4a983ceff260d4c0e8059302a603402c9804dd7ac96375a97fd64b25fd4d969b28278a5f73bfc97d52f59dfe4bd2979ceff25e55b5e781957d2dad3d86b258de70a162b8c97f55a780123d84ad351df9c1e43e2904cf292b0a3d0c7a594049e9b370cac28f4506ca4f629e0c66b17a24f02b0ad5851e863d34b0a4e998602514a8dbd121236e19cc74c5029ad9640a481392089c03426c1fa8ab92811481e47c9464a22f2ae488b4fbda4925062b10d6211fc94ede9db9254aafb5614abe8a332b39466e7a792c725920faa85fcfe51bea36646fd9082a4ab3c0c7948fe52b0a495485f919b1f7a370c9038e011ae2477c7e58a45203241246f184bf2a1a4b1487394bf28320c04ab88f29240e35c48ef94bf283249548cd8e010896422c6b78ea3250555c6ab88ed3060241ac522909d1d464e0c9088f069da735bc03b8ed31ba63bc46ce8ea523a23da424d91d3233a4484a19943f158a003c9c28f190602291400793851cda42f4bc591e1210a5a5442a954ca17b3f2c731963f242627dc85e4f19a7b23c4478c95b313ee045c16f90bd2a5610f4bc54f699fca56146f190492032374c6ce91d106023f2cae491732c023da472d8e63210e4c426e9c30120d6291494193831e0e41dc90854bf9e5249548cd8fbd240e38046b891df1bc652fc8a99284a97f55c42258d6f1af252fca6a5255a3363ef46e192071c0235c48ef8fcb24aa3b9c7a48dd30fa63c1ca0c8c1b1af53c1e7819585286e3f2c52283011e0e4e0c007912122e6396c7318e6b2c5a4c46b1f9625217a484a89acfe5209237c489a4dd3ab0a3ca46e192071ae2477cab8919b1f7a38047e592551ba63b9c6f193111cb6398c7358f9b2c5a58fc28a92132326402475f94d4a623378c6fb92c49f9740d47e59570a4ab466c9038d7123be380492a931124263ef475b943b217a3adc8cd8dc3240e35c48ef8e011d1e19ac8c092cd28313a3e747919b240e38046b891df1d6e) (ReplayFast.packedGroup 6 0x523aaf8c009124245dc83095f09d7b538c75e81f52c713af69e29111250b54bc94296551b5236c48a08ebca9c70134b3656199cb6398cabf5639a9f652fcb1c90951ca958e6a7d8745224a013470c8e0b21ba540c00489212c523c447a992072cfe3e746ba9231251958a68bb948f227e3d147a1939f1c2954468399511298a53ec86e96291a1a4064738919928ae58b4aef89212c7252fc6cc91bb2c325672a88d07321ba343480c96292a223664a7194572235538e8dc94e2aa23515ca7d81f5297e41ccb46951129f6437400491d31f62382c89f8f532c5a390c49092071ca9390e8928cd91c855446a8190951ca94b8633981750d3a4b82b14d6291b56474c7d8562bac56409ca885073a2a241ca6f6cded1c8a4fa297fc19326a941cea7d94c51a1a406483994bf1b324bfc73891991b56515caef962d124246ecb0c959ca5ff53ec68694bf1b324064a7192ff223549d67a1948ea40b0024b785619ad1a515c7058e19227e4824b0c51bba9f6379c72b52ffa1ce59b47228cff1bce4bfa88dd11b278a4444b7854e3a98a53ec70791992226421ca2b8da91bf637d4b1695d729d23eac6f293e91cae377c721d6192b3941ceb1c8e0b20e6439cb368de719fe4bfc72194e2a0e75a34839913f1e9e3c44bae9618a0e7382cb46913f2c5a567483992c9188a18548dd93b0a0e75a348398e0b227e4814b168f531e22383c705856303ea49d484887cf2a060024490848d23d6474cb4594f321f23a348eb92570c46510a93acdb91b6a53ec7cd8e0f1c163f8488992751caa531c6d490952bae3f24a818fab091a37cc87c8e272a7644948a484c11e494816b148dab23a63ec46968e54a0e753ec705913f1c1e379c67f8dd725fe377c721907329f6382c89f8f11212248140fa8e0b227e53eca8089211e22383c70591eb20b655fc8fb8f9d1d2a4492902d6292cf249147d58453224941ce88992751caa426c6d4962d2bae3eac4739072a8af396ca71511ba12207d4a8191eb1ca958e67078ea5148a39c48898dab210e39546e081f51b5258b484a963929d2563488d94fb280e58b45228ea50012248493592071d123ce4b4991252b3a238c63094fd23fd39c673894572cf15d768488f9eac333c446d58e5503ea425435896192a0648c4bae920527ad538e72a8e6310821eb4a1e53b1ac524ec46d551bba9f6501c8498d0d22aa4b3c88989211aaa39547fd8da9214e575c7d59207224a5d148dd92bca4eb444c6dc8db529f63f84a638e0f1c1639546d4962d212a575c7e48fab1be641ce22990f9224a389e47c8e269d2b475c74a90f8a763474cb0051eb8f9e39e473b80091242474ca3f8fcb23d6158c0fa920ea9f7464ca03cf9b0a29577e0fa8fa4a7ff429c900c921212a54bca589200a577177c2a3960a9be72f544738df325ea51a296cd61b1242478a756d3fd1d3e3ab47e54e87a40a467474356a78b725a9aaa4c5b9258d46361f59205057642548c65179a2f24cbaa1bd4372a0942ae7a584691262474c8ce912127f64ff490183eb273e57e47a68cc921564b64aa45439aece42648538f4b2c3e53c4b6281e529955d9e84c90a71e964cbcb199409125e1ed4bb34e27a14e3d4c41286352c654eb672287cd14664eb47139312a4e3429c938555b9ea2556ab46ce631cd6396cb1f53b3a76645046d88da92c1540866d4966a9fc336a47f0533b8b2a4cec8108feaa3fb422c016832d2d1a47f2856c8e71c69471685791c4a0ef24c48ce9121215a41da715d31d1c564c6ab62c75b2d8a4802b48d0a71e1e4674b48912f9262474c49794052412429ca6593f52ebe023c9975321a642173c98f5437a86e5952949c8e91e02423c46c90752525549e11195269d77439c7815279a0a217ac80d53b59d4a102c79c4fa395c63e8abafc931233a4484baf907787d641dabaec7ad212a07d4a818d55232a2484bae93fb1d62429499794cf011e4ed431a967f25b14ed63d69584a78b39dc9e24f2da0da44444908f2d1e5e3a7c9e2ce7927893cbe79793b4ab4f39146f393e89d2f59e47d54eab9d564efc9e28e9720c64d4a8dfcce5284e46fc9a3534da3ea523a919cefd24664d328c5d18b29893a2675288971e713e5672f91f70d06484a706c6830a9e35d2b93d2131cbe5c9cb1f90f71c1a477a6f9cdf311ce3e52af8d40121f723b49cf4dd5948a4e0a8accf4b22b2467489083eb273e3d348558dd4ac1328649af533fa0c6426c43e933ea2c342bc6249160a203291488056879bce33fcb4350779e9a4e7a880c7cf1d4a440483b83010f9e44ec8358d5b23ea5822a62d4c521f657c27dece452625428679890a09de741b47a98ef2a7174e2c78790dd02a93cceabe92131e663852822d04520823ef2aa8cf4b1dfa4224aa889211d12569c6ba8f2f2461480656b86e9265e4cc45189200ad233d2c1f5969129913af68d58fc4ace359c475e8ebb24f159c6b388eb51d6649e297ac74b25e947aeb238fb09ce339e473b90911ce247ac89791bd27893fa68538e889c7f3d2c71f4edf800e0a8485386b11e963b7ca644f959b262f54983518da4864634a214e3599fe22b46eb5053a0a6444c8cc958d23365412901d0af240554fe271883f2a7e38d49904f9f88d23d2c7d8893123a646747cf800907d6540c9cf8f951fd235d27cfc1dd016a35d2a36cd0d0f9e)))) (q (q (ReplayFast.packedGroup 6 0x549c08b863528a652fc7429357125209846cc91350c464424ace9615258d5c4689294fb276a3d4cb888d5b24d6494c86a91d72b3a53f49b493d523fe42d403b8ed89f9b3f34aff9073a86e55b28e1d09b214e21f447c91c2a6031b741949300a73b364cb2d573ba24a52fc85b8d932e8a596c6d492bd23fe5cec9ce96d126a6477cace90d52595366eb5c8d9b1f9140a613e8ecea2d336a46fb8e02a5ff52fcb46913f2c5a36a46868d990cd6370484d90192332444c8dd959d1dbe459497f866b10fa07248b452ffa24a1b7478e93df257a405c97f5699a13621f45b29698a2f7394c8928f53214e426c85b8fe11afa450ca0c91132492531caeb8fab2e8a4af4b9d8193012a58cc358959d2d3a19dc9aa91df22f607ba729cf53214e426c43e88f91ca55cf6b3c96412002408c7d555d3a132429ca5f8d0d1afa450c47c9245125e4cbc86a87610c6a4af4ae992132e7a18c492490291bc64b12701cfe11afa450ca0c91132492575c8e78de31f561e7c70155279fc235f48a188f924e2481c90989312b9a50648899249239e378c81f92c4a04757f46d48fc89ee336f47b88e549ca72094b194fb59f6a59046e08e531b523fda7b8d4571ee24544811952720e63dc484a92d92c824d6c7da90431bc238b2811c7452249549e7b891512a4e382c7b89073212a4b64b3c8fab1bd6408c6cb90371c59408e7b8915121ba52fc82b968d227d549e3a29124ac573784b1595272315415e78793fea6b742549ad842b10fa00246aa8ffb20ad387e6c98e1f27bd40de81b90231ba237ecb1690872d1a539c6f6913f22823864ace95512ca937ce6da8db91be559c66da9670a9f753ecaf35191a80e464492a51499f364522800d4fb20014a9ea7d92a6a33f501c8cf4f29a9f63ca4aec5413a80e3ca4a094f97a80e3e5ab63d4072d8d4edea0393b71dfe5c3a95ed407257952fea7d94bea28753ec8a15597a9f6565a8ccd199298947fea0391fea24b53ec892518b9b7236d4a3454c3a986462aae9d4072ba55756a0395d4a2af366c8ab960a9d53444ca734f719caa3dc48399457212a4b646d58e0b1d513a1e7a2939e9d5343747548e8720d6425496c8efd1e1e429c7848ead241258b4ace4e87ad1a44fa754d4fb21ba3aa47438cd922493aa6a7d90dd1d52539466c91249e1324c478492009d0f425477e8e871d3a3a947f494b09ee3515c8398e5529f63bf484a92d91b5641ac7b8927516ca303c1419125269a5bc293ad40729f63dc470b909525b23bf493a94fb212a5b047b88efd20ca501c7b88e17212a4b648608efd237e43f495e93e72a22425489c88b70bd258d4a785065a24a41947528fe929623d54a815065a12a4b64b3c8fab20ca560411e832920664c72832d4071b6a36e47f0909525b259e47d5906b21823bf4a889065257a568c58b9745270251a46ed8ddf1c8e3f5486696f1001224848bb8ead258e42947dd5275a97e4f9c95e90a924ea5bc27cace5f1f2a484c736854f2cdd3d8e7b18f6b2cdd3976b2a914129cd3bc66c99306a69b501c70b800912424d34a478ef11cba3ab4ace90a92b464af293ad06b001249d4490531da63a43549979483000d43f683590a90ec24cbc49786e924eb474c7568f0924e93dc6a7d8f7120d6425477e90fd1d4a36746078d2d269a478a6cecea5212a3bf47f494b11eaa540a87ed0fd1a5a5a3489f50fda9f636d46dc94e5224a3f8484a92d92cf23eac83596411dfa5b0487e8d9d28d23854a7d9407224a0ca483591d328f653c482e9065257a30c455193009c2b0024b784f71a97e3dc45b28d2d050638548924f719fc2425496c96411d523a1cb7894fb1b6a36e489294bf001224846aa91d3232a3c247b88fb52bce51a4b148f9b1e22429c92f933121aa28c49908667229158a6aca96289c2b44fcaca8e149d0f3aa484a906b25b23bf445b8e8729e224c48e9800929624f5cb46913ea7af3c4485393d71ea23ab2754d4fb1b6a36e484a96c1297e41ac7f092d92c8259e477e8fab1d524254b608efd1d0e001cb78906b001224848e9906123ea3c24a13948f24be429c3b0973f24f53aa68928d9d29da51a29a6c009269a248274ecea520d6425445b94f11d3a3aa49194f55a0d612fc3548f551f013fa6835800912423fa48e991f51e12523a6ced4072e8a5ae46cd92bd20ca3f2287ed4fb280e36d46dc90952d8253948928fe125b259e47d5906b21823bf4a889065257a5d14a34874b21fa379483590951dfa474c7c08f09097e540c4908fe92c52523c22991f51b3a4bca87ec0092de13d56498912123ea50047aa93d89fd33d4c7f45065a152419487e927b0dd15396a728b6523a63c24b788921240e421ca0254e580125bc29ffd20727fd46fe5b2906b212a3bf4a13887d19ca24c48e991bd237e2b140048eab29ca3a7c75089d31bbe3d0c7a98f5521ee3d547a98f4319ca39dc2228c11280a35d430c82111e7a3d04a13849b231e43ac46c953322d143de498942716ca17d41dc95b31c1e53a487b8f9d209a5d3469391e921ae4fcaa88d4072c8259e48cf8fb59b523ed2839d0731d7a544272ed1a51ed6397487a4ebd9d7a4f1488894e325093af66868ebd29f646e4a7181f521ba382c70c804d0e8a449472a9407212a540c0048d552c524654853932f0ec2575292fd32f24be42948538d750e6a) (q (ReplayFast.packedGroup 6 0x46648898dab24923954a638de31b5237dc72d8e632c5a575ca89950d207e3f247e68fef1f553d36b0c8d0d1b3240646fa8dfb2c5a55b4ace8e451bce4fa2ab6ce631cb655b2a60cdfb1cb6398cb1691352b3a55b64cb8a2d28793c8e7918d2d2c5a383c84394e89e47439c7b88df51e46378c68690191cf239dcae689311f9636a46fb8dfb2a26543481f956d22825504b0194c11f56364c7a693e8aadb36a46e095d7239e3eacbc586772ad93c8e68690191e5237ec735962d210e3eac6f28d9327d23c8c7a6d0872c5a52fc87395cd1262467489083eb1e9a5a34a5f8e41227e481c8928cd92df13d36ace89971e9a4c127f7c6772b660c3c1d8943ca2d345a47548fef1e025864b1696769e0358b47f78f7122d258647f08d7d22864ecc9248ea929ce450470790871e4637ec6fb90871c1e4264a5f8ea51bc63c049138e17214e50dcb2a91df206a00f42058fe721c638bc9989365125e42c46c44e9b9d36560c9df56779fc235f48a18f7127664924b3b90dd16ca34b414191251c1e53a4ace89b1205237c47de56779fc235f48a18f7127664924a739141210e59dc89789311c32501292dcf91273542e66f890992c3e3e04a789655217222dc81a8fe7224a38bc92d512fa372383c6f18e17215644bab3bd0871c1e4264a7894e9116e385c89755b3a3be385cad94fef9caa45a47f78ea89f5f3f847d596792cee3eba7f7cf711fde46246968e0f210e58b4a745189ac5a3a5c7f08d7d22864ecc9248de31bea46246fd9082a313383c8439189227e3f846be914327664924b1d94e72282383c8538f0f1fc235f48a193b32492378c84c91b92156587ca1c94372b3a43e49978eff1d263e6c28a9193296a365c6d48db12cd636e46da8de503fa395c925901928d14cbe31a8fab265e59e47908006ac774494b1d912f22813fbe705962d1fde34b4707908729d13fbe7f78fe11afa450c7b893b32492378c84c9335297e3d4c8538f0f2132519471388251ca647f4b6291df2dae3ed299ad125266a449485394bf21323dc47f09647194224c4374961f29e24cbc82e819320e64af48a097452ce14cd68c59335297e3d4c85390991262474cbaf961b299624bcace967921864cbc9988fab21aa28c422991490cce4c6a99ad61f29de42e4a7391412caa37dc6fc8dfb206a3fac99a8d871c5e4d927f7d68d227d3a5e7f08d991b2e3fbc74b512fa24a383caca959d1e96429c7888f0f213246e4897961f29de50dcb628b5721f24fd49cf893f22f158eeb38832929da365cb1d918b2c42582a855d0a72132474c855892f2b3a4cbc9d6863521f13c0684394e8a44f52fc84c906b2c3e24c424d91d3244e24bc7809405149a4a4c9444f01ac36429c7a98f011d5a427c6ba56479ea6586c8e29679257a5d147d5572f9c625cba7b0d4e92b3a3d84767502995c640a28b4ce0b22d14a269448d74a2d358648b4964721ba5c4484c95c922f65a4473b8e7922d25c44ae489311f963e6443e978a9f3345a452297111cee39e4ae489311f9645eca5f91d3125e126c8c787cf213241acb2390dd210e5a3489f90a726623e64a6e955b00ee3c047c7927b1dca1eaaaadd55b1ae95a46892962d210e4bfc70c912ea2f75724890800f1cee39e44988fcb0602585a8b4d6192c8e43747b891692b9a474c49790991fc245eca5f8df72c5a421cb46913f214e4cbcb9e91252d224bfab9ec87d2ba545ee86e95cd126245ec903968d227d45ee8bd9124a5ff3364ace517ba1ba5a3489f8cd92ebe58b4ace575f9ea624c485394cb233a0facafc883b2ebd45a6b46913f2c5a36a46d58dc11a1a45a4335917b25fd591eb2396191c165cf49d8866b2d3219ac2b1909b1a1a3dc46d4962d2d1a44fc8538f531ca644948bd87cf2c0257ec6968d8123a6467486290c3125e0fac99790d52ada4c0cb43940729b64952b43c6a12b395a66a5f962d2d1a44fc97f8bd12c02474c8ce8ac5125e3b7cb4c959d224a26c4b43573d9a1a3dc4b9e8f711fc23704a298dc11a1a36a46fb968d227e429c7a99527224a3e9c84c8d2d2b9a36048e990c3125e4cbc99890d5146245240dd931e9f4f3f846be91432832444c92494c72bae408c7d55453a97e36a46fb962d210e5a3489f8e032132574c69695cd224a5a44aca959ca78309f4abf5647ac323dc4b8896472b9244840078e771cf224c47e591bd06021f3c5228d0d27265e2c9e09453297e435443e90c5219a3e9c89256479c165724890800f233a0fac8e9892f1cee39e44988fcb0602343480c8fe11bea585ca5f8d992c8e378c8e88e992b924484007919d07d62d94b1695489d3358b4a5f9121001e46741f590991d323864ace82832dc23a1c8975647a97e42646be914324925354735962d210e5a34a7d9647227e429c997863521f2524cace8f4b0b724afa7ccd09916ca3e62aa4ce992b3a5b84aa44e99ad0e433474c54938f9a5a1a965cd7d22864924a6a962d2d26567463092caae23382c7f08d7d22864664b46962d1ee250649248de3210e36ac89f90a72e22261433591c3224a3f34a5f95972b3a3b7ca49944522ca477c73e9436ae233f846be91432c5a383cb46913f1bee36a4a0c92491bc636ac6e090872226291468691cf207e403496290f92e223f846be91431bee50649248da91b563704b46962d1bf6343480c879b11f2) (ReplayFast.packedGroup 6 0x55ccb458e8b1d1a56ccb3c87cf240a474cab98e8b1f6242447a98efd1a1a5d1495e87072de2370c79656799f5659e48aa81f50a9a495ca7e8f70abbf439ca5f8f4d21ca444c6d595d70ac6577c6d581f5297e3d4c8738d0d1e9a4394a808dab2226466487394bf1a1a3d348fe96530ac607d47a98f4d249a248424691d72886188c9dd9660aca756cc5af96532b3a473c5749392aa034494ba2939d257a47fca808095215e0024a67917729125b449c555df9f563a94aef978321dd4b76a8290011e524664b1690872d1a158c83587cf227e3d4c96e94bf1ea6421cb168e6b1b6236a468693a3104a47f4b748931238a532c95e90332ed54b7689292dd297e3d4c8739745273a4af48ff8095215e5334a5f9745257a02549ce91ff1b263d4c873968b2b663e5c383818527361dcc4aa851d28fe51e48eb8ee724c2510aa66d59d08d25334b6852dd9f560c0475291452f06567496e968b001e56cc89094351e6245ca9c9c1ab233538c6a5f8f4d1fc235f48a18e311b5236c46fb8dfb1bea396c7318e6b2c5a421cb46913f27263d348f2959d1c6a22b4866943d2b6642b435091251cf252fc7a69199222636acaeb81f51f563a94b79879b23f2473cb2a9047007a4cea9c9d505249240047949199272652fc68690191b2637949f492e1224a54fcb7c95b3238e567463190f4a7273eac180939322023a948a294d5224a5674823854d1c6a406c93c86a120664af4b0b92832b6602543838eaea5c352fc7a993a3104a5ba4498919d224259fca6585a927b241f497095f323fe56740678e34a87b1a0c2a7943caa7f2b54a9f56f9992a5be2995d047265539e63e78e791cee5174498849b1f96463c0fa8563241e416a718d4bf1a1a3d347f08d7d228638c46d48db11bee37ec735962d210e5a3489f95fb1e6a3bf47a68e89212248143e7975d2de2474ca77959d091a3cb4ab98e3503ea158c74686a114964adc9ba4e899e9a138ca5f8d0d222636acaeb81f52a02002493591771d123e947d5959d1d4a3ce48668e349e6b44949468f35222636ac6f295d721fe3eaa79ad4bf1ea64a348898dab2bae07d487f8fab2a0200248bb8f3503ea54046aa8ffb1e9a22b471a8cff215a17f4ad9936522c6381471b9149239e09dc9364f359e6a5672afdd50524923ca48a091992bf652fc412972eabf7449427195fb297e3d4cba28e89257a5be43ad959d2c4a4712afdcfab27263a948e792830a9a422c9534e31a97e36a4b1690872d1a44fc7188de51bce56747d295051e5246648a28faa9c635a3489f90872c5a39ac6d88da9297e34347a68fe11afa450c71890312076411c8fe91252bf6421cb168db11b5252fc8aa8ef11f5639c48cc91131b565954aff91ceabf7541492490011e5241148a094c32936158c3e794c7115e4e4c5e896012bf63eac8e9919d218a2b143b983eb2e7538c6a5f8f4d1c6252fc7a68825220a52fc7a98d0d1e9a4a348898dab2bae43fc7d59053251a444caeb8fab1b563d3471a8fc5215a033c95b92349f8b34347f08d7d22861e4c7e2911322d2454cb2b97509f8b3f147f095d7239e46ac7d5900d1be63b44ad991632291414eace8ae90356414c9e08f56a20b5414794972f233138c68928e311e9a449493c92bd297e4414a5f8095224a3d4c6868f4d21ca4384b4e8e350d42292cad991ff1e261c1c19294892c3a51e49c58ea50f9e3eac6e19678a20b5674bae91131b56158c8828ea52bbe225c8775105abae52fc68691051f564b249ce83eb2da247fa718d5051e5245048cc8e31272645148e7902d2b3938c6a5f8d0d1f5644149ce969d17a247fcace8e312da14a9e936859529853a26a5f939d23fe5be4b68959c9f4b52fcbae91131b56575c0fa8fab1f4a00249358e889de352fc686939d1de25a748ff8ad52b3a4a9cb6851559b6236a4b3c95d71fee455488951fd9e9a411c81d9031297e3d4c7f08d7d228620948fe8f4d208e40ec818928d2332444c6d59655239e158c8f188af08ae4b240e4922d091a50fca648c6b2bb947f69249001208a530ca4d9245089647f41a3907526494416aeb9105239d370e0fa8dc32a695cbe880867327463eacb9796e92b3a467471a85a9019e4b848ff53c1aca64a9e8bb8f132b654adead98f71830a47fa87fd4bf227643fcaef528da12245a69229204a20b3eac8069104a65715349954f4d9e9a58b48b496192ada4a348a84ded9ba236646f65169a2d23f847a68d7d22863dc49d992b724915a9e3cd96a6a2d33d3495b9168a457431c91592a69f473e8c9e051699a1a3d347f08d7d22863dc46fa924920023ca4b0c91691bd634346cc968d1bf6378470f908329aa44fc8e191250e8a58aa6f5d62d1e9a37446fd8df51b3237b4ace96192d1a3eac6f590bf1ade55c49f49785227e530c95e8ddf25aa535485386b1211e064c8619632a2d334346b594bf22d2387ca6a95ff25da530a70fcde12f0945a66f094bf2d1a3eacbc294d522d2409c70f913f22a21d147299124a2d337847164f4d9ee23d3475491692c323f846be9143276649246f190e7213255046f190e71bee396c731962d1fde544aaa0cfaf1bee539ca869141207e55047da832d24c62abc8e99121237a2b140078e9a9e9b45a47a69169297e3f34791917b2c313c8e79196189f9b52fc8b490e71ee23f846be91432832))) (q (ReplayFast.packedGroup 6 0x466488996552ace4224190945d15d25b848f292312a0643d400490f122ee43ecba9545d9c1e58b484394e91cc6343480c959d28ba35f4844906d21ca52fc7538f53104a48e4ae090d70a862864b93914b16be42b47825239864242244909238a98754149248f2922824664a6193a3211643449228931158a4404b709203257a4144bb590472b1a418ca375101a10e58b47318d0d20325674a2e8d7d1c1e4e8ca7490e5297e4404412967f1f56570497090d714322d7cb93545d9b32569a8face1923ea517449894052eba567495c90e71c2147d684e8d7d28ba24c483594bf1d4e47d4a028f5328021aa482d4f459c1e3d1482b962d210e5864a74956d2d4d415e82b8e0f1e8a37dcb1690872d1a5864ab694e92dc23ac46be84cf214e384c8a19641275e38648dc973d2832492484a918d240248c49cf8d75145223b4ba9573d899e42647cf973d2ecd3d1668690571b324064ad3d62d2b4e56727cacf631f3a56cc7ca8f12a0af384c8a18e0f297e58b4843961929d223e490389312b9a5064924945720ad3ac67588d7c9b7f36fc6be4eb39d6635f284ed09d1af93ad675a8d7c9e9b439cb534ded9bf637d4b168ded2b3935f66be92d11e993d268358f491e8a4b7c1f5919d2a36512a8b8c72317fe45c4a524d7d9c1635f288cd119274935f66be91452d1a44fc8cc968d2c5a37e46fb8da91b56444c754929b1e9a35f48208de320765434962965521ce0534909959d24a6451c4fb96a70c0a42cc6e094c7237253ec8958fc929c24e128a3d1991e9a37e46fb903b2caa494cb168d7d2082378ca86814d2b3a3aa46d584e72d1a4b1490990e72226531c6d491471b824a6c8608e031f5642346cc91b90ac639bc89284e3202e4e749809165276e47fc8628feca28b45147f08f4d1f063d5c873814d0be2009c7af8ecf2b3a56cc4fb8df71bf25a34a73913f228240ec7a596552bf244dcb0f8e0f2c493d5e6f18f4d1bee3c0a8a2cd0d2032378c8248fe1228a36648e88f4d1f0646e47ab90e7029a17c401393551ebe3b3cb1f959d2b6644fcb1291591e965c5c83b907d2a7945167a68f83297e3d5c0a680271ebe3b3cace91451c1e53a27abcde31e9a37dc7814fe19e9a3e0c6f18fe11eae44949958faf234a439c0a685f1004e3d7c767959d2b6657d474b8de529da45048c58e0f273a58946fb8df9276e47fc81d96b52ca957d67a68de326563ebc8d2814d1f06009c7af959d0be256cc76790e7208252fcafa95af2282383cb128df71bf2587c81155afab5e582c95d8d952e114cae7a68de326563d347ab91251c0a366c0a693129b37343480c8de320923a5c8e88f8321ce17c40138f5f1d9e58fcace95b3227e58948ac908b212e366ca6391411bee37e4811532b9bee3c0a811d03b2ca938166868f571e9a3e0ca5f8e051bc63d340a68df71e05381670290e70be2009c7af8ecf2b3a56ccafa96012046531c8a08df71bf239ac81d96252c3e5952811d1251e9a408c7d591472816317499555f595263d3c498919d07d657e4afa93a51e6e5012702cde31e9a37dc7814f579e9a3e0c6f190411eae3d347c18de32092343480c8e051b3247449aa94289eaf3ebc8d290e7029a17c40138f5f2b3a56cc6648e0f2c7e37dc89f950b1e963d5c3cf83eb1f6a467478651a59e9a37dc7815355a1ce05340138f5f2c7e56749aa913e9c0b3d347c194bf0f9e50a40a685f1004e3d7cace95b31e9e1c8ca83d0e72a0d50a66f18f4d1bee3c0ab53cf4b15d25a9a737ccc91cdd494eb168d7d1e9a37dc8208de32a1a0534ace8ea91b56139cb4692c52426439c88994c71b52451c6e0908725364304a5f85630896494c54996931c063eac7379125273a47fcb688185285139be7a58f571cde38126bece0b1af93d7e7af91a49afb3d347f08d7d22863cbc7a68fe11afa450c68690191c6236648008d0d1c62366480c8da91b62396c731962d210e5a3489f95a72b3a4794bae91131b564664aeb8d0d1b3240647a691b90ac646ecace91cf1e96575c8368ae9259e3bf485995f124994b3eb538faaa39f4494a7d91cf21264b3c33580091aaa49ac7fd90171f5648bc95090cd0ef24354a5491fea00354149249001233236a4b16968d2b4e44fcace975721ce526cb168d0d20323664ad3959d08d2421c7a696cd2dd1526e89296b909c6526cbc5960321aa4a9a797d3b31d524924797915721ce396c731962d23ca4ae4ace4f2f9fc235f48a193b324923d346fb8df91cb6398cb16968d29ce44fc8a0903b2caa3cbc873943d23ca484cace8e35215a1a847d78ea52249455e7a68df71bf25a34a73903b227e450479796549bcb53b46f29157231540ee81d803d0b2a3faa752d4bf104a00b47a98f112122193c75288b729e224c488e93fb1c1a59fc8e29519126d4cae806932a9e5f3bf4848952f1e5e5b02b66cf4b1262448490192bd2d9a56cc6318be327b15d5e2348f4b1a1a4d5489296b92936425c5e8975722b24674ad983eb0ad620fc9cf94a90ffe47fa9aac4691e9634343e796e92a0e24c4ad992032d9a4af2ad3cdf51bf6569a80bc6dd1b320ca49ef8e2b202e43549aa53139c8a379c4d88c9526254ae672292b89c6334347a690e5297e38c487392dd1c62439ca5f8f4d21ca36a46d8962d210e5a3489f95df2122481473887cf251a3e7c8e991252b3a) (q (ReplayFast.packedGroup 6 0x378cad994370cee4234baa95132a9647fc873887d01025022b9ecfab2ace444c3e7950720825cf4b0c546f9afa58048e98ac520c651ba914cdbf218235f4afe90631a1a52fc6d88df72c5a48a46e88d7d1cd637dca5f8de32bfa07246c987cf2c02417c7a791d31e662b14781933f2c31364e6df8d7d1ba2421cb168df71b6252fc6f195fd2332444cab38fab1b265d8c8ae8ebb1ca9364e6be90c11ba234346c981c91bc6418cad9957d0cee50dc0d5954b211e22bc43e84cf26a65594793944317dd48a68928ea71f56559c8a091130f9e58045e8905f23a656cc5629229286d3a9e6be8dd11d4e378c8318d932e8a4af462b93072b660b047cb935f2a6e436c7fd90e7244640c4a8653079ba22b5433b93069e673ccc6e8557d9ba2378cad9959d0cee55f44739513180e4bea7a7cd7d1d4e3d3c8b88723035645cc7a48931093646749e983eb2cfe5afca2155fd9d6241246e88dbf1bc6343480c95fd1b3247448dc964128163ac48248dbf1ba243046f18d0d203257f46cc91d1237259049d7903f1ff253ec80693df094e5c247d595672226421c6fb8e632d1a54349aa913f21ce574c72a540ba8163eacb759665254656348ff9113064a421c3e7962d2b4e56ccb1296e10ffe4edc96f83eb0eb60aec8ce93f7222a45cc7a38e91272d5cf6a60973caa0f3744962950d2a0e56cab84cdd1207e1e7cb8455fd9a1a57f48898eb1209235f46e88d0d297e57f4b46962d1bf637dc8438e0f1d4e378cb2090192e0a35f46e8962d1bee421c70794bf1d4e40fca8692c521ce56cc50c90671ba241246be94bf143237e46869019207e40349f690332d1a398c72d8ea720aa414489f957f1ea63604696909924e24f1c86195cd224a43c48e98a2b21ea1dcc4978e2b2662433492d5067a57a419c8b38d912a721d6c8ec94791afa419c49f8e192b26523aa3cce55029a3ae4ace5705a8163eac6c993e92e0a51e46be8dd1209242746868dfb203258b46c997051bc64fa4b4687cf20d6421c7078ea7202a5d149ef91252186388c33993a32d8e44fca3691b712624f34a6586a922bd51e695e91671b22315c3ad9479218602549ef913f204e3904a8692c52b3a439cad98eb99e9e3ae2afeceb11b7e3744b2095fd28165634b758faaabfb37446df95fd28cd41268248dd0a18343046e8cd7d1ba24eccb0880092efa384c6b78e5ca49341449f64dd19a1a35c48a18e131ba24924709919b1ce65474892519b9c32466a924d2491e5237ec6fa968d2a9e36646f68de11c3e547484193e929aa4494968913f1bbe5864574909b10fa55b485394092c6616e486192d51f55553ea8e91252a9e387ca6a94bf210e58b473581c9240e53a2aa7d2d12c31481e75a8eb110fa426c903954f11f207bc1fc8eab268d39ce73992d11ca939ce73995711a1a4394b3695d5215242546f08d991c1e38b48a8902721ba4f7c861962d210e37b471f94e8aae334346be8e0f1bda55c495e8c5720ce58b484394e915d258748b0519b9c26466c7588e1325a2383c70594bf27fe59b47b18e1325a24ffcb368e0b1e893d8e7b18e5f1f3a44fcace8ae9035648aca09519baa3a4492a09d19b28254ffe7398e129e8b52fc7a288f927fd3d16b46913ea76735f479493f89c27384c8a193b31e8a449470991431c1e54146df8d7d1c1e3d1489290872c5a53a47318e5b1b62343480c8f9f2332444cab38dbd1b325ae436e95a72b1a479484991e323da00246aa8fab1ff60ca491190d51c5536f670790872c5a53a48368dbd1cc6396c6fc8df71b624494a5f8f5328ae439481d965521120c84b458d7d1b7e3ac4a5f8ea72ace2864ad2914b20c64ed4bbd568b89c656cc41f968b2b3a4794a97800922ee5b448ff94a9280e5b22a2bcdbf297e36c4ab38e191c1e421cb1694e9224a5864a2b9095240256146be909d212a429ca5f8f531d4e41b468693dd2ab2500462b8ecd1aea116c95e927b22965d140b58fab23463a349c155859242478a900d0a71ea64804ac294caaa0b54149248f29228246646d8962d210e53a49a08dbf1afa3434b5c86dd29aa4ca45e897711e3a3eac8e992bd065242bc71590d5279d4d066be8e0f210e58b4a748f291a1a52fc75393412c5a384c8a192491e5236f43e7919f2b6652fc8708cd92d163ac46be909d1c1e421cb1694e91ea63a9c8358f291a1a59049d78d2d2b9a36044989121012a500400792bd08b65d147d5932906024b2c728878d11c647fa9a0d59d2c4a44b47d58d932e8a596c95e91ff18ae113c9a053b3a7663aa49248eb31d6a35f484893fd126251cc9df94492c22386470796731de652fc7ed977529de4494aca962d2b3a421cb124fdba122002425f8fdaace735f4848961100121aa47ed4ef39afa42747538ef32ce63d0c9e9519f9d6235f4a5f905f29aa36bc8cf568b99fe5a2abbdd19f2b193e7e6be8f9f09c64244bbd8f112eba56746f395972b2a33fc7538f532d1656cc50c8f131f624f74798892128f25bc4921868327a93c4e788893123a638347894f9f9afa4244bbd8e0b1cbe3d8c89f8f9f2b3a4bfc6f395972b2a33fc7538f532d1656cc7ca8a1923a651e47988fb0ad171a84b458dd69e8b36fc6be8e0f2c5a421ca748f451bee37e481d8db11a1a384c8a194c31b7e35f4707962d210e53a46fb8df92076398c72d8db123ea) (ReplayFast.packedGroup 5 0x207a35f47168d7d1bd2374281ecd7d207a37426becdd11afa36fcafe96111b7e41246e88d7d2bfa3a8c6868a452032444c6be8d0d2bfa42dc9948d79233235acafe90b31ba243046df9655206a36c4b8c943700ba00f4a8b82b4a227444c6be8dd11d461f3c1808df71cd658b484394bf2e5644b4ace8f331be254348189282a97f35f4843962d1cd60c0468690191d4652fc6cc95a72c4a5c5c890800f1ba9444e88990871b6237dc6fc8dfb2c5a5a34ac69567207e40349f6903329f6378c6e88d0d20323664b5c9135224a567489d8d5b04c24424a52958915d24b8a6f1cde3258a5434b4995b321ce24a46ad800f24d6102c50c8d9125b646543b99537257a510c9cd907b20aa41447c8913f2c324f7499854fba092374481f968d1bf637dc6869019297e53ec6f18d9921065434ad38f4d227d5846b0893fd28923aa46ad89310eb60a8448d8351212e3ed481f8db11bee39acb1690872c16450472d8dd11afa40fc7518de323724b14a8695b321ce36442058eb9270e3f4cadc959d0e2e22dc8648fa31f0242847d44e5b9ba2421cb168e6b1cb637dca5f8de3258a5434ad990e71c8a35f4751962513ee4e841d693869c8b56747d18e45217243746968f60a12f35f49fe89312c222b143ee909724c62abc196959eabfb57f475494731afa3ad46df8eb31ba23f449fc8db11bee40847fb9649207e37bc3cf950aa8e758b475a8d7d1d6637449fe893128e63f446d88df71cd6421c8109649284e44947538d7d27fa24c47359087284e449475a8eb31ba235f46cb906327fa1d6ca3996652b6658246e88def2b2e596cace91ff2c4a5b849db960c9d4f52fc753918b274656cc56a867725e94e8e6be90632c11509e9d19426abfb41246df8dd11afa57f468690191bc648a46cc91b91d62449436e8db11bee37ecb1695a727d2377c78e90491ba25a346868d991bf6420c89f90872c5a37dc80c91d12c0258948e9919d125e41046e890971bee445c8ac8ebb2c314106ad992c520825864a608ede9e3b444c78e9567257a3eac9ce93df065247fc9838e2b204e1ffcad990d52a1a04d49db90e722313e8e6e8814d1f453ac675890491b7e374491491b91a1a36646f195fd2c824ebc80c8db11bee37ecb1690872d1a569c84193e9227e377c574973d1afa41246e8909d1a1a366480c95a72d1a378c6fd9083227e2ba483693e91bbe58b46fc8df70392418c86387cf2c02425ca83946f1262410493d90a72c31431e8609049218e35c48a190192332423453d8cc92322380480a8e55208a4922846d0c11ba2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x180010000000000000080000000000800800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x180010000000000000080000000000800800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  have b29 : plus l z d 29 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j5.mpr trivial)
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  exact peel_all [8,34,47,59,103,160,175,176] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b51,b80,b87,b88]) rfl
