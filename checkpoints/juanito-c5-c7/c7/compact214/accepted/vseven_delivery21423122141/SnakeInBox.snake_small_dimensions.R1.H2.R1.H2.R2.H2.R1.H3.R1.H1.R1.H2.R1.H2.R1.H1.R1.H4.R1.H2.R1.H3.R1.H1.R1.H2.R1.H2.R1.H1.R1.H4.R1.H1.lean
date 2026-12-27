import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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

namespace Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130303738880045)) (leaf 58384767)) (.fork (.fork (leaf 4555259) (leaf 1109271653573455062324326301760)) (leaf 53328528777241))) (.fork (.fork (.fork (leaf 4407719) (leaf 141303419248833)) (leaf 452503003883)) (.fork (leaf 55777923) (leaf 96217938927759)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 138003676356763)) (leaf 51407077454)) (.fork (leaf 54483429) (leaf 68727597867061))) (.fork (.fork (.fork (leaf 4456945) (leaf 871577492225609516479488393248)) (leaf 470490374939)) (.fork (leaf 57236277) (leaf 114912724066449))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩,(endC h 62 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 133606032564323)) (leaf 44562194537)) (.fork (.fork (leaf 53746059) (leaf 1223161534422098876556561989742)) (leaf 66528305913909))) (.fork (.fork (.fork (leaf 4432411) (leaf 747749031476021552104815771662)) (leaf 461496689413)) (.fork (leaf 56498907) (leaf 105014032031887)))) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 139105066262651)) (leaf 440556167885)) (.fork (leaf 55040553) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4489729) (leaf 1015176725534081272640691126410)) (leaf 11545476112387)) (.fork (leaf 58186665) (leaf 124802288115811))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 132506789159081)) (leaf 41743278143)) (.fork (.fork (leaf 5218911) (leaf 1158785629363652716749034913876)) (leaf 62127843434573))) (.fork (.fork (.fork (leaf 4424105) (leaf 141304358904001)) (leaf 455590388467)) (.fork (leaf 56138415) (leaf 99517815234611)))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 138005152948451)) (leaf 53823291506)) (.fork (leaf 54712833) (leaf 69827243532351))) (.fork (.fork (.fork (leaf 4489627) (leaf 931005867666333557036501762104)) (leaf 473846227747)) (.fork (leaf 57645927) (leaf 123708011454609))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 137997098901595)) (leaf 48051224604)) (.fork (.fork (leaf 54139323) (leaf 2431034422976244434814670925645829369170640906)) (leaf 67626072694811))) (.fork (.fork (.fork (leaf 4440571) (leaf 822053844696854088489839919116)) (leaf 465926415121)) (.fork (leaf 56859399) (leaf 106115691307167)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 140204577906811)) (leaf 443643552467)) (.fork (leaf 55401045) (leaf 87421576536091))) (.fork (.fork (.fork (leaf 4538779) (leaf 1049843277800734667185862017064)) (leaf 37933755179011)) (.fork (leaf 58384693) (leaf 125909316427875))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 4 (by decide)),(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 23 47 6 (by decide +kernel))⟩,⟨(monoC true 23 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 132505178546321)) (leaf 39729766433)) (.fork (.fork (leaf 5014111) (leaf 1129071441495734758279226654792)) (leaf 53332555767885))) (.fork (.fork (.fork (leaf 4407799) (leaf 141304224768221)) (leaf 454113813233)) (.fork (leaf 55958169) (leaf 98416693764227)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 138004750229731)) (leaf 52615184480)) (.fork (leaf 54548973) (leaf 69825498701903))) (.fork (.fork (.fork (leaf 4473289) (leaf 931005867408065628105368862776)) (leaf 472235418401)) (.fork (leaf 57449295) (leaf 120407194820635))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 15 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel))⟩,(incC true 15 31 6 (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 134705812644067)) (leaf 46574649350)) (.fork (.fork (leaf 53942691) (leaf 1242968575382764907675556429942)) (leaf 67623924949019))) (.fork (.fork (.fork (leaf 4440493) (leaf 762606125262424593148619816980)) (leaf 464449839883)) (.fork (leaf 56679153) (leaf 106113677910161)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 139105067229307)) (leaf 442166977231)) (.fork (leaf 55220799) (leaf 85218258296859))) (.fork (.fork (.fork (leaf 4522433) (leaf 1044890913106887354177939357734)) (leaf 30238650343447)) (.fork (leaf 58384665) (leaf 124807926014083))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 7 14 5 (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 585) (leaf 132507191861423)) (leaf 43219853397)) (.fork (.fork (leaf 53401953) (leaf 1188499817268455153417153937504)) (leaf 66524279119897))) (.fork (.fork (.fork (leaf 4424137) (leaf 698225385127853240133640929290)) (leaf 457201197817)) (.fork (leaf 56318661) (leaf 101717107974313)))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 139104127590573)) (leaf 435992208065)) (.fork (leaf 54876693) (leaf 70927023808609))) (.fork (.fork (.fork (leaf 4489693) (leaf 955748349207967563039883952259)) (leaf 476933612333)) (.fork (leaf 57990033) (leaf 123709622460617))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (bothC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 4 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(incC true 3 7 3 (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 138001260109979)) (leaf 50064736314)) (.fork (leaf 54319569) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4456873) (leaf 841863304062539150880236142612)) (leaf 467402990357)) (.fork (leaf 56924943) (leaf 112711552868493)))) (.fork (.fork (.fork (.fork (leaf 4358451) (leaf 140204578824383)) (leaf 451026428647)) (.fork (leaf 55597677) (leaf 95111044505643))) (.fork (.fork (.fork (leaf 4555177) (leaf 1084492905179650891422031331382)) (leaf 48930482233353)) (.fork (leaf 58384737) (leaf 128108474425541))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)) (by decide +kernel))⟩,⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 131403384938543)) (leaf 38118957065)) (.fork (.fork (leaf 4972718) (leaf 1129071441200555326253214793800)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4407735) (leaf 141304224686273)) (leaf 452771472107)) (.fork (leaf 55810695) (leaf 97318390276241)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 138004481663099)) (leaf 51944013910)) (.fork (leaf 54516201) (leaf 69823216672815))) (.fork (.fork (.fork (leaf 4473219) (leaf 911196409186092209084383756336)) (leaf 470758843163)) (.fork (leaf 57269049) (leaf 120406925860891))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 134702322065461)) (leaf 45636067449)) (.fork (.fork (leaf 53778831) (leaf 1228113899115946189564484649072)) (leaf 66528440279127))) (.fork (.fork (.fork (leaf 4440461) (leaf 747768376060085868192602570766)) (leaf 461765157637)) (.fork (leaf 56531679) (leaf 105015105675311)))) (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 139105067032699)) (leaf 441898509007)) (.fork (leaf 55073325) (leaf 85216110813211))) (.fork (.fork (.fork (leaf 4506001) (leaf 1030033819615609697566438064160)) (leaf 17044242358287)) (.fork (leaf 58219437) (leaf 124806046703747))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 7 14 3 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 132507057627309)) (leaf 42686259806)) (.fork (.fork (leaf 53205321) (leaf 1188490447982663666200514658400)) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4424117) (leaf 688339999733990172990103502854)) (leaf 455858856691)) (.fork (leaf 56171187) (leaf 101716973494325)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 139103322218709)) (leaf 54628696190)) (.fork (leaf 54843921) (leaf 70926889590881))) (.fork (.fork (.fork (leaf 4489643) (leaf 940910596906454227163330347068)) (leaf 476665144109)) (.fork (leaf 57826173) (leaf 123709085196433))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,(incC true 30 61 9 (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 137997233119323)) (leaf 48453926946)) (.fork (leaf 54172095) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4456849) (leaf 822053845287203943693542785036)) (leaf 466194883345)) (.fork (leaf 56892171) (leaf 107212249784323)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 140204578660475)) (leaf 443912020691)) (.fork (leaf 55433817) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 4538837) (leaf 1059748007188411278803332268172)) (leaf 47830836387863)) (.fork (leaf 58384717) (leaf 127008827564131))))) :=
  ⟨⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 8 16 7 (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 132506252353681)) (leaf 40669405231)) (.fork (.fork (leaf 5021876) (leaf 1158785629363639204299945443412)) (leaf 57731273482279))) (.fork (.fork (.fork (leaf 4424081) (leaf 141304224768245)) (leaf 454382281457)) (.fork (leaf 55990941) (leaf 99513654550581)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 138005018534011)) (leaf 53286355050)) (.fork (leaf 54680061) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4473321) (leaf 931005867666333557035696324664)) (leaf 473577759523)) (.fork (leaf 57613155) (leaf 122606218076303))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,(incC true 15 31 8 (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 28 56 8 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 135804115935383)) (leaf 47245819920)) (.fork (.fork (leaf 53975463) (leaf 1257824460501553204927940493436)) (leaf 67624193450011))) (.fork (.fork (.fork (leaf 4440533) (leaf 767577834835439091427274178582)) (leaf 464718308107)) (.fork (leaf 56711925) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 140200686117039)) (leaf 443375084243)) (.fork (leaf 55253571) (leaf 85218258542619))) (.fork (.fork (.fork (leaf 4530727) (leaf 1049843277505555235159850156072)) (leaf 33538661785629)) (.fork (leaf 58384685) (leaf 125907840344261))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 133605897822307)) (leaf 43756789853)) (.fork (.fork (leaf 53582199) (leaf 1198399711211152762293703704676)) (leaf 66526963769369))) (.fork (.fork (.fork (leaf 4424177) (leaf 713101823203226734181224775696)) (leaf 460020114175)) (.fork (leaf 56351433) (leaf 102814740275227)))) (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 139104664330421)) (leaf 437603017411)) (.fork (leaf 54909465) (leaf 70927023824959))) (.fork (.fork (.fork (leaf 4489713) (leaf 990414902064898750246514917392)) (leaf 478410187567)) (.fork (leaf 58022805) (leaf 123709622509781))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(incC true 19 38 6 (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨(monoC true 12 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 138001528610971)) (leaf 50601672770)) (.fork (leaf 54352341) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4456905) (leaf 841863304062557166928214392852)) (leaf 467671458581)) (.fork (leaf 57088803) (leaf 114909770817677)))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 140204713140347)) (leaf 451294896871)) (.fork (leaf 55630449) (leaf 95111849844781))) (.fork (.fork (.fork (leaf 4555201) (leaf 1109252612881106658073752371264)) (leaf 52228882915351)) (.fork (leaf 58384761) (leaf 129207851573347))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(incC true 13 26 7 (by decide +kernel))⟩,⟨(monoC true 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 130304007577645)) (leaf 58399683)) (.fork (.fork (leaf 4563499) (leaf 1129066605497276867736515969096)) (leaf 53328528793625))) (.fork (.fork (.fork (leaf 4407723) (leaf 141304224555201)) (leaf 452637237995)) (.fork (leaf 55794309) (leaf 97318389293101)))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 138004481400955)) (leaf 51809779796)) (.fork (leaf 54499815) (leaf 69823216607263))) (.fork (.fork (.fork (leaf 4465183) (leaf 911196408632676376074215096368)) (leaf 470624609051)) (.fork (leaf 57252663) (leaf 116008879808643))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,(monoC true 31 11 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 133606435217507)) (leaf 45099130993)) (.fork (.fork (leaf 53762445) (leaf 1228109365533442170262822191216)) (leaf 66528440279095))) (.fork (.fork (.fork (leaf 4440451) (leaf 747768376060085867642511212558)) (leaf 461630923525)) (.fork (leaf 56515293) (leaf 105014166282395)))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 139105066770555)) (leaf 440690401997)) (.fork (leaf 55056939) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4497955) (leaf 1030033818471898054197563752480)) (leaf 13745036271621)) (.fork (leaf 58203051) (leaf 124805778268291))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 132506789388457)) (leaf 42682916941)) (.fork (.fork (leaf 52822711) (leaf 1178595087991454503741959667804)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4424109) (leaf 668530540958528860065840054278)) (leaf 455724622579)) (.fork (leaf 56154801) (leaf 100617059377319)))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 139100905971885)) (leaf 54494462076)) (.fork (leaf 54729219) (leaf 70926621089889))) (.fork (.fork (.fork (leaf 4489633) (leaf 935920755438411884356153589818)) (leaf 473980461859)) (.fork (leaf 57662313) (leaf 123708011454623))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 37 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 137997233119291)) (leaf 48185458718)) (.fork (.fork (leaf 54155709) (leaf 2832537685053138941085243776625896084418019386)) (leaf 67626206978075))) (.fork (.fork (.fork (leaf 4440573) (leaf 822053845287203942044074016780)) (leaf 466060649233)) (.fork (leaf 56875785) (leaf 106115691372703)))) (.fork (.fork (.fork (.fork (leaf 4292989) (leaf 140204578398331)) (leaf 443777786579)) (.fork (leaf 55417431) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 4538825) (leaf 1054795642494563965795006758954)) (leaf 40133852209157)) (.fork (leaf 58384695) (leaf 125909316690019))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 5 (by decide)),(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 8 16 6 (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 26 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 132505178595529)) (leaf 40132468775)) (.fork (.fork (leaf 5021748) (leaf 1158785629216065251710269030484)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4407803) (leaf 141304224768237)) (leaf 454248047345)) (.fork (leaf 55974555) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 138005018271867)) (leaf 52883652708)) (.fork (leaf 54663675) (leaf 69825498701911))) (.fork (.fork (.fork (leaf 4473317) (leaf 931005867666333555936184696888)) (leaf 472369652513)) (.fork (leaf 57465681) (leaf 120409073868827))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel))⟩,(carry (bothC h 18 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 657) (leaf 134706081079523)) (leaf 46843117578)) (.fork (.fork (leaf 53959077) (leaf 1252872095844639916863203786938)) (leaf 67624059232283))) (.fork (.fork (.fork (leaf 4440501) (leaf 767577834835412069279418597398)) (leaf 464584073995)) (.fork (leaf 56695539) (leaf 106114751766697)))) (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 140200686117023)) (leaf 442301211343)) (.fork (leaf 55237185) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4522453) (leaf 1049828770395719859609753681960)) (leaf 31338296188937)) (.fork (leaf 58384669) (leaf 124808731320451))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(incC true 7 14 6 (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 28] (by decide)) (by decide +kernel))⟩,⟨(endC h 13 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 132507191877839)) (leaf 43488321625)) (.fork (.fork (leaf 53565813) (leaf 1193447346517305449837751713954)) (leaf 66526426865689))) (.fork (.fork (.fork (leaf 4424165) (leaf 703197093815532109814848192524)) (leaf 457335431929)) (.fork (leaf 56335047) (leaf 102814739554331)))) (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 139104396091565)) (leaf 437468783299)) (.fork (leaf 54893079) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 4489697) (leaf 980510172086854270676569718796)) (leaf 478275953455)) (.fork (leaf 58006419) (leaf 123709622493385))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 138001394393243)) (leaf 50467438656)) (.fork (leaf 54335955) (leaf 68725718556749))) (.fork (.fork (.fork (leaf 4456897) (leaf 841863304062557165278745624596)) (leaf 467537224469)) (.fork (leaf 57072417) (leaf 113810124972175)))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 140204578857083)) (leaf 451160662759)) (.fork (leaf 55614063) (leaf 95111849812011))) (.fork (.fork (.fork (leaf 4555189) (leaf 1084509830362490931464203714614)) (leaf 51132995575837)) (.fork (leaf 58384753) (leaf 129207851311203))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 132503030833321)) (leaf 39192829977)) (.fork (.fork (leaf 5014110) (leaf 1129071441495703231432567619656)) (leaf 53332555702301))) (.fork (.fork (.fork (leaf 4407779) (leaf 141304224686305)) (leaf 453979579121)) (.fork (leaf 55827081) (leaf 97318524526761)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 138004616012003)) (leaf 52212482138)) (.fork (leaf 54532587) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4473257) (leaf 911196409186092210184164016176)) (leaf 470893077275)) (.fork (leaf 57285435) (leaf 120406926319643))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩,(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 15 31 5 (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 134705544077493)) (leaf 46173003905)) (.fork (.fork (leaf 53926305) (leaf 1228113899115955198964373258352)) (leaf 67623924883483))) (.fork (.fork (.fork (leaf 4440475) (leaf 757673105447744466510940487698)) (leaf 463107498759)) (.fork (leaf 56548065) (leaf 105015105871919)))) (.fork (.fork (.fork (.fork (leaf 4260223) (leaf 139105067163771)) (leaf 442032743119)) (.fork (leaf 55089711) (leaf 85216110829595))) (.fork (.fork (.fork (leaf 4506085) (leaf 1030033819615609698666218192928)) (leaf 18143619768329)) (.fork (leaf 58383297) (leaf 124807791796355))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 7 14 4 (by decide +kernel))⟩,⟨(monoC true 13 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 132507057823917)) (leaf 42951385169)) (.fork (.fork (leaf 53385567) (leaf 1188499817268455151218130681952)) (leaf 65427989127267))) (.fork (.fork (.fork (leaf 4424129) (leaf 693292364427837485998026178580)) (leaf 457066963705)) (.fork (leaf 56187573) (leaf 101716973740085)))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 139104127393965)) (leaf 434381398715)) (.fork (leaf 54860307) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 4489665) (leaf 945862961526514563876414799934)) (leaf 476799378221)) (.fork (leaf 57842559) (leaf 123709085524113))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 4 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,(incC true 2 4 2 (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 137997233135739)) (leaf 49796268086)) (.fork (leaf 54303183) (leaf 68723570810925))) (.fork (.fork (.fork (leaf 4456871) (leaf 836910939368709853920291733522)) (leaf 466329117457)) (.fork (leaf 56908557) (leaf 107213323526147)))) (.fork (.fork (.fork (.fork (leaf 4342099) (leaf 140204578791547)) (leaf 450892194535)) (.fork (leaf 55450203) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 4538849) (leaf 1079557465668652625655670014100)) (leaf 48929945346057)) (.fork (leaf 58384725) (leaf 128108474212521))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 13 26 4 (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 132506252353737)) (leaf 41206341687)) (.fork (.fork (leaf 5218508) (leaf 1158785629363652716749034520660)) (leaf 62125695688749))) (.fork (.fork (.fork (leaf 4424097) (leaf 141304358510783)) (leaf 455456154355)) (.fork (leaf 56007327) (leaf 99517413531813)))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 138005018599603)) (leaf 53689057392)) (.fork (leaf 54696447) (leaf 69827109511271))) (.fork (.fork (.fork (leaf 4489617) (leaf 931005867666333557036501631032)) (leaf 473711993635)) (.fork (leaf 57629541) (leaf 123705863954577))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 137997098901563)) (leaf 47380054034)) (.fork (.fork (leaf 54122937) (leaf 1267728283084220674327277469824)) (leaf 67626072629275))) (.fork (.fork (.fork (leaf 4440549) (leaf 767577834835439091427274276902)) (leaf 464852542219)) (.fork (leaf 56728311) (leaf 106115557138605)))) (.fork (.fork (.fork (.fork (leaf 4292893) (leaf 140202833862815)) (leaf 443509318355)) (.fork (leaf 55269957) (leaf 85222151577731))) (.fork (.fork (.fork (leaf 4538755) (leaf 1049843277800703140339202981928)) (leaf 34636831121435)) (.fork (leaf 58384687) (leaf 125908377215173))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 14 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel))⟩,⟨(endC h 22 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 133605898084451)) (leaf 44025258081)) (.fork (.fork (leaf 53598585) (leaf 1208304440598833875863278780520)) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 4424193) (leaf 742796666782183246296282071052)) (leaf 460154348287)) (.fork (leaf 56367819) (leaf 102815008776219)))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 139104664461493)) (leaf 440421933773)) (.fork (leaf 55024167) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4489723) (leaf 990414902064898750246649135120)) (leaf 7147429601283)) (.fork (leaf 58039191) (leaf 124801751244899))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩,⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 138003542139035)) (leaf 51004375112)) (.fork (leaf 54368727) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4456943) (leaf 871577492225609516479219892256)) (leaf 467805692693)) (.fork (leaf 57105189) (leaf 114912723574861)))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 141302345244833)) (leaf 452368769771)) (.fork (leaf 55646835) (leaf 95119231787051))) (.fork (.fork (.fork (leaf 4555235) (leaf 1109271653573446052925511303232)) (leaf 52229017165851)) (.fork (leaf 58384765) (leaf 129207986053219))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 16 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(endC h 61 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130303738880045)) (leaf 58384767)) (.fork (.fork (leaf 4555259) (leaf 1109271653573455062324326301760)) (leaf 53328528777241))) (.fork (.fork (.fork (leaf 4407719) (leaf 141303419248833)) (leaf 452503003883)) (.fork (leaf 55777923) (leaf 96217938927759)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 138003676356763)) (leaf 51407077454)) (.fork (leaf 54483429) (leaf 68727597867061))) (.fork (.fork (.fork (leaf 4456945) (leaf 871577492225609516479488393248)) (leaf 470490374939)) (.fork (leaf 57236277) (leaf 114912724066449))))) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 133606032564323)) (leaf 44562194537)) (.fork (.fork (leaf 53746059) (leaf 1223161534422098876556561989742)) (leaf 66528305913909))) (.fork (.fork (.fork (leaf 4432411) (leaf 747749031476021552104815771662)) (leaf 461496689413)) (.fork (leaf 56498907) (leaf 105014032031887)))) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 139105066262651)) (leaf 440556167885)) (.fork (leaf 55040553) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4489729) (leaf 1015176725534081272640691126410)) (leaf 11545476112387)) (.fork (leaf 58186665) (leaf 124802288115811)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 132506789159081)) (leaf 41743278143)) (.fork (.fork (leaf 5218911) (leaf 1158785629363652716749034913876)) (leaf 62127843434573))) (.fork (.fork (.fork (leaf 4424105) (leaf 141304358904001)) (leaf 455590388467)) (.fork (leaf 56138415) (leaf 99517815234611)))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 138005152948451)) (leaf 53823291506)) (.fork (leaf 54712833) (leaf 69827243532351))) (.fork (.fork (.fork (leaf 4489627) (leaf 931005867666333557036501762104)) (leaf 473846227747)) (.fork (leaf 57645927) (leaf 123708011454609))))) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 137997098901595)) (leaf 48051224604)) (.fork (.fork (leaf 54139323) (leaf 2431034422976244434814670925645829369170640906)) (leaf 67626072694811))) (.fork (.fork (.fork (leaf 4440571) (leaf 822053844696854088489839919116)) (leaf 465926415121)) (.fork (leaf 56859399) (leaf 106115691307167)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 140204577906811)) (leaf 443643552467)) (.fork (leaf 55401045) (leaf 87421576536091))) (.fork (.fork (.fork (leaf 4538779) (leaf 1049843277800734667185862017064)) (leaf 37933755179011)) (.fork (leaf 58384693) (leaf 125909316427875))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 132505178546321)) (leaf 39729766433)) (.fork (.fork (leaf 5014111) (leaf 1129071441495734758279226654792)) (leaf 53332555767885))) (.fork (.fork (.fork (leaf 4407799) (leaf 141304224768221)) (leaf 454113813233)) (.fork (leaf 55958169) (leaf 98416693764227)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 138004750229731)) (leaf 52615184480)) (.fork (leaf 54548973) (leaf 69825498701903))) (.fork (.fork (.fork (leaf 4473289) (leaf 931005867408065628105368862776)) (leaf 472235418401)) (.fork (leaf 57449295) (leaf 120407194820635))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 134705812644067)) (leaf 46574649350)) (.fork (.fork (leaf 53942691) (leaf 1242968575382764907675556429942)) (leaf 67623924949019))) (.fork (.fork (.fork (leaf 4440493) (leaf 762606125262424593148619816980)) (leaf 464449839883)) (.fork (leaf 56679153) (leaf 106113677910161)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 139105067229307)) (leaf 442166977231)) (.fork (leaf 55220799) (leaf 85218258296859))) (.fork (.fork (.fork (leaf 4522433) (leaf 1044890913106887354177939357734)) (leaf 30238650343447)) (.fork (leaf 58384665) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 585) (leaf 132507191861423)) (leaf 43219853397)) (.fork (.fork (leaf 53401953) (leaf 1188499817268455153417153937504)) (leaf 66524279119897))) (.fork (.fork (.fork (leaf 4424137) (leaf 698225385127853240133640929290)) (leaf 457201197817)) (.fork (leaf 56318661) (leaf 101717107974313)))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 139104127590573)) (leaf 435992208065)) (.fork (leaf 54876693) (leaf 70927023808609))) (.fork (.fork (.fork (leaf 4489693) (leaf 955748349207967563039883952259)) (leaf 476933612333)) (.fork (leaf 57990033) (leaf 123709622460617))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 138001260109979)) (leaf 50064736314)) (.fork (leaf 54319569) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4456873) (leaf 841863304062539150880236142612)) (leaf 467402990357)) (.fork (leaf 56924943) (leaf 112711552868493)))) (.fork (.fork (.fork (.fork (leaf 4358451) (leaf 140204578824383)) (leaf 451026428647)) (.fork (leaf 55597677) (leaf 95111044505643))) (.fork (.fork (.fork (leaf 4555177) (leaf 1084492905179650891422031331382)) (leaf 48930482233353)) (.fork (leaf 58384737) (leaf 128108474425541)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 131403384938543)) (leaf 38118957065)) (.fork (.fork (leaf 4972718) (leaf 1129071441200555326253214793800)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4407735) (leaf 141304224686273)) (leaf 452771472107)) (.fork (leaf 55810695) (leaf 97318390276241)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 138004481663099)) (leaf 51944013910)) (.fork (leaf 54516201) (leaf 69823216672815))) (.fork (.fork (.fork (leaf 4473219) (leaf 911196409186092209084383756336)) (leaf 470758843163)) (.fork (leaf 57269049) (leaf 120406925860891))))) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 134702322065461)) (leaf 45636067449)) (.fork (.fork (leaf 53778831) (leaf 1228113899115946189564484649072)) (leaf 66528440279127))) (.fork (.fork (.fork (leaf 4440461) (leaf 747768376060085868192602570766)) (leaf 461765157637)) (.fork (leaf 56531679) (leaf 105015105675311)))) (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 139105067032699)) (leaf 441898509007)) (.fork (leaf 55073325) (leaf 85216110813211))) (.fork (.fork (.fork (leaf 4506001) (leaf 1030033819615609697566438064160)) (leaf 17044242358287)) (.fork (leaf 58219437) (leaf 124806046703747)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 132507057627309)) (leaf 42686259806)) (.fork (.fork (leaf 53205321) (leaf 1188490447982663666200514658400)) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4424117) (leaf 688339999733990172990103502854)) (leaf 455858856691)) (.fork (leaf 56171187) (leaf 101716973494325)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 139103322218709)) (leaf 54628696190)) (.fork (leaf 54843921) (leaf 70926889590881))) (.fork (.fork (.fork (leaf 4489643) (leaf 940910596906454227163330347068)) (leaf 476665144109)) (.fork (leaf 57826173) (leaf 123709085196433))))) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 137997233119323)) (leaf 48453926946)) (.fork (leaf 54172095) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4456849) (leaf 822053845287203943693542785036)) (leaf 466194883345)) (.fork (leaf 56892171) (leaf 107212249784323)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 140204578660475)) (leaf 443912020691)) (.fork (leaf 55433817) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 4538837) (leaf 1059748007188411278803332268172)) (leaf 47830836387863)) (.fork (leaf 58384717) (leaf 127008827564131))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 132506252353681)) (leaf 40669405231)) (.fork (.fork (leaf 5021876) (leaf 1158785629363639204299945443412)) (leaf 57731273482279))) (.fork (.fork (.fork (leaf 4424081) (leaf 141304224768245)) (leaf 454382281457)) (.fork (leaf 55990941) (leaf 99513654550581)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 138005018534011)) (leaf 53286355050)) (.fork (leaf 54680061) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4473321) (leaf 931005867666333557035696324664)) (leaf 473577759523)) (.fork (leaf 57613155) (leaf 122606218076303))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 135804115935383)) (leaf 47245819920)) (.fork (.fork (leaf 53975463) (leaf 1257824460501553204927940493436)) (leaf 67624193450011))) (.fork (.fork (.fork (leaf 4440533) (leaf 767577834835439091427274178582)) (leaf 464718308107)) (.fork (leaf 56711925) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 140200686117039)) (leaf 443375084243)) (.fork (leaf 55253571) (leaf 85218258542619))) (.fork (.fork (.fork (leaf 4530727) (leaf 1049843277505555235159850156072)) (leaf 33538661785629)) (.fork (leaf 58384685) (leaf 125907840344261)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 133605897822307)) (leaf 43756789853)) (.fork (.fork (leaf 53582199) (leaf 1198399711211152762293703704676)) (leaf 66526963769369))) (.fork (.fork (.fork (leaf 4424177) (leaf 713101823203226734181224775696)) (leaf 460020114175)) (.fork (leaf 56351433) (leaf 102814740275227)))) (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 139104664330421)) (leaf 437603017411)) (.fork (leaf 54909465) (leaf 70927023824959))) (.fork (.fork (.fork (leaf 4489713) (leaf 990414902064898750246514917392)) (leaf 478410187567)) (.fork (leaf 58022805) (leaf 123709622509781))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 138001528610971)) (leaf 50601672770)) (.fork (leaf 54352341) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4456905) (leaf 841863304062557166928214392852)) (leaf 467671458581)) (.fork (leaf 57088803) (leaf 114909770817677)))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 140204713140347)) (leaf 451294896871)) (.fork (leaf 55630449) (leaf 95111849844781))) (.fork (.fork (.fork (leaf 4555201) (leaf 1109252612881106658073752371264)) (leaf 52228882915351)) (.fork (leaf 58384761) (leaf 129207851573347))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 130304007577645)) (leaf 58399683)) (.fork (.fork (leaf 4563499) (leaf 1129066605497276867736515969096)) (leaf 53328528793625))) (.fork (.fork (.fork (leaf 4407723) (leaf 141304224555201)) (leaf 452637237995)) (.fork (leaf 55794309) (leaf 97318389293101)))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 138004481400955)) (leaf 51809779796)) (.fork (leaf 54499815) (leaf 69823216607263))) (.fork (.fork (.fork (leaf 4465183) (leaf 911196408632676376074215096368)) (leaf 470624609051)) (.fork (leaf 57252663) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 133606435217507)) (leaf 45099130993)) (.fork (.fork (leaf 53762445) (leaf 1228109365533442170262822191216)) (leaf 66528440279095))) (.fork (.fork (.fork (leaf 4440451) (leaf 747768376060085867642511212558)) (leaf 461630923525)) (.fork (leaf 56515293) (leaf 105014166282395)))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 139105066770555)) (leaf 440690401997)) (.fork (leaf 55056939) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4497955) (leaf 1030033818471898054197563752480)) (leaf 13745036271621)) (.fork (leaf 58203051) (leaf 124805778268291)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 132506789388457)) (leaf 42682916941)) (.fork (.fork (leaf 52822711) (leaf 1178595087991454503741959667804)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4424109) (leaf 668530540958528860065840054278)) (leaf 455724622579)) (.fork (leaf 56154801) (leaf 100617059377319)))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 139100905971885)) (leaf 54494462076)) (.fork (leaf 54729219) (leaf 70926621089889))) (.fork (.fork (.fork (leaf 4489633) (leaf 935920755438411884356153589818)) (leaf 473980461859)) (.fork (leaf 57662313) (leaf 123708011454623))))) (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 137997233119291)) (leaf 48185458718)) (.fork (.fork (leaf 54155709) (leaf 2832537685053138941085243776625896084418019386)) (leaf 67626206978075))) (.fork (.fork (.fork (leaf 4440573) (leaf 822053845287203942044074016780)) (leaf 466060649233)) (.fork (leaf 56875785) (leaf 106115691372703)))) (.fork (.fork (.fork (.fork (leaf 4292989) (leaf 140204578398331)) (leaf 443777786579)) (.fork (leaf 55417431) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 4538825) (leaf 1054795642494563965795006758954)) (leaf 40133852209157)) (.fork (leaf 58384695) (leaf 125909316690019))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 132505178595529)) (leaf 40132468775)) (.fork (.fork (leaf 5021748) (leaf 1158785629216065251710269030484)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4407803) (leaf 141304224768237)) (leaf 454248047345)) (.fork (leaf 55974555) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 138005018271867)) (leaf 52883652708)) (.fork (leaf 54663675) (leaf 69825498701911))) (.fork (.fork (.fork (leaf 4473317) (leaf 931005867666333555936184696888)) (leaf 472369652513)) (.fork (leaf 57465681) (leaf 120409073868827))))) (.fork (.fork (.fork (.fork (.fork (leaf 657) (leaf 134706081079523)) (leaf 46843117578)) (.fork (.fork (leaf 53959077) (leaf 1252872095844639916863203786938)) (leaf 67624059232283))) (.fork (.fork (.fork (leaf 4440501) (leaf 767577834835412069279418597398)) (leaf 464584073995)) (.fork (leaf 56695539) (leaf 106114751766697)))) (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 140200686117023)) (leaf 442301211343)) (.fork (leaf 55237185) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4522453) (leaf 1049828770395719859609753681960)) (leaf 31338296188937)) (.fork (leaf 58384669) (leaf 124808731320451)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 132507191877839)) (leaf 43488321625)) (.fork (.fork (leaf 53565813) (leaf 1193447346517305449837751713954)) (leaf 66526426865689))) (.fork (.fork (.fork (leaf 4424165) (leaf 703197093815532109814848192524)) (leaf 457335431929)) (.fork (leaf 56335047) (leaf 102814739554331)))) (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 139104396091565)) (leaf 437468783299)) (.fork (leaf 54893079) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 4489697) (leaf 980510172086854270676569718796)) (leaf 478275953455)) (.fork (leaf 58006419) (leaf 123709622493385))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 138001394393243)) (leaf 50467438656)) (.fork (leaf 54335955) (leaf 68725718556749))) (.fork (.fork (.fork (leaf 4456897) (leaf 841863304062557165278745624596)) (leaf 467537224469)) (.fork (leaf 57072417) (leaf 113810124972175)))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 140204578857083)) (leaf 451160662759)) (.fork (leaf 55614063) (leaf 95111849812011))) (.fork (.fork (.fork (leaf 4555189) (leaf 1084509830362490931464203714614)) (leaf 51132995575837)) (.fork (leaf 58384753) (leaf 129207851311203)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 132503030833321)) (leaf 39192829977)) (.fork (.fork (leaf 5014110) (leaf 1129071441495703231432567619656)) (leaf 53332555702301))) (.fork (.fork (.fork (leaf 4407779) (leaf 141304224686305)) (leaf 453979579121)) (.fork (leaf 55827081) (leaf 97318524526761)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 138004616012003)) (leaf 52212482138)) (.fork (leaf 54532587) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4473257) (leaf 911196409186092210184164016176)) (leaf 470893077275)) (.fork (leaf 57285435) (leaf 120406926319643))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 134705544077493)) (leaf 46173003905)) (.fork (.fork (leaf 53926305) (leaf 1228113899115955198964373258352)) (leaf 67623924883483))) (.fork (.fork (.fork (leaf 4440475) (leaf 757673105447744466510940487698)) (leaf 463107498759)) (.fork (leaf 56548065) (leaf 105015105871919)))) (.fork (.fork (.fork (.fork (leaf 4260223) (leaf 139105067163771)) (leaf 442032743119)) (.fork (leaf 55089711) (leaf 85216110829595))) (.fork (.fork (.fork (leaf 4506085) (leaf 1030033819615609698666218192928)) (leaf 18143619768329)) (.fork (leaf 58383297) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 132507057823917)) (leaf 42951385169)) (.fork (.fork (leaf 53385567) (leaf 1188499817268455151218130681952)) (leaf 65427989127267))) (.fork (.fork (.fork (leaf 4424129) (leaf 693292364427837485998026178580)) (leaf 457066963705)) (.fork (leaf 56187573) (leaf 101716973740085)))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 139104127393965)) (leaf 434381398715)) (.fork (leaf 54860307) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 4489665) (leaf 945862961526514563876414799934)) (leaf 476799378221)) (.fork (leaf 57842559) (leaf 123709085524113))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 137997233135739)) (leaf 49796268086)) (.fork (leaf 54303183) (leaf 68723570810925))) (.fork (.fork (.fork (leaf 4456871) (leaf 836910939368709853920291733522)) (leaf 466329117457)) (.fork (leaf 56908557) (leaf 107213323526147)))) (.fork (.fork (.fork (.fork (leaf 4342099) (leaf 140204578791547)) (leaf 450892194535)) (.fork (leaf 55450203) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 4538849) (leaf 1079557465668652625655670014100)) (leaf 48929945346057)) (.fork (leaf 58384725) (leaf 128108474212521))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 132506252353737)) (leaf 41206341687)) (.fork (.fork (leaf 5218508) (leaf 1158785629363652716749034520660)) (leaf 62125695688749))) (.fork (.fork (.fork (leaf 4424097) (leaf 141304358510783)) (leaf 455456154355)) (.fork (leaf 56007327) (leaf 99517413531813)))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 138005018599603)) (leaf 53689057392)) (.fork (leaf 54696447) (leaf 69827109511271))) (.fork (.fork (.fork (leaf 4489617) (leaf 931005867666333557036501631032)) (leaf 473711993635)) (.fork (leaf 57629541) (leaf 123705863954577))))) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 137997098901563)) (leaf 47380054034)) (.fork (.fork (leaf 54122937) (leaf 1267728283084220674327277469824)) (leaf 67626072629275))) (.fork (.fork (.fork (leaf 4440549) (leaf 767577834835439091427274276902)) (leaf 464852542219)) (.fork (leaf 56728311) (leaf 106115557138605)))) (.fork (.fork (.fork (.fork (leaf 4292893) (leaf 140202833862815)) (leaf 443509318355)) (.fork (leaf 55269957) (leaf 85222151577731))) (.fork (.fork (.fork (leaf 4538755) (leaf 1049843277800703140339202981928)) (leaf 34636831121435)) (.fork (leaf 58384687) (leaf 125908377215173)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 133605898084451)) (leaf 44025258081)) (.fork (.fork (leaf 53598585) (leaf 1208304440598833875863278780520)) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 4424193) (leaf 742796666782183246296282071052)) (leaf 460154348287)) (.fork (leaf 56367819) (leaf 102815008776219)))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 139104664461493)) (leaf 440421933773)) (.fork (leaf 55024167) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4489723) (leaf 990414902064898750246649135120)) (leaf 7147429601283)) (.fork (leaf 58039191) (leaf 124801751244899))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 138003542139035)) (leaf 51004375112)) (.fork (leaf 54368727) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4456943) (leaf 871577492225609516479219892256)) (leaf 467805692693)) (.fork (leaf 57105189) (leaf 114912723574861)))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 141302345244833)) (leaf 452368769771)) (.fork (leaf 55646835) (leaf 95119231787051))) (.fork (.fork (.fork (leaf 4555235) (leaf 1109271653573446052925511303232)) (leaf 52229017165851)) (.fork (leaf 58384765) (leaf 129207986053219))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0xe3c1f183fb083a094429582cf0116073c050853f01220a1c11d83ab075a13aa2a4c003001e001c00983df07c204c4137812b046a09841fd841d04620d941b485328a6f000c007800700260f841298255006a0b7416b81db0a7206d40bc8181031206440cc81a10a8e091c1b4823104c204ac1388235083a14fc12882cf039d14ee29c81b5035a06940ce8195031a06140bd8293030608f40c5853b032606cc0cd81ab0345150e001800f0a7206d41b283690472091c140817302f2151c0c081a1031206640c8453d8002002c001800f06be08a4115811304ae045408b811b0242049c29c81b5035a06940ce8195031a06141b983c706ee0ed411a823d04da0a4c09b81750282052c0aa815f0a7a08e413f828302e2058c14781590302053c0c48145032204ec0cc82710342150c12f823106c60da4119824704ca151c137817302720a040a1816102ae05322a1c003001e14e40da812904ce09bc119813906d6050c123814d0a8e055c0b9828102c114f6000800b0006003c1af82290456044c12b8115022e046c29c81b506da0d941b38247046208cc155825f04ce068c138819b0276064c0a2818b029e060c0ac829102c605cc0b54539800e004c1ef83e104a6095401a82dd05ae076c0ea81d10376070c29c81cf059e094421084230496093415e82c5038914e6003801307be072416181c5049a0af41ff824a8a83000400580090006001c009801106be0d841f08017003e08a4115825304aa044c12b8115006a081416e82d703b614d4085810d06320e3c117825b023a048c2a281310272050c0a6815702c205a40b8854107c610741db8251047a0b3c14781cf030214fc29c818902e60a1c0d98191050208ec0cc83ad075e068427581a90552031c0d882b101c614f406b81d905aa0b6c0f981f90a8608e429b832d06520c8c107830b095d150e00480150006003c00d8033087a0f2c28084fd048e089c23f820906660cd4124831d0981150600480150006003c003801307be0f841298255006a0b7416b81db046a09c409d8145029e05640b1816b02e605e40c08189032206640d08541087610f422584430796094412682cf039e0b0c0e181bb036a06b40d2819d032a06340c2817d02ee05bc0b3815d02a6052409f82750a8e091c1b4836b046208cc13585428a8f0aa415581b3034614ec0cd823d03260a440c581828a870004005801106be0b8c1798017006200cc114822b0226095c10282250a6a04341c7826104c609a408f82730a86097409e807d04b2051c050822d02a2024404b809f02b605940b68175051605ec11d8299075a140411f84f109fa089c20883d10a5d1506001800f0a8205b414181650472056c1b2836702a208c4119814704c209a409e82728a83002c0048015001e001c009801105e60fd400b800d040a14d4086838f0a8206dc0d781a7033e065c0c7818702ea05ec0c1818b0326066c0d181ab036614ec11e84d9052a0a4c03e80c501de0a2c14d80a101c6040c11d823f0122034407f83ad09c213c4226844507ee146a2a2c003001e04ac133826104660d8c11845378006003c003801307c2094c12a803505ba0b5c0ed853706ce0d8c11c823104c204ac0988139028605340ab8161050205cc2a2841d0a7e094416781ce8a8b002c0088017001a081429a810d071e15040db81af034e067c0cb818f030e08d4138813b028a053c0ac8163050605d40bd81830316064c0cd81a3035606cc29d823d09b20a5403e828b014208ec04883ad09d514ee003801307be0f841298255006a0b7416b81db07e60ff420f824b049a094415d82cf0386073c16145378016002400a8003001e001c009801107be0f8400b800d04a6095401a820505ba0b5c0ed8535021a0e3c1198267026204e40a1814d02ae058429b844d088a094412682cf039e0b0c0e181bb036a06b40d2819d032a06340c2817d02ee05bc29d8237073213ac04880a100fa150c134826104620d9411c828102e614fc11a84d904e20fcc09d824b028a0aec0a781b302b206ac0b181a30506066c0ba819302f6062c0c145438016001c009800d026604ec0a2814f02b2058c0b581730a7e08d426c827307e604f41258147057605440d9815b035605940d1816d033605d40c9817b0316060a29fc00100160edc29c823d03660a440d581830346062c0cd81928a77000c00782790a7608e41b2823104c209a4099853f027605640a781448a7700040058283050a05d413d829302b208f40a783b7028a08d409d82708a6f000c0078011002e081429a810d071e15040db81af034e067c0cb818f030e05fc270853700fe05bc050809109d60eb41cc823b046e09e413e815b02a2051c09e853b04c208c41b283690472091c14182ad051606940be819d030a06540c64541800e004c1ef825304aa00d416e82d703b607540e881cb038e06f415f81c504960b141ff824c8a7f0004005827d04f6056c0b6815102ea051c149813d047a09cc1db82348a7b001c00983df07c20fc41fd841d0496093412882b9059a07040e682c08a7700540078007002608cc270826901e209cc081823502020fec20e852a8a73001c00983df07e20fec125824d05760b0c0e14537802a001c0098011002e081429a810d071e05dc1468295047608f41d683fd083e13ac29580910142022a29ac109020d) (q (ReplayFast.packedGroup 3 0x4e40b1814302b205340a78157028a058409d81690a6e0a1a29ec0010016002400a8003001e001c009801106be0d841f082290456094c12a811304ae045401a82dd05ae076c29d853d045e096c08e8123025214e422683c904a215042a282cf075604c40e7823b02720a240a1816b029a058c0ab815902c2053c0b48145050e04ec29f8271046914e6001800f0a7206d429d81750a9204e40a1814d02ae05840b48543046209840958535046a09c409d8145029e05640b1816b050605cc11c817906da060412381890a8e06440d081988a6b002c00a8007002600441f0801704a6095401a820505ba0b5c0ed8535021a) (ReplayFast.packedGroup 1 0x40058003001e00441af8361045208ac0898257022a14ec29e839d07960e7c117854104b60eac08e823b02461514144813102d6)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x5000000000000000000002001000044052000090000000050000810402000260 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5000000000000000000002001000044052000090000000050000810402000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x8e41ce83cb09b2091c03e82ad01420694048819d09e206541d6818d0476061414982888aab002c0048015002210c400b800d040a14d4086838f0aaa091c15681a5033a06540c68185052605d414482830476058c1d6815909e2053c0488145014204ec03e854509b115560058003001e004400b800d040a14d4086838f078e0f2426c854d00fa09c4050813b01220514278814f075a056411d816305160a0a29bc0010016002400a8003001e001c009801106be0b8c1f08431085e08a411582550226095c01a82dd03c607741d58385047608b412c8119023a048c094812f026e05040a5815502be151c1438537047a1554125842107e2094411a82d104de074409c82c5028607140a681bd02ae06dc0b081af0a96069c144819f0526065c0c2818f031a061c0ca8295033a0a2c0d282ad048e0f241e5854d047209c4141813b02c605140ac814e8aab0afc0db81af0aaa069c0c3819f032e063a29bc0010016002400a8003001e001c009836107c210c42178255006a0b740f181dd083e0ed41db8251045e08d4168825d04de074408f81390a6e04940a181b5025605340d6827102ae069409d8161033a05142a58195029e0a240c6815902f606140b1818302fa062c14581930506066c11c81a307960aac123455580120054001800f086210bc148829503060a2c0c581930336068c2a9813b028a053c0ac816302d60a0c144823905260f2c0c28247031a0ab40ca81a50339154e000800b00120054001800f000e004c1b083e10862095401a82dd03c60774099812d0a8a08bc12e811f024a098c0958269046209c41b18235046610741e48251048e0b4415581d1036a0b140e282bc8a8b00040058003001e0dcc1bb854d04e208d22a8c0010016002400a8003001e001c009801106be0d8417183e1086210bc114822b04aa044c12b803505ba078c0ee8449088a110c21183fd07f60ffc123823904a208f411a824b05a207440e581c7057e06dc15681a5033a06540c68185052605d4141816302b2053c0a2813b04e204ac092811f0aa20e1411682590232097408e822f02460dcc2a245518002002c001800f000a00441af82e305e60cfc00b802f001a08a411582550226095c1028535021a0e3c2a8812904de04e40a1814d02ae0584140817305120a4411d818305320eb40c5823f09e2064c04880c70336028407181a300fa037415584d9036a0dcc15e854d038a04740e48119039e0b2412c82cf045a076c0f082db03f614e41ab8223063e0c5418784c68a73093c20485388aa300040058003001e0014008835f06c20b7c170833f002e006c0198229045609540898257022a045c08d82050a6a042c086833706820e3c091825f023a08c412d8339045e0dcc2a7826f0a7604e40da8143057a05340e28157039205840e78281059e0a240ed823b03c20eb41d782db09e207ac0ff80c7093613540718209044e035c27f454f8002002c001800f06be08a4115811304ae045408b811b024204a4132825f04660d8c118454d8a8a048a29fc015000e004c00883e1002e095401a820505ba078c0ee8535021a0e3c1ff842104a214ac168808b03a202841628091038a13c40de83ad073206dc11d8237055a09dc0d28281033a0a240ca8293031a061229ec0010016002400a800f000e004c00882e107c210c400b80190036003412a8205040e14d4085810d06320e3c12382ab0552068c0d982b303360aec0c981c303160b0c0c181cf05220a1c11d83ad075e13c404880c70142038c03e808b01ae136420e82510a560b3c21e81db09fa14040f0820908fe0b6c12481e9063a125a2a4c541049607442a482c5038915060048015000e004c21883f3047a15042a182468a9300040058009002a000c0078431085e0af40da8549047a0edc11a826f0272050c0a6815702c2152c0b981790a7a091c1e483cb0a8a08e4138813b028a053c0ac8163050605d40bd81830a7e062c0d981930356068c0cd454b80120054001800f085e05ac1408163047205641cf814f0a8a051409d82708a93002400a84310a820a3c29e82468a8f002400a8003001e10bc0b4827f02c208e40ab839f029a15140a18139026114f60c0853d031206840cc81908a8b000c007812b04ce098411983630461150e003801305e60f8412a803505ba078c0ee841307ee10841f8824f047e094411a82d104de0b2409c82c30286070c0a681bb02ae06d40b082ab02d2068c0b8819b051e064c0c582968a83002400a8003001e001c00983e1085e095401a82dd03c6077422683c90796094411c82d103a20b140e281bd036e06bc0d3819f032e063c2a0812b04ce0984119836304611506003801305e604c409c8143029a055c0b0828102e60a440c1818b0326066c0d181ab036614fc12583f707e208fc11a829b04e20a4c09d8175028a0a0c0a7816302b114fe17982bd057606d40e181ad05860694164819d049e0654208818d053208fa29ec2f305520aac0d981a30576066c0e181930586062c1648297049e104411f453b8002002c00480150006003c218842f073a0f1c1bb8239048e08d4155826f034604e40cd8143032605340c58157030605841488173050114e600a8007002600441ef8523082e111c125824d057a0b140e24537800e004c1ef83f307fa092c12682bd058a071229ac109020d) (q (ReplayFast.packedGroup 5 0x11440c28293051208ec1d683af09e213dc05c80c301551516000800b00120054001800f000e004c00883e1086210bc00b80310066095401a8205044a0b740f181dd0a6a042c086831906820e3c0918129025e04dc0a0814b02aa057c2a381710a8a092c15f81b70a9608d41f1841d076e0ddc2768251047a024406382d1051e028407181d10302022c06b80db058a06240e28191057a06640da81a1035a06940ce8195031a061414981750aa608e421d843d0796091c29e82a905560bdc0d981a30576066c0e181930586062c0e78183059e0a440ed828703c208ec16d83ad0a0207f411384cb062e133a2a9c0150006003c141816302b2053c0a2813b0aa614ac1cf85570a9a0a0409881610272055c0a681428aa7000400580150006003c002835f05c60bcc19f82290456095408982570a6a042c19b8341087e11041e4854d026204e40a1814d02ae0584140817305120a4411d81830532062c11f81930336068c0d5855303660acc12c82bb045a070c16181cf05920b3c0ed81e105b607ec0ff8555049e10242ac8355067a13522acc24909020f4428c4555800a0cfc017835704460c7c18a830f098d152e0058009002a000c00780070026001400882f307c20cfc217801704aa00d410282dd03c6077429a810b021a0cdc1a0838f04de04e40a1814d02ae05842a5817302f206040c48191033206842ab82390aaa11341e482510a9a0b4413881d102760b140a281c5029e0af40ac81b502c606b414181a502ea06740bd8195030606340c581850532064c0be8293047e066c145823d034608ec1f383e903560eb40d982b309e20aec07c81c302060b0c07981cf0a0e141416783d903b609240f08355067a0b6c0ff84d48aab002400a8007002600441f08431002e095401a820505ba078c0ee8535021a0e3c12382ad034a06740ca818d030a05f42aa82510a560b4404581d101420b1404881c509e20af41d681b504760aac14481a302f6066c0c18193031515560038013083e10742aa823c8aaf002400a8003001e001c009800500220f8419f8431002e00cc12a8035040a0b740f181dd0a6a042c086833706820e3c21d843d08960f2c128824705a20aa40e881b3058a0aec0e281c3057a0b0c0da82b3039e0aac16781a303b6066c0f0819305b6062c0ff818302f60a2411d83ad09e2031c07180d709fa140423f822704920cf426a45458016002400a8003001e001c009801107c210c42178017001a095401a820505ba078c0ee8535021a0e3c21083f307e2094411e823505a209bc0e88139058a050c0e2814d037a055c0db8161035e152c0d3819f032e063c0c382950aaa) (ReplayFast.packedGroup 4 0xf1c1bb83b50a9e08e41238235047a09bc29d8139036a050c0dd814d0386055c0b0828102e60a442a1824d08460ffc128824b05a20af40e881c5039607240e381cf05920afc16781b703b60ab40f081a505b606740fd81950aaa06341278299082208fa2a1c2f304aa00d416e81e303ba075c0e98551058e0b0c0e381cf0a86092c15f82bd036e071415682c5034a0744165819d03aa06540ed818d03c20a6416d823f03f610442aa824e8a87001c00983e104aa1544210854304a2155416781fb03b60b6c0f045518002002c00480150006003c003801300220d7c1b082e305e60f7c1f083f5086210bc00b801f045208ac12a811304ae045401a820505ba078c0ee81d703a614d4086838f0aa2093416381c7037e06e429b8545023a046412d8259045e08b41b7838906e60e741e38377076a153c11c8247046a08f409782af04de14ec09b81a7027206d40a0819f028606ec0a58197029a070c0aa818f02ae0b0c0b081cf0502152c12584210a7e0944295820f06160b44167808b0162074416481db0142030c0f08091013a02dc16d84ed09e207ec27483ad0aaa101411d8539051208fc14d82928a970054003801300220f8400b8255006a081416e81e303ba14d4086838f057e0af40db81c5055a0b140d281d1033a0b440ca8251031a))) (q (q (ReplayFast.packedGroup 3 0x43418c83370682154411083570aaa01240318071009a01a403a803b00a601b425484d107220c8c253453b8002002c0048015000e004c1af836105e60f84218842f045208ac12a811304ae045401a82dd03c607742a8854f045e096c08e812302521114221842307fa0fec1ff82470472094411e823504960b4413781d10272072c0a181c7029a0afc0ab81b702c20ab414081a502e606741488195030606340c58299032608fc0cd841103460aac0da82bd038a07240e782c9059e093c0ed855503c207ec16d454f8002002c00480150006003c003801305e60f7c1f08431085e095401a82dd03c607742a88373073a) (ReplayFast.packedGroup 2 0x5540af854702e214ec12685350a921504168824b04a21134225841f083a091c11c823d046a0a3c1378181027206240a18191029a06640ab81a102c20aa414081b302e60aec14881c30306150c0c581b503260aac0d1819a8a6b00040058009002a001c009800506c20b841f0842f005a00c411285350216)) (q (ReplayFast.packedGroup 1 0x2c0048015000e004c1af836107be0f84218842f045208ac12a811304ae045401a82dd03c607742a8854f045e096c08e8123025204bc09b81410296) (ReplayFast.packedGroup 0 0x2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x5000000000000000000002001000044062000090000020050000811402000260 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5000000000000000000002001000044062000090000020050000811402000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x54001800f000e004c008835f06c20bcc1ef83e108d2119c2328017045208ac126825104aa044c12b8115006a081416e81e303ba0b440e882c5038a06f40db8535021a114c1c7828102e60a440c1818b0326066c0d1853d025614e4130836b023a091c12d82ad055608bc0d281b506de0e240ce82bd032a092c0c6845f030a0a64149823f05120fdc11d83ad09ee13c405580c3017114f600480150006003c003801307be0f84234846708ca09341288255006a0b740f181dd05a2074416281c5037a06dc29e836b048e0ab40d2819d032a06340c285408a8700040058009002a000c0078465076e150c11a824704de0dac09c8539028614f40a6816102ad151e000800b00120054001800f000e004c008835f06c20b8c17983df07c211a4233846508c6005c0168031045208ac126825104aa044c12b8115006a081411282dd03c6077416881d1058a07140de81b70a6a042c086831908a60e3c1b1836506d208e42698247007e0ab402681a5009606740ca818d030a151c1f983b5076e092c1178235057a096c0da811d0556048c0d18129033609bc0c981390316050c0c1814d02f6055c0ba816105060a040b1827902e60a240ac81790476053c0c08297075a05140c4823f0276064413881990256099c0d0812504660aa408f83b103660acc12e82bb04b2070c11682c307520e0416484fd01ae03a407180ed018e039427584f109be0e4c110841107ae08dc127824906460d4c18e84cc8a8f00040058009002a001c009801106be0d8417183df07c211a42338017045208ac126825104aa044c12b8115006a081416e81e303ba0b440e882c5038a14d40868453071e08f4149854707c60fc41bb824b045e0af412d81b5023a0aac09181a30252066c0978193026e062c0a0818302960a440aa815f04fe1504143812b04ce08ec0928233075a0ec408f84eb04ba031c12c80e3045a035c1d484fc8a8f00040058009002a003c008835f06c20b8c2328463001a08a4115811304ae045429a810d08a608d429f812b024a047c2a2822f09b2096c12e807d018a047412c80a101c6048c116809701a204a4270826f0272050c0a6815702c20a04144823b075a0ec41d484fc8a8b00040058009002a000c0078007002600441af82f307be0f842348467002e08a4115824d04a209540898257022a045c08d8121006a081416e81e303ba0b440e882c5038a14d40868453071e0dbc1c48373046609941378139028605340ab8161050205cc14482910476060c14c83ad031608fc0c9819b03460aac0da82bd0496117c1fb84f709e202ac06180b88a8700040058009002a001c009835f06c20f7c1f0846908ce08a4115824d04a209540898257022a00d416e81e303ba0b440e882c5038a0fcc1da83b7049608bc11a82bd04b606d408e82ab04c2068c095819b04e2064c09d818b028a060c0a7817b02b205d414181628a8300040058009002a003c003801300220b7c1ef83e108d2119c2328463002e0034126825104aa00d410282dd03c6077416881d1058a071429a810d08a60e3c11e82930a7e0f8c1f283f106ee092c15e81b50556068c0cd81930316060c148828704760eb427580910172031c05080c301c601fc05280a901ae13841d8850109fa122c1d484db09e914fe0058009002a003c003801300220bcc1ef83e108d2119c00b800d049a094412a8035040a0b740f181dd05a2074416281c50a6a0434229838f046a09c409d8145029e05640b1816b02e60a24148823b03060a641d6818b047e064c0cd81a3055606d415e824b08be0fdc278809101720284061807d015613641b7838909ed14f6000800b0012005400780070026004417983df07c211a42338017049a094412a8035040a0b740f181dd05a2074416281c5037a06dc0d781a7033e065c0c781870a6a0434229838f050214f41b7838906ee0ed411a823d04e20a5409d8145029e05640b1828302ea0a2c149823b030a0a6c1d6818d047e06540ce81a5035a06d415e824b08be0fdc27b84f10156030c05c453d8002002c009801106be0d841718017045208ac0898257022a081429a810d08a60e3c117825b023a098429d817d02ee0a140b2815b02a2051c09e8537025a09a41318233023e097412c822d070214f4141816302b2053c0a2813b04e208d41f183b7047a0a4c144823b075a0ec41d484eb09fa031c07180d68a7b000400480150006001c009801105be0bc417183df07c211a42338465002e008c126825104aa00d410282dd03c6077416881d1058a071429a810d08a605d4145817b052608ec0c1823d075a0ec41d4818b07e613f40c9824b01d2066c15e80ed034606d407281ab0556137c0d98247042e0aec199832f0962070c0fa82c305b6073c0f081db059d14ee0058009002a001c009801105e60f7c1f0846908ce005c006824d04a2095401a820505ba078c0ee82d103a20b140e281bd036e06bc0d3819f032e063c0c38535021a0e3c0c2829b031a08fc0ca819d034a06b40da82bd04960fdc1f983f1047a08d426c829504e201f409d80a1028a02440a784f102b20eb40b1823b05160a0a29cc0010016000c007835f06c208a4115811304ae0454095826704c208cc08e837304b608ba29bc001001604cc139813b046a05141db814f047a0564149816302ea0a0a29ac109020d) (ReplayFast.packedGroup 6 0xb440e882c5038a06f40db81af034e067c0cb818f030e05f414a8185047a06341f981950496067415e81a5036a06b229ac0010016002400a8003001e001c009800500220d7c1b082e305e60f7c1f0846908ce11942318017045208ac126825104aa044c12b8115006a081416e81e303ba0b440e882c5038a14d40868453071e151c10a820d021e115c2a182390a760fcc1da83b7049608bc11a82bd04b606d408e81ad02460694094819d04de065409c818d028606140a6817d02ae05dc0b08285050205940b9815b02f205440a3813d04e604b429c8271027605140a7815902c60a0c0ba828b02f608ec0c18299031608fc0c9819b03460aac123836906d608c41318261023e09a412e823304b208b41dc83a90782137404680b50142030c04180a909ea0dfc27945398002002c00480150006003c002801106be0b8c179846708ca118c00b82290456044c12b82050a6a0434229838f0a8e0854106810f08ae04ac29c8267024a0984123811f04620aac12e836303460964119819b045a064c1dc818b03060a5c0bd823f05120f0411d83a909ba023405a80a10186020c05484f506fe13ca29dc0010016002400a8007002600441af836105c60f7c1f0846908ce119400b82290456093412882550226095c08a8035040a0b740f181dd05a2074416281c5037a06dc0d781a7033e065c0c781870a6a0434229838f0a8e08540878457047a0a540bb828502ca056c0a88147027a14ec0958125023e14e412382ad034a06740ca818d030a0a4c2a2822f04b6097408e8259024608b409483b9025e04dc0a0814b02aa057c13f854907c60f941f884f5049602a415e80c3036a02e415584eb03460eb40cd823b03260a1c0c58183052115260058009002a0014008846708c6003429a810d08a60e3c2a38215041a043c22b84d900fa031405080e30126035427a837f09e51516000800b00120054001800f000e004c008835f05e60f7c1f0846908ce005c114822b049a094412a811304ae045408b811b006a081416e81e303ba0b440e882c5038a14d40868453071e0dbc1c48377046a15141b1823104be04a42a48139028605340ab8161050205cc14482910476060c14c83ad031608fc0c9819b03460aac0da82bd0496117c1fb84f709e202ac06180b88a7300040058003001e0d7c114822b0226095c08a811702360da41b582310a72097a29dc0010016002400a800f000e004c00882f307be0f842348467002e09341288255006a081416e81e303ba0b440e882c5038a06f40db81af034e067c0cb818f0a6a0434229838f026204e40a1814d02ae058414081730522060c0c581930336068c29d836f07120ddc11a8271027605140a7815902c60a0c0ba828b052608ec0c2829b075a063411f8195033a06940d681b5057a092c22f83f709ee13c405580c3017114ee000800b00120054001800f000e004c008835f06c20b8c1ef83e108d2119c2328017045208ac126825104aa044c12b8035040a0b740f181dd05a2074416281c50a6a0434229838f0a8e08540878457045e14ec29b8293025a05d414482830476058c1d68159029e051409d8271046a0f8c1f283f109d6092c05c82bd018606d405482ab09ea091c1dc8369045a08c412c8263023e09722a1c0010016002400a8003001e001c009801106be0d8417183df07c211a42338465002e08a4115824d04a209540898257022a045c08d8035040a0b740f181dd05a2074416281c5037a06dc29a810d08a60e3c2a38215021e115c1b6836506ce0c9c1238231055a097c0d281290a7206742a48195027206340a18185029a055c0b081690a8608f4149853f07c60f941f88377049608bc15e81b50556068c0cd81930316060c1488173050e05ac11d8163075a0564275814f01720514061813b015204cc27a812d0772098c116811f04ba09622a1c0010016002400a8007002600441af836105c60bcc1ef83e108d2119c2318017045208ac126825104aa044c12b8115006a081416e81e303ba0b440e882c5038a14d40868453071e151c10a820d021e115c1f983b5076e092c1178235057a096c13881b5023a04ec1558261028a068c0a7819b02b2064c0b1818b02d6060c0b9817b02f205d4144829702da08ec11f816502b605440a3813d04e604b413482630466047c12e8259045a0ea41dc83c109ba023405a80a10186020c05484f309e9151e000800b00120054001800f000e004c008835f06c20b8c1ef83e108d2119c2328463002e0074114822b049a094412a811304ae045408b811b006a081416e81e303ba0b440e882c5038a06f40db85350216043418c8453071e041408883870426151c118825f0252152409c8143029a055c0b081690a8608e41b6832d06ce0ca41238539055a06940ce8195031a06142a083f3076a0edc125822f046a0af412d8271036a047409d82ab04c205140d1814f033605640c98163031605ac0c1817302f605e40ba8289030205b411d818902ca09ec1d6819102b606640a881a1028e0aa409e81b304e60aec09682690386098c11982c3023e0ec40e7825d059e09640ed822d03c20ea416d84fd03e6035c07180c709d60e4c1058237064612ba2a1c5430a7a08f22a4c00100160d7c1b082290456044c12b8115026209bc095823504c20ddc08e825b045d14f6000800b0012)) (q (ReplayFast.packedGroup 3 0x92c11e82bd052206d40c181ad031606940c9819d033606540d1818d05560614123829306da0a2414082388a8f002400a801108c614d41d5823b0a8e0a2c0b6816502b605440a3813d0a7609cc138812d0a8604ec11c81450506053c0b181588a7700040058003001e00441af836105c608a4115811304ae14d41c2822d04b2046408e81230256099c0928261023e08c412e8363045e0dcc11945438002002c001800f00220d7c1b082e3045208ac08982570a6a0e141168259023204741b283670462098c130811f04d209741198373045d151e0048015000e004c1ef83e108d2119c126825104aa00d416e81e303ba) (q (ReplayFast.packedGroup 1 0xf84234846708ca118c126825104aa00d416e81e303ba0b440e882c5038a14d41d5823b0a7604c409c8143029a055c0b08169050e151c11a83f1076e) (ReplayFast.packedGroup 0 0x10016002400a8003001e001c009801107be))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x6000000000000000000002001000044052000090000020050000810402000260 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6000000000000000000002001000044052000090000020050000810402000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x484610029)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x2000000000000000000000000000000020000000000000000000000000000000 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x1514128822f04b604740918129025e04dc0a0814b02aa057c13f81710a8e10fc2208465079215240988139028605340ab8161050205cc2a683e307e20edc125823d057a0a440da8183035a062c0d28193033a0a8c0cd8195034606340d58185053206cc1598293047e0aec0ba828903860a0c11d82c302c60eac1d683af039e0b240ac84eb059e053c06381db028a038c16b813b01ae036c0f3813309fa13fc0f481eb03f608040968211044e135c2a7823104c6098408f826904ba08cc12c82fd068e08b424b824907ae086c28a454f8002001416f82e1004614fc08582ed09360c1c17d8249048612041ed824f0a2a0c7c1878313042e13122a6c00b000e004c00882f307ea005c0068239040a14fc086838f0a8a08d4138813b028a053c0ac8163050605d40bd81830316064c0cd81a3035606cc2a6823d09b20a54149807d01de0a2c14d80a1020608ec11f809101fe0eac1d684f107ee146a2a6c00b000e004c00882f307c20d341a78017004200c40198205044a14fc086838f0a8a09441f383e907e6092c15e82bb036a0acc0e181ad058606940e782c9033a0b3c0ca829f03b6063416b81850532079c0be823f03f60804145823b07560eb41d7854b09e2031c07c80e30206035c07080f309fa13fc28385050422089c1ec84d7049214bc1a4840b0481152e002834d005a0884208824f06b60c3c18984c68a93000c007812b04ce098411983630461151e0058009002a001c009801105e610d400b800d0472081429f810d071e091c15681a5033a06540c681850a8e092c1f983f1047a136411a829300fa09bc05081390122050c0a6815702c20a040b98289052208ec14c83ab075a08fc1fb84f08a8f00040058015000e004c002801106be0b7c17082e305e60f8400b8029045208ac11c811304ae081429f810b021a151412882bd036a0aac0d1819b0326062c0c1817b02ea0a0c0b18159029e051409d8547047a0f9c1f483eb076e08d41378271027204ac0a1812504c2053408f823102ae0974176816104b20a04116817305120e140bc823b03020a5c1d683af031208fc0c881990542068415481b305660aec0e182c3039e0b3c0ed82d703ce07ac24d821d060e0bec124824307ae0f6c2818099017a032405080c301c6022c05680d70a56144424684fe8a8f00040058015000e004c002801105be0b841f080170472081429f810b021a0e3c2a28251051e0a440c08173050e0624140823b032205841d583ad075e06640ab81a1029a0aa40a181b3056604e415d813104de070c0958235058609841f181cf046213ac16782ed0122031c0ed80a101c60b5c04580d703ce14ac27f81eb0906126c18382488a8b00040058009002a003c003801300220d7c1b082e307be0fd421b8435002e00740068229045608e40898257022a081429d81d30a7e04341c7845108d2113420f841d0842108c2278253048e08f411a824b049a0b1c0e382bf036e0ab40d2819d032a06340c2829302ea0a0c0b18159029e051409d82710256049408f8545045e136412d825d00fa028c062811d04b2028406180e3024608b40488097016e0344094838509c209bc09c8143029a055c0b08281051208ec1d683af09d613f410583b1076613a22a2c00b0006003c002801105e60d3400b802d006608e4102853b0a7e04341c7836f06e6150c1378139028605340ab8161050205cc14482910476060c14c83ab075a0ebc0c5823f09ee064c055819b0186068c05c80bb055613c427f81b50442104411382bd038a0b140e882cb03aa093c0ed830f06260b5c26381fb03cd150e000800b0006003c1af82290456044c12b8115022e046c090812904ca097c119836304611506000800b00120054001800700260014008835f06c20b8417883e1069a0d3c21a8019004a00c4114822b0226095c08a81170236081c112853f02160c6418d82190642125c26484cf097a12e4186835d05f608c412f826704660ba417a82e5096e01dc03d8079094e12a41bd837d094114fe08481068a7b1434121453b80120054003801307c210dc01a820303ca077c0eb82d303ba094416c846904a514de000800b00120054001800f000e004c1b083df07c210dc21a8239006a080c117825d023e098c0968133027605140a7815902c60a0c0ba8537048e119422684450792094c128824d04660b6413581dd026a0b4409e81d1028e0b140a881c502b606f40b281b7050a06bc0bb81a702fa067c0c28197031a063c0ca8187033a0a540d2823d035a0fcc0da82bd049514de000800b000e004c1ef83e1047200d410181e503be14dc1f983fd083e0edc125824d04a208d4169827303a604f41638147038e054415f815b036e05941568285034a05dc0ce817d032a06340c245378016001c00983df07c2003411c8035040607940ef823d052606140c68195033a069415681b70a6a08d426c827301de04f4081814701fe05440ad8165050a05dc14a8187031e065c0cf81a7055e06e40df81c70396074429c824d0a6e0b1c21081d305a6094229cc009002a001c00983e1086e00d410184670846094c12882d903ba0b4229bc009002a001c00983df07ea10dc01a8203049a146c163846903a6094c0eb82d903b914d6003801307be0f8401a820303ca077c1f883fb083a092c1268251057e0b4c0e381d3058d) (ReplayFast.packedGroup 6 0xe5c1cc8237068a0c2c25784ad07160bdc267822706b60d641278249081e149404e80c10142030c03e80af09b214741e1837307de150412145478016002400a800f000e004c00882f307c20d3c21a8017006200cc11c8205044a14fc085810d06320e3c2a282510a86155411f85470aae11141fe83fb07fe14e40d28247047a08d412581d1033a09bc0e581950272071c0c68143057e06140a6829302ae05d40b082830502058c0b9828902b20a4411d814f03060eac1d683af028a062c09d819304e2066c29b81a306de0e2415581b5056a0af40e281c9039e0b2416781db05ae079c0fd81fd0a9613c405c80c70186038c05580d709ee13fc212822709a2133c18f831d049e12041244555801200540038013002210dc11c853f021a150c2aa823b075e153c12985470aae0ff41fd81a5047a08d40ce826f032a04e40c6814305320534148815702e60a040b0454f80120054003801307be10d429d81d308ce11941268247058e071c0df81b9055e069c0cf854f032e063a2aac009002a10dc21a82390a8604bc09b8141029605540af827f050e14f414c818d032a06740d2855704a611942aa824705120ab414081b702c214d40ab8235029a09bc0a181388aaf002400a800700260f8421a80350406151412882d903ba0b440e881cb038e151c22283ff048e092c15682bf036d151e003801307be151c126455580120054003801307be10d429d81d308ce11941268247058e0ab40e381b7037e0afc0dc824b055e0fcc0d3823d033e0a4c0cb818f053514f6000800b0472150c0bd8291051208f414083b702c208d40ab826f029a050c09c45438002002c001800f06be0d84114822b0226095c08a81290a86048c1b9811d04b608ba2a7c001001600540078007002600441af836105c60bcc00b8229045608e40898257022a081429f810d071e0eac1d6854f07ce0fa41f583f3076a0edc125822f046a0afc12d81b7023a0ab409181a5025206741378195027206340a1814d02ae0584140817302f206040c481910332068415481b30576070c161853d09e2024405c80c701f2028406180e3020601fc04180a901ae03cc27084fd09fe0ec42458105042a043c2aa84f507720efc116850504b208fc12e8299023e05ec092817502560a0c1388163027605640a781448aab0014008837f09e514f6000800505be0b8401682390a7e042c110853d0aa20b140e282bd036a0acc15581a303360a840c9818b030605ec0ba828302c605640a78145027609c4095826104620bb42aa849b060e154c12480ad0906030c05d84fe8aab001c00983e10a8a094402881eb00d2079c03181e30a96077416882c88aa700a429f810d043a0c1c17d824904860f6c22e85108aa3001c00983e10a76151412881d105960b442a581dd03f6079c0f1453d8002002400a80070026001400882df05c20bcc1f083f5086e00a40188239044a14fc085810d0a8a094411f8299052e05ec0c5817503260a0c0cd82a302c6068c0ac82ab029e06d415a8145057a04ec0e28271058a04ac0e8826105a208c40ee82ed03c6079c0f5849b043a0c1c17d82490486120c22e84ff0176035c06180e301660334296845b0a3d153e000800b002a000c00780070026004417082f105e60d3c00b8025005a00c40198239040a089429f810b021a0c641c7823d0a9e0fc422f854d046a08fc14d829302ea0a0c0b18159029e051409d82710a6e0dbc1c483c306e613dc2a180ab01f609bc0618103027202e405d80f5028613c427f814d04420fe411384890906055c0b0828102e60a4414c818d032a067415281a50a7a0ab418d821906420adc266824900ca0c240348055097914de000800b000e004c008835f06c20fd400b801d001a08a4115811304ae0454102853f021a0e3c11784d904b601f4051811d0142030c0918091012e02dc2a484eb09fa0ec41d9820b09d1153e000800b002a000c007800700260014008835f06c20b7c17082e307c2005c114822b0472044c12b82050a7e042c086838f0a8a094412582bf0a9e0f8c1f2837709d608bc04880b9018e028406180e300fe02a406b84e109fa13fc1b883b10906122c08284f5042a043c1dc822d04b214dc12e8231023e0bb4092812b026204e40a1814d02ae058414081730522060c0c581930336068c15581b5056a0af412481c5060e0b1424d81d103d60b440f381e303b9153e0058015001e001c009801107ea003429f810d071e151428d808701fe02840818095012e03bc27f84d9091a0dbc1c484f68a9b002c00780070026004400b800d040a14fc086838f07e20fdc22f84f1012202e405080c300fa02ac26c836f071213da2a3c0010016002400a8003001e001c009801105e60f8421a8017047200d410282030a7e04341c7854504a20b640ee82d103a20b140e281bd036e06bc0d3819f032e063c0c3854706de0e241b983c706ee0ed42a18247046a08f4156826f034a04e40ce8143032a05340c68157030a05841498281051205cc11d829107560eb41d781830532062c11f81930336068c15581b5057a092c1fb84f1012202e405080c3011602ac295845f09ed151e000800b00120054001800f000e004c008835f06c20b8417182f307c20d341a78017003200840138033045208ac11c811304ae045410282070a7e042c0868319071e)) (q (ReplayFast.packedGroup 4 0xf5c1ed84ed018e038c06780db09be0f3428a453b8002002c0048015000e004c002801106be0d8416f82e105c60bcc1ef83e1086e10d400b8229045608e40898257022a081429d81d30a7e042c086854504a2150c09781370282052c0aa815f04fe155411f854704a6119c23284530a9e0934123823b058e0a1c29e81c70306062c0c9819b03460aac0da823504de04e40a1814d02ae058414082890a9a0f9c1f483eb07e60ed4125822f057e0af412d81b7056a071408e82ad058a06940e88551033a0a8c168819503ba06340f1818503ce05f40f5828b0506058c0ac814f028a04ec138812b024a098408f823104ba0bb424d8259060e154c1168249015a0f5c06180bd0a0915360048015000e004c002801105e60f7c1f0834d086e10d411c853b03a614fc086854504a2155411f854704a6119c23284530a9e0934123823b058e071c0df81b9055e069c0cf8197031e061c11e829505260a2c0c28283031a058c13c819502b20674152814f034a0514156813b036e0adc13881bd057e071412582c508b2117c1fb81d105960b440ee81e303ce07a40f781f103e607dc0fd81fd0a9a101c1c1824f06b60c7c18984c68a9b002c00480150006003c00882f3069e10dc0188033001a089429f810b021a0c641c78555047e151c12984530a9a) (ReplayFast.packedGroup 3 0x800b00120054007800700260014008835f06c20b7c17082e305e60f7c1f08437086a005c0148229045608e40898257022a081429f810b021a0e3c2a282510a8604bc09b8141029605540af827f0aaa08fc2a3825308ce1194229854f049a091c11d82870a7a060c0c581930336068c15581b50a760f8c1f883b706ee14d4125823d045e06dc15a82bd04b60ab40e2811d034a0b14091819d054607442a8819505a206340ee818503c60a4c0f3828903d60a040b08157029a050c09c8131025615240928261023e08c412e82ed0936096410e830705f608b41248243070a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x4000000000000000040002011000044082000090000020050400811502000260 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000000040002011000044082000090000020050400811502000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x150c11f82d10446104420781dd0a0a0b64064825301c6116c24380dd0a49153e00480150006003c21b8239006a080c23283c904a608cc16c826703ba09c4168813b03a20514162814f038a056415e8163036a0a0c0d6828b034a05f40ce8185032a06322a4c00b00120054003801307ea10dc0068239006a080c29d812f026e05040a5815502be09fc0b8823d051e06040c48191033206842a582bd038a153426c80ef020603fc28d84670a92094c0db82d90a82077416881d08a9b002c0048015000e004c00882f307be10dc21a8017005e08e401a8205040614d40e98539021a0e3c29d812f026e05040a5815502be09fc1f183fb049a0b1c16281c703a2150c15f82d1044606dc0ee82d904a61194229845b048e0ab40d2819d032a06342a6823b050e0a440c18299031608fc0c98411033613b40d180c70556038c15a80dd0492121c20785248a9b004400b82050a7204341c783ad090a13ac27f80c701c6035a2a5c0010016002400a8003001e004c008835f05c60bcc21a8017045208ac11c811304ae081429c810d071e06d40d681a5033a06540c68185052605d4141816302b2053c0a2813b0266152c12383c90466099c134813104e2049409c8235023e050c1f1825d029a09640ab822d02c20a040b98289052208ec0c18299075a0ebc0c5823f09d6064c063819b01c6068c06780d7035613f4159824907ae137426f83b9074a043c08282148a970004005800f002600441af82e305e6005c114822b0472044c12b82050a7204341c7853b025e04dc0a0814b02aa057c13f82a905560acc0d182490336064c0c58183052e0a4411f8173050e0a0411d8161075a0ebc0ab814d028604e4098826f0256099c11a812504660f8c08f84eb04ba031c12c80e3045a033c06b83d709be0e8427e45498016002400a800f000e004c00883f5086a005c00e800d0472081429c810d071e14ec22283fb048e08d426c82ad04de01f405180c5034a04e405080c301c606740a18091012e02dc0688195029a13840c68157030a05841498281051208ec1d683af09fa13ac1d883b3041613a22a2c0010016002400a800700260014008835f05c610d4114822b0472044c12b853907560e142038403070e08ec116810504b2085412e810f023e049409581310272050c0a6815702c20a04144817b0306062c0c9819b0346150c0e581c70a8a11141fe83ff048e08f41258293057e06140db818d055a06540d2819c8a8b002c00a8003001e001c00983df001a08e429c810d049a0b140e281bd036e06bc0d3819f032e063c0c3817f051a0a140b2815b02a2051c09e8547036a0af412583f307e2151411a84d908be09cc062826901c608cc06f83c90a55151e000800b00120054001800f086a06b415581a5048e06741e4819504660634134818504e60a4c11a83b704791516005800700260044179800d0a7204341c783f307e208f426c829300fa0a6c050823f01360fdc1f6851c8a870bac17c834f0062089429a81d105960b4412781dd06b60c7c0f184cd03fa079a29ec0010016002400a8003001e001c009801105d60be41f0834f086a00c411c82250a6a14ec1b78389078e0ddc1da8247046a08f41378139028605340ab8161050205cc14881830316064c0cd81a3055606d429e82510a7e0eac203823b05120a4c0c2818d032a06740d282ad036e06f40e2854103a20b2c168824f03ba0d6c18f81e3099a07f40f3453f80120054003801300220bcc17382eb07be0d3c21b8239006a080c29a81d30a72043429f823b05120a4c0c2818d032a06740d282ad036e06f40e2854103a20b440ee81e305b2079c12981f308ce114c12682c7038e06fc15f81b904960abc22f81a7033e065c0c7818705360a5411f828b07ee0a0c13c8543073208dc1a2830b0959150e0088017040a14e4086838f09ee13c405580c301711506003801307be072c16281c7049a0afc1ff824a8a7f002400a80070026004417582f9069e10dc00b802d006200cc01a8205044a080c29c810b021a0e3c1d683af0a7e10942a0825305b2077416881d10a860ffc12582bd038a07240e782cf03b60b5c0f381fd0992133c110822709e213fc06380e301ad150e00a8007002600441ef8017040a14e4086838f049a14ac162808b038a028415e8091049610a4278454180120054003801307ea14e40868467091a117c27f851b012e0284043453f80120054003801300220bac17c83df069e00b40188033044a14e4086838f0a6e13dc110809501560284061808b017613fc11384cd03fa079c0f181dd05a2074429f84670906093412482c5056a07140de453f801200540038013086e094c29582d707fe076c12582cf057a073c0e481c48a7b002400a80070026004417982eb05f20f7c1a78437005a00c4112853503a614e4086845108d2108421182530496093415e82c7038a071c16282bf03a20b2c0db81d5055a076c0d282d7033a079c0ca81fd031a061414c8293047e0a2411d83ab0a6e088420884cd06b6093a29dc0010016000c007835f06c208a4115811304ae045408b811b024204a4132812304be0474118825b06c608bc1b982328a73042408345378022005c102838f075a0ebc27884f70172030c055453580120054003801307c210dc01a820303ca077c0eb82d303ba094416c846904a5) (q (ReplayFast.packedGroup 6 0xd242a384e106de0e2429b45478002002c007800500220d7c171834d07620e8424984a306f2129229dc00100160d7c1b08229045608e40898257022a14ec09781370282052c0aa815f04fe1514118828705160a0c0b18159029e051409d8133025a098c08f8547049614d41da83b7045e08d412d8271023a04ac13045358002002c0048015000e004c1af836105c60bcc1ef83e1086a08a4115811304ae14d40e98545047a0a440c1818b0326066c0d182ab036a0af40e2855107f610741bb824d04a208bc29882c7058a09740e3854304b20afc11681b70aa60ab420481a5047e067414c819503191546000800b0006003c1af800d045208ac0898257022a045c08d85450462097c11a84d904e20dcc13382328a8f00040058003001e001c009835f001a08a4115811304ae045408b811b0a8a08c412f83f307e208d426c827106e6099c119454b8016004c00882e705d60d3c00b8239040a14e4086838f0a7613c427683ad07320f8c11d84ab046a0a2c11b826f050604e413c814302ae05322a0c009002a001c00983df07c210dc01a82030a6a074c0be8185031a06540ce81a5055a06dc0de81c50a8207442a581c7058e0934233842304a6094416c81dd05a1152e0038013037e0afc0dc824b055e0fcc0d3823d033e0a540cb818f030d14f6000800b0006003c003801306be0d841f0800d045208ac11c811304ae04542a282310a7a08bc12d811d04c204ac0988139028605340ab8161050215241b882ef05fe138403f80a701a2028406180e30122025c04e80bf018a152c128854704760a240bd81830316064c0cd81a3055606d42a8823d09b20fc412582bd0a9a07122a8c00700260f7c29a81d307e60ff4125824d057a0b1c0e281c7058a0afc2a881b7031a0ab40ca81a50339151e00882eb05f20d341a78017005a00c40198205044a14e4086838f075a0ebc27884ff0442089c26684d700960134020453f8002002c11c828905160a4c141823d02c60edc0ac8235029e09c40a2813a8aa3002400a80070026004417983f5069a0d3c21b8017005e00cc01a8205040614d429c810d071e0744165854305a2088c0ee81e305b2079c12981fd0402119c229845b09ae089c2a8823b051205ec14c823f0aaa13b42938525080a106c29045518a7204341d684fe8a97002c0038013001a107c20e84d88a9300040058009002a000c1af836105c610d42a28499093a00e402680448a8b00040058009002a000c0078007002600441af836107be0fd421a8017003a0034114822b0472044c12b8115040a14d40e98539021a0e3c29d8363060214f4117825b023a048c2a2844d083e10742108423048e08f426c82350496093403e80a3018a09bc16380a10186038c09c81c70122025c05b80d102860afc270814d036e055c1568161034a0a040ce8195031a0614149828904760eac1d683af09fa13ac1d383b3041613a22a2c00b00120054003801300220f7c1f08437086a005c0068239006a08141018539021604341c7853b025e04dc0a0814b02aa057c13f817104a215142a483ff07e60fc4126823d09b208d4147807d04de06040508139031202340488143032205340cc8157034205842a5828102e60a440c1818b0326066c0d18551037a071416281d10a860b4420981dd09e20b641cb839504a61194123853f05551546000800b00120054001800f06be0b8c1798435045208ac11c811304ae06dc0d781a7033e065c0c78187052a153c141816302b2053c0a2813b04e204ac13381250466047c1e4825d048e096415682ab045a069415a8553033a09241eb8195047e063414c454f80220bcc00b82050a7204341c7817505160a4c11d829b075a08fc1fb84f08a9300040058009002a000c0078007002600441af82e305e60f7c21b8017045208ac11c811304ae00d410282030a6a074c29c810d071e14ec125854907ce0fa41fe83b7049a08d4163826f038e04e415f8143036e05340ab8161050205cc0bc8181031206440cc81a10a9e08ec1d683af0aa211941e4825304660b6413381dd04e20b4409d81d1028a0b140a781c502b20af40b181b5050606b40ba81a502f606740c18195031606340c981850532066c0be823f034605dc0d5828503660acc0b282bb0492056c0e181510586051c0e782c9027a0b3c2a381db024a0b5c08f81e704ba07f412c822d07ae1554278850501f2040c079455585d60be41a7802d006208941108411099a0d6c12745518002002c004801506be0b8c1798435045208ac11c811304ae091c15482ad034a154416281c5057a06d415982ab0492068c0cd81930316060c14b817b047e05d4141816302b2053c0a2813b04e204ac13381250466047c12e8259045a0f5c2a9808d01ca0284076808b01d214ac24184fe8aa700441718017040a14e426e84df07720e04087810504291546004801500220bcc17582f9069e10dc00b802d006200d41028225040614e4085810d071e07442a182d103ba078c16c81e704a607f422d848509fe02ec06b80c301c602cc06384f104421044264823f0642109414b852d0316064c0cd82a30346090c1558455056a09222a7c009002a00441798437086a005c0178035040a080c144817b0306062c0c9819b0346153c12382ad055606940da82b5033a0af41248195038a0634162829903a2) (ReplayFast.packedGroup 4 0x1f4077813b0142040c0a2809101fe053c28d81590a9e0a0c0b1454b8002002c003801300220d7c17182f3002e08a411582390226095c1028539021a0e3c2a2823107ce0fa41f983b7049608d415e8271036a04ec0d68145034a053c0ce8159032a058c0c68283030a05d40be853f02f605dc11d818305320a141d6818b047e05940c9815b033605440d18147035604f40d982b304e60aec124812d0386098c161811f039e0b2412e82cf04b2076c11682d707ae079c0fe855509e2141407c810301e51526000800b00120054001800700260d7c1b082eb05f20d3c21a802d006208e41128539021604342a284990a9208cc01c804f06b209a402680690266012c02f813b099a133c0a28221061a0e2c0a7815902c60a0c0ba854b07e60edc1258235057a09cc0da813d035a051c0d28151033a056c0ca8165031a0a140c2817d02ed152e00580070026003411e82950526152c0c28091031a02840ca807d033a13640d283f1035a092c15e81b48a7b00040058009002a000c007800700220d7c1b082eb05f20d341a78435004200b401882250a72042c0868545048e14f41ac8303093200e4027804d00d2012c02c805d00be019c26684cf04420c341c584250a82152c04880c70142038c03e807f019e035c29d823b075a0ebc27e821109ae))) (q (q (ReplayFast.packedGroup 3 0x54001800f000e004c008835f06c20bcc1ef83e1069a0d3c21b8017006608a411582390226095c08a8035040a080c29c810d071e1514118853d08ca113422283c70792094c128824d045e0b6412d81dd023a0b4413081d102560b1409881c5027206f40a181b7029a06bc0ab81a702c2067c140819702e6063c0c3854905de0bfc181854b047a0a4414a81830316064c0cd81a3035606cc2a783e307e2092c15e82bb036a070c0d682c3034a073c164819d059e06540ed818d05ae061414c81e70a7e08fc0fe82010476155426b83ad075e13b411380c709fe038c06b454f8016001c00983f5001a08e411a84d904e2) (ReplayFast.packedGroup 2 0x8d22a0c009002a001c009801107be0f8421a8539080e05f42a08185048e06342268445032a0944126819d0a86069416281ad038a06d40de82bd036e092c0d783f3034e08f40cf8295032e063c0c3453d800e004c00883df07c214e420383f107f61074125824d04a20af42a182c5038914e6000800b0012)) (q (ReplayFast.packedGroup 1 0x8ec116825902320474130812b026204e40a1814d02ae05841408541051614fc141818502c606340ac8195029e06740a281a5027606b413881b50a7a) (ReplayFast.packedGroup 0 0x800b00220d7c1718229045608e408982570a8a08c429c83ab070a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x4000000000000000040002011000044082000090000000050400810602000260 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000000040002011000044082000090000000050400810602000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0xb440f581dd03ce078a2a5c00b000e004c008834f002e00640168031040a081c11285370a7a042c0868319071e0a5414881830316064c0cd81a3055606d42a5823507c60f941f8824b057e0af40db81c5055a0b140d281d105960674168829f03ba078c0f381f903fa133418f8221049e101c22d853f09da02e406380c301c602a406980dd09ea13941dc83bd021e148c10a8105083209041a48305097d152e000801105be0b841a7802d006208e411285370a7a042c086831904de04e40a1814d02ae0584140854b038a0b140e882cb05a207740f181e703d607f426684cf063e08841c6824f080e14fc11d828b0506058c0ac814f028a04ec138812b04c208c4183849a8a7f004400b82050a7a04341c783ad090a13c428080c701c6035a2a6c001001608e42a3854d06ee0ed411a823d04de04e40a1814d02ae0584140853f02e51536000800b00120054007800500220d7c1b082df05c20d3c21a8017003200b40188205040e089429e810b021a0c641c784e100fe0284047809109c6139c1c283ad09e20884266804b00ca0134034804100a214ec298830705da126a29fc01105e60d3c00b8019005a00c411c8205040e089429b853d0216043418c838f052a0a440c1818b0326066c0d182ab036a152c0e282c503a20b2c16881dd03c6079c0fe853f099a09c418f82210276093c0a2840708b6053c0ac8163050605d4145829304760a6c1d68485047e13c406380e301a6037427184090a49152e005800f000e004c00882f3002e0034102853d021a0e3c0de82bd036e092c15683f307e2117c0d2819d032a06340c28299052608fc14483f704760eac1d684f1012202e405080c300fa02ac26c836f071213da2a2c00700260f7c11c803504060b640ee82d103a2072c0e38545049a0ff41fd83ff047a08d412582bf036e0ab40d2819d032a06340c2829302ea0a0c0b18159029e051409d82710256049408f85490a8e14fc13781e702720b5c0a181db029a0b3c0ab81cf02c2072414081c502e60af414881b503060aac0c581a30336064a2a4c0010016000c007835f06c20b8c114822b0472044c12b811506e608bc12d825d023a0964091822d02520ea4137823b02720a240a18281029a05840ab45458002002c001800f000e004c1af836105c608a411582390226095c08a82c5038a06f40db82ad034a06740ca818d030a151411e83f3076a0edc125822f046a0af412d81b5023a0aac09181a30252066c13781930272062c0a18183029a05ec0ab817502c20a0c14081630512056411d814f028a04ec138812b04ce0494130811f046209741b1825904660ea411645458002002c1af836105be0b841a78031045208ac11c811304ae0454112853d0216043418c829302ea0a0c0b18159029e051409d81330a8a151c09781370282052c0aa815f04fe05c41478181031206440cc81a1055206cc2a481c30586073c16781db05ae079c0f581fd040214fc267853b04e20e34119823504d20ddc117825b023a09841188307093515260038013047206ec15d81b504960aac1f881a3046a066c13781930272062c0a18183029a0a440ab8173050205822a3c0010016000c007835f045208ac0898257022a045c08d81210252099412f823306c608c22a2c0010016000c0078007002600141af836105be0b84114822b0472044c12b81150a7a042c1b9822f04b604740918129025e04dc0a0814b02aa057c13f85430522060c0c581930336068c15581b503760af40e1824b05860fc40e78235059e09c40ed812b05ae09840f3823103d60c1c176849a8a870004005835f05c608a411582390226095c0b98287050208ec0b083a902ae08b40a682590286097409c811f026204ac09245418002002c00480150006003c003801306be0d8417183df086e10d4114822b0472044c12b81150a6e074c234844d083e1074210842304a6091c11e82350496093416381c7057e06dc15681a5033a06540c68185052605d4141816302b2053c0a2813b04e204ac092811f0a820dcc117825b04ba047412c8123045a04a41d4826f047604e41448143050205340b081568a8300040058003001e0d7c114822b0472044c12b8115022e046c090853f03ce0b5c0ed81d503a20b140e282bd036a0aac0d1819b0326062c0c1829102e60a040b08157029a050c09c826f0252099412f823306c608c229fc00100160d7c16f82e1069e00c4114822b0226095c08a81170236089429e810b021a0c640f581fd0402133c29d838d0466099c12f8231060e126a29ec109020d14ee1a6834f06860d1c26b45398002002c001800f06be0b8c114822b0472044c12b8115022e046c29c823306c608c412f8261025204741378119027209640a1822d029a055c0b0828102e60a24148823b03060f440c5824903260ad40cd82ab034514e6000800b06be0b8c114822b0472044c12b8115022e046c090826504ce09bc0918139023a050c08c814d04b2055c1168161050205cc14482910476060c1e8818b0492064c15a819b0556068a29bc009002a001c00983e1086e00d410181e503be075c16981dd04a20b6423482528a6b002400a8007002600441ef83e1086e00d410183af08a608ec129828b05b20a540ee818703ae063c0e98197033e069c15781b9037e071c0e582c703a20934168842304a1) (q (ReplayFast.packedGroup 6 0x45401a82030a6e074c2a082c7038e06fc0dc853d047a0fcc20f83b50496094411782bf04b606dc08e854b0a9e0694138819d027606540a2818d029e06140ac817d02c605dc141828502ea0a2c0b2817b0476056c0c181510316051c0c9813d033609cc0d1812d0356153408f825d04b208b41e8824905660ad415e82ab038a091c162846503a2094c16882d903b91536001800f024a098c134823106c608ca29ec0010016002400a800700260d7c17183e1086a08a411582390226095c2a082910306062c0c9819b034614f4128844d0842091c12582ab057e06dc15a82ad049206940ce8195031a0614149817505120a0c11d816307a20564116814f04b2051408c813b023a09c42a681228a7b00040058009002a003c003801300220d7c1b082e305e610dc21a8017045208ac11c811304ae045401a8205040614f4086838f0a8214ec12583ff08420fcc29f8247055e069c0cf8197031e061c14a85350506058c0ac814f028a04ec138812b0a9e047408c825b04b208bc116836f07120f0c1c2855305260a2429c823b037a0eb41d783d1038a092416282b703a20ab416881a503ba067416c819504a6063422f829909ee08fc05583f7018602e427845538002002400a801105c20bc41798437005200cc01a82030a6e14f4085810d071e15040c2829b031a08fc0ca83f7033a0a940d282ad036e0adc0de8249038a0f5416281d105960b440ee81e305b2079c12981f703fa114c22c845f0aa61544113835b049e149406080c3015e02cc28e852d07de087412183210979154e1798017004e081410d831b048611541f7850f0a1202b406180bc8aa3002400a834f086e00c4112853d02160c6426684cf063e0c841278243090e1154292852d0182030c059454f8a9a048a29ac00b002a003c00882f3002e0034102853d021a0e3c0ba853505160a4c11d829b07560eb411f83f709e2024405c80a1018601f404580ab09b214ac1b7838908be13da29fc0010016002400a8003001e00441af836105e610dc00b800d045208ac11c811304ae045401a8205040614f4086838f08ca0f1c129822f09b20b6412d807d03ba047405082d1024602440e8854d058a09c40e2813b037a05140db814f035e05640d38163033e0a0c0cb8175031e0a4c0c3829b052a08fc14583f704760eac1d684f08a7700040058009002a000c007835f06c210d4114822b0472044c12b81150a820afc0db854b034a06740ca818d030a0a4c0ba828302c605640a78145027609c40958539048e0f1c117825b023a1534091454b8012005421b8435006a080c0d682ad036a091c15e8465038a094c16282d903a2077416845458002002c00480150006003c003801306be0d8417183df07c210dc114822b0472044c12b8115006a080c29b81d30a820f8c1f883fb083a0edc1bb824b049a094411e822f058e096c0e3811d057e048c2a681b7026204e40a1814d02ae058414081730522060c0c581930336068c0d5854508ca094c16c81dd05a2074416281c5057a06d415981ad049206940ce8195031a0614149817505120a0c11d816307a20564116814f04b2051412e813b023e04cc092812d04d2098c1198363046115160048015001e004421a8017040a14f4086838f048e1384156807f034a02840ce8091032a06340c28293051208ec1d583ad09d51506000800b00120054001800f000e004c1af836107be0f8421b8435005608a411582390226095c08a803504060d6410f831d0a8209442a2824708ca11141e383c904a6093411782d904b6077408e82d10246074416281c5037a06dc0d781a7033e065c0c781870a9a04c409c8143029a055c0b0828102e6152c11a83f1076e092c11e82bd052206d40c181ad031606940c9819d033606540d1818d035606140d98293057605d40e182830586058c0e78159059e053c0ed814505ae04ec0f381330a75152e0058007002600441798017001a08e4102853d021a0e3c138813b028a053c0ac8163050605d40bd81830316064c0cd81a3035606cc2a5824b07e60fc411e84d9052a0a4c03e828b0536028411d823f01220eac1d683f709e1152e11c82bd057606d40e181ad058606940e7819d059e06540ed818d05ae06140f3817d0a7605dc1398285027a05940a3815b02a11536001800f0256099c130823306c608c229dc00105be0b841a78031044a14f4085810d063207ac0fe8201099e14ec1c6823304d20984118830709351516000800b00120054001800f000e004c002801106be0d8416f82e105c60f7c1a784370032007c0188229045608e40898257022a081c112853703a614f4085810d06321514129846708ca114c12682c7038e06fc0dc82af034e067c0cb818f030e15341d1837106e60dd4117825b023a048c094812f026e05040a5815502be09fc2a1854b047a0fcc1db824b046a0afc13781b702720ab40a181a5029a06740ab819502c20634140818502fa05dc142816502b605440a3813d04e604b429f823b075208b412c825d023e098c118830705da126c0218051009a01a401b803d00b60184032849709821334267834b06a20c341c58495041e12ba29fc001000a0b7c17082390a7a042c144828b02f60a0c0c18163031605640c9814f033605140d1813b055609c40da812b057a09840e28231058a0c1c17681d10936) (ReplayFast.packedGroup 5 0x9002a000c007800700260f7c1f084350a6e074c2a383c9048e151412682c7038e150411e854304a2107421082350496152415f8293036e0614156818d034a06740ca45418002002c00480150006003c003801306be0d8417183df086a08a411582390226095c29b81d30a82151c1b983c9045e091c2a2824d058e071c1f983b7049608d415f81b7055a06940ce8195031a06140be854902f6060c0c581930336068c15582b504920f4c1e7823b045a0a2c12c828304ba058c08f8159024a053c0958145027609c22a4c2390a8e05d42a48283023e058c09281590256053c13881450275150e000800b00120054001800f000e004c1af836105c60f7c21a8229045608e40898257022a14dc0e985410a8e0dcc1e4822f048e096c08e8123025204bc09b8141029605540af827f0a86151412682c7038e06fc0dc82af034e067c0cb818f030e0a4414a81830316064c0cd81a3055606d429e84690a6a092c15f81b7056a0ab412481a507a60f3c0ce823b045a065412c818d04ba061408f8293024a0a2409582810262058409c8157029a050a29ac0010016002400a8003001e001c009835f06c20b8c1ef8435045208ac11c811304ae14dc0e985410a8e0dcc1e4822f048e151412682c7038e06fc0dc82af034e067c0cb818f07e60fc429a82350506058c0ac814f028a04ec138812b024a047c12e854904b20a4c1168185079e06341248195056e067415681a48a7b002c00480150006003c003801307be10dc00680350406151c1b983c90a8a093412982d903ba0b440e882c5038a0af4125842107e60fc429584d901be038c06245458002002c00480150006003c003801306be0d841f08437086a08a411582390226095c08a8035040615042a38373079208bc123825b023a048c094812f026e05040a5815502be09fc2a1846708460ff41fd83ff04a6094411e823504960b64148826f03ba060c09c82d10316050c0e88193029a072c0cd8157038e068c0b082bf05560a040db82b5055a09240d283d3033a08ec0ca8289031a061414945478002002c0048015000e004c1af82e307be0f8421b8435045208ac11c811304ae00d410185410a8e151411a826f0272050c0a6815702c20a040b9853d049a119c222842307fa0ffc129824704a208f412582d9052207740c182d1031607440c981cb0336071c0d182bf055606dc15a82ad049206940ce8195031a0614149817505120a0c11d816307a20564116814f04b2051408c813b023a09c42a7453d8002002c0048015000e004c1af836105c60f8421b8435045208ac11c811304ae)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x4000000000000000040002021000044082000090000020050400810502000260 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000000040002021000044082000090000020050400810502000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1b0411)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x20000000000000000000000000000000200000000 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000000000000000000000000000200000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x484330029)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x80000000000000000800000000000000 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000000000000000800000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (q (ReplayFast.packedGroup 5 0x14fc11f8539075a08ec143828902d6058c0ac814f028a04ec138823507e20edc125823d057a0a440da81830556062c0d1819b032514fe00480150006003c003801307be0f8421b84350796118c2258443048e09341288253006a080c16c81dd05a2074416281c5037a06dc15681a5033a06540c6853d0a7e0a5c14c818b0326066c0d182ab036a0af412583f307e208f411a829104e205cc09d816b028a058c0ac814e8a73002c00480150006003c003801300220f7c1f0834f086e10d41e5843b087a118c2258443002e007c0188033048e09341288253006a0814112820305b2077416881d1058a071429d810b021a0c641c7853d026204e40a1814d02ae05840b4853f030206240c8819903420aa40d985390a8208f42a1816b02c609e40ac814f028a04ec138823507c60fc4277824b018e0af415d80e3036a0acc0e180d705560b0c0d181cf03360b3c0c981db03160b5c0c181e7052207cc0fe828704760eac28084fd044e11fc124831d099a133c186838b0a6e0d1410784ae8a6f004429d810d071e14dc11b45438016002400a8003001e001c009801107be0f8421b8435073a0f2c231844b0886005c0068247049a09441298035040a080c16c81dd05a2074416281c50a6a14ec086838f02e60a24148823b03060eac0c584f1032602440cd80a1034601f415584d9036a0fc415e824a8a8300040058009002a000c007801300220bcc1cf843b087a118c00b8019003600c40198205040e089429a853b021a0e3c29e83e707d20edc11a8271027605140a7815902c605ac144823b075613c406380f901c6040c06980d701c203cc28084fd0a0a089c104847f0a5e1024271453980120054001800f000e004c1ef84350796110c123824d0a7e06040c481910332068415481b307ee14e412582c303860aea29fc001001614f40988139028605340ab816102d205c40bc828f02e608f40b583b702c608d40ac8271029e051409d453d8002002c001800f06be0d841cf839d045208ac117811304ae045412d811d024604ac133826104660d8c118453980120054003801307c210dc231844b04a2094c01a820305b2077416881cf05920b3c29c81db03f6079c16b453b8212041a29cc005069a00b41108411049e0d6c1878313098d14de0048015001e001c00983f5069e10f421c844b002e00c4102822509d602440508085011213ec27c842d0a5114d600480150006003c003801307be0f8421b84350796118c2258443048e09341288253006a080c16c81dd05a2074416281c5037a06dc15681a5033a06540c6818502f60a4c0c1823d03160fcc0c9824b03360af40d181b50555) (q (ReplayFast.packedGroup 1 0xbcc1ef83e1086e10d41e584630896110c123824d04a2094c01a820305b2077416881d1058a071429a853b021a14f40988139028605340ab816102d2) (ReplayFast.packedGroup 0 0x40058009002a000c00780070026)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x4000000000000000080002001000044082000090000020050000810402000260 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000000080002001000044082000090000020050000810402000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1839b001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x80000000000000000000000000000000800000000000000 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000000000000000000000000000000800000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x5340ce8157032a05840c68281030a0a240bd85450532071411f82c50a0a10242a145538002002c0048015000e004c002801105be0b8417182f307be0f8423e847b08ee005c00d802f00660034123824d04a200d4102820303ca077c16981d3058e071c29a810b047a136414883f10306092c0c582bf032606dc0cd82ad03460694155819d036a065415e818d038a0a64162823f03a2150c1688223081207740f182d903ce094c0f581ff067e0d0419c84d50936089c1048525080213722a8c0010016000c007835f06c208a4115811304ae0454094855102460dcc08e825b045d1536000800b00120054001800f000e004c002801106be0b8417882e307be0f8423e8473002e0034114822b048e044c12b82050a6a042c086838f075a0ebc27880910172031c05080c301c601f405580d709b20dbc1c4837309ee1094213854d04721504095855104de04e40a1814d02ae058414081730522060c0c5819303360a8c0d1824305560c6c15a85530462098408e811904b208b42aa83d104920c2425e804700d6013403a803f00e6134c19f833706aa13522aac4fd091e13fa2a9c001001200540038013000a0b7c17082f107be0f8423e801b006614d408582ed05f612f4023806b009a01d401f806f00e6134c24d833f09aa082411384fe8aa300040058003001e0d7c114822b0226095c08a811702360484094826504be08cc1b182308a9b000400480150006003c003801305c20f7c1f0847d08f611dc12682510a6a042c18c832b085e0d94194854f04a608c4254853903e2070c0f382c305ae073c0ed82ce8a6f00040058009002a000c007801300220d7c1b082e308e6005c114822b048e044c12b82050a6a04341c7824b057a06d415581a30336064c0c581830a6e04b42a681310272050c0a6815702c205a42a8816302b2053c0a2813b04e2152411a823907c60edc1bb836509da08f411782310122031c14882630142038c143811f00fe035c11d825d09c20eb41d7825908d608b41d484fc8aa300040058009002a000c007801106be0d841718473002e08a4115811304ae081429a810d071e05ac1418173051208e4148823b06ca08f41d683af04620ed42788263045e0244063811f04ba0284071825900fe035c11684e108d60ea427e454d8002002c00480150006003c008835f06c20b8c2398017045208ac0898257022a081429a810d071e152c09b8141029605540af812b024a047c2a682350a9e08e413f8551052208f41da822f04b6097408e825902460984116812904ce08c41378363027208cc0a1814d02ae0584140828904760eb41d7846b075213c427e80c701c6035a2a8c0010016002400a8007002600441af836107ea11ec23b8017045208ac0898257022a081429a810d071e05cc1438281047605841d6815709e205340488143014204e4043826f0a3604a41da8123045e047412d454f8002002c001800f06be08a4115811304ae045408b811b06ca0d9c118853b04bd1536000800b00120054001800f002600441af836105c611cc00b82290456044c12b8115040a14d4086838f0a9604dc0a0814b02aa057c1f183b706ee13b411e822f0122031c148825b04ba0284071811d04b201fc06b8261045a13841188365047209fc143823b075a0ebc23583a909f9152e000800b06be0d84114822b0226095c08a811702360484093812f04da04a411a812306ee047412d822e8a93000400580070026091c0988271027208d40a183f1076e0534125823d02ae0af40b081b505020aac0b981a30522066c0c181930315150e0048015000e004c00283e108f6094401a820303ca077c16981d105960b4412781dd063e0c5418783130a85151e000800b0012005400780070026001416f82f105e60f7c1f0847d08f611dc23980170046091c1268251006a081410181e503be0b4c0e982c7038e0afc15e81b7056a071415682c5034a07440ce82d1032a07740c681e305b2061414c81e704a60a4c11f81f5067e08f41f383e9076a138403f80a10132141410b840f096a0cf412445418262150409c8281028605840ab814c8a8b001c009824702f60a4c0c1823d03160fcc0c9824b03360af40d181b50555150e004801508fa00d410181e305b2079c12981fb06ae131a2a0c0010016002400a800f002600442398017040a14d4086838f02ea0a24141823b02c60eb40ac814f028a04ec138823507c60ddc27584e10122028403f453f80120054003801305e60f7c1f0847b08ee091c1268251006a080c0f281df05a6074c16381c7037e06e415781a7033e065c0c781850536063411f819507ee067412581a5057e06dc156453d8002002c0bc828f02e608f40b583b702c608d40ac8271029e051409d4539800e004c12381bb0a7206d411a82ab04e2068c09d819b028a064c0a7818b02b2060c0b1816b02e605e41488181047a06241f981910496066415d81a103660aa229dc0010016000c007835f06c208a4115811304ae0454095826704c208cc08e837304b608ba29cc0010016001c009835f06c208a411582470226095c08a83f1076e0ddc125823d045e0aec12d81b3023a0aa413081a1025606640988191027206240a18181029a0a3c0ab817102d2058229bc001001604cc139813b046a05141db814f047a0564148816302e605aa29ac109020d) (q (ReplayFast.packedGroup 6 0x77416782d103b60b2416b824f03ce0c3c18981ed093d1566000800b00120054001800f000e004c002835f05c60bcc1ef83e108fa11ec23b8473002e008c114822b048e0934128811304ae00d410282030a6a042c095854f04ce04941308239023e08c4140825d06c60bb40b98259046605e41168181052e0ea40c4823f0aaa064414e80d701d2066415080e301da068406480e5055206cc15982bb03860b0c0e782cf03b6156412982d905ae07740f382d103f60b241278315061e0c4c26182170622137c1dd82408ab3002400a8007002600141f0847d08f6094429a810b067e0d0419c855903ce078c0ee82d10592093c18a830f06ae131c26a806300d2015a2acc00105be0b841798017040a07ac0fb849b0ab20c0412483d707b6140a2a3c0010016002400a8003001e001c009800506be0b7c17082e305e60f7c1f0847d08f611dc2398031045208ac123824d04a2044c12b8035044a080c29a810b06321044248823f0a7608e4140828302e6058c0bc8159052e053c0c58145032604ec0cd82a304e2068c153812b04ce0aac0928261036a0ad408f8231057a09741b182ed038a096411982c5045a11ac0e883a90a020b4407e81dd0206078c16c80f703ce094c0f581f703fa0d0419c849b0ab20be418084c904920c94206846f048a0f7428b453b80120054003801307be0f8423e847b08ee091c1268251006a080c217854f04a614f416c829703ba062c168819303a2066c16281a3038a0aac15e81b48aa7002400a84730512154c140854f047114de0048015000e004c17983df07c211ec23b8247049a094401a820303ca077c16981d3058e071c0bd82930a8a08f40e283f3058a092c2a182bf082206dc11f82ad053206940c6819d0329155e000800b00120054001800f000e004c002835f06c20b7c17082e305e60f7c1f0847d08f611dc00b801b005e00cc114822b048e0934128811304ae045401a8205040607940ef82d303a60b1c0e38535021615442ab83e707d20fcc1da83b7049608bc11a82bf04b609bc0db811d02720ab40918143034a05340ce8157032a05840c681850a6e05ec2a28183053207140c5823f058a064c0e8854303360a8c16882230346077415581e305b206d415a81e704a607ac0fb81ff067e0cdc1a085590a7608ec2a9812b04ce0494130811f046209741b183390936096411984d504120c041168227049210241ed846f0a0a145c06480e301b514ee0088017040a14d4086838f075a0ebc248853b09e21054063854701c611ac06b85008a6f002400a8007002600441ef83e108fa11ec23b8473002e00bc1268251006a08141018535021a0e3c0ba816d02ca056c0a88147027a14dc0e282c503a2150c168822303ba0b64129842f04720a04144823b075a0ebc248853b09e21054063810f01c6085406b810508da14022abc009002a001c00984730aa208f42ab83f1046a09bc09c8143029a055c0b0855b052615340b5828102c608e40ac854f029e09c40a2813a8ab7002c0048015001e001c009801105e60f7c1f083f508fa11ec23b8017003a0094014800d048e09341288035040a080c0f281df05a6074c16381c7037e06e415781a7033e065c0c78535021604341c781850536063411f8195033a0a940d282ad036e06f40e282c503a2150c168841703ba078c16c81e704a607dc1a085590432109c1f7851d013602bc06580e70142030c07180ed00fa020405c80d901d6136427884ed06de0f0c1cc820b09d21434285820d043a0f6c08882130a25156600082e105e2090c18d833b097914ee00a8011002e081429a810d071e0eb41d7849109e2031c07180d701ba140423c85268a9b002c0048015001e001c009801107be11dc00b802f001a09341028535021a0e3c144823b075a0ebc27880910172031c05080c301c601f405580d701ba13641b7838909ee10ac2a681bd038a0b142a182230922149c23c85008a9b091c0db854d055a06922abc0010016002400a8003001e001c009801106be0d841ef83e108fa11ec23b8473002e08a41158247049a09440898257022a00d4102820303ca077c16981d3058e071c29a810d071e092c15f81b7055a06940ce8195031a0614149817502da05940ad8151028e04f429b81c5058a07442a182d103ba0b64129842f0472155c1f1837709da08bc04880c701f2096c05080e30206047403e807f019e035c06e80f3024613841b8853b04760eb41d7846b0922140229dc2890a760a0409881610272055c0a681428aaf002400a8007002600441fa847b08ee005c1028535021a0e3c2a882350a3609bc04381390142050c048814d09e2055c1d6816104760a2414045538002002c0048015000e004c1ef83e108fa11ec23b8473048e09341288035040607940ef82d303a60b1c0e383f3076e092c11a82bf04e206dc09d82ad028a06940a7819d02b206540b1818d02d60614144817d0a8a0a2c0e28283058a08e40e8842f05a2094c16c81dc8a7700040058009002a001c009800506be0b8c17983df07c211ec23b8473002e08a41158247049a09440898257006a081410181e503be0b4c0e982c7038e14d4085854b026e05040a5815502be1544095854f0a76049411c8231023e09fc176825d050e0964116855307ce0fa41f983b7049608d415f826f036e04e41568143034a) (ReplayFast.packedGroup 4 0x154c0ce823d032a0a440c682988aab00040058009002a003c009801106be0d841718473002e08a4115811304ae081429a810d071e0f8c1bb84eb045e0244063825d0142038c12c807f01ae08b427083a90aa914e60058009002a001c009801107be11dc2398017049a081429a810d071e04c409c8143029a055c0b0853904720a0414185410512058c11d8159075a0ebc235814f028a04ec1388549046a07141f182c509d6150c063849101c6035c280453980120054001800f000e004c17983df07c211f423d8477049a094401a82030a9605c4195842f06ca0c9c129823105b214e40ee81c305a20b0c16481cf059e076c16b81e703da151c12784130822092c29d823e8a8f000400282df061e0c4c24f454b80120054239854b026e05040a5815502be05a413f81610472055c2a7814d0262050c09c45538002002c00480150006001c009800500220d7c1b082df07be0f8423e847b08ee11cc114822b048e0934128811304ae045401a82030a6a04342a883e707d20ed41db822f046a096c137811d0272048c0a1814d02ae05840b481710aa608ec1d683af0a8e150c16281c5057a06d415581a30336064c0c585590a7a09c40c0813b031205140c8814f033205640d0816305520a0c0d9823905760cac21783270386094c16182d9039e))) (q (ReplayFast.packedGroup 3 0x8ac08982570a6a0e14116825902320474091812b04ce0494130811f046209741b1822f06e608ca29ac009002a0044239802d0a6a04342a8854b0aae088429f853702ea14e4095854f024a08e408f854102e60a1c140823b02c20eb41d7855502ae08d40a6826f028604e22a0c009002a001c00982f307be11dc123824d0a82150c16281c5037a06dc15681a5033a06540c6855304960fcc1fb823d047e0a641484553848e0af42a981b5047a0aac14881a30306066c0c9818a8a83002400a800700260bcc1ef83e108f611dc123824d04a200d410181e503be0b4c0e982c7038e104c208824b047e0afc0db82ad034a) (q (ReplayFast.packedGroup 2 0x4c008835f06c20b8c1ef847708e608a41158247049a044c12b853507560e14203823b045a150c12c82c5038a06f40db82ad034a06740ca818d030a1514144816b02c605640a78145027604cc096855104e2152411a823906ee0d94117823104ba098c08f45518002002c001800f00220d7c1b082e30452) (ReplayFast.packedGroup 0 0x800b00120054001800f000e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x8000000004000000000002001000044042000090040020050000811402000260 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000004000000000002001000044042000090040020050000811402000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 4 0x63411f8195033a06940d681b5057a092c1fb83f307e208f411a84d9052a09c403e813b01420514048814f02b2058c141828b04760eac1d684f08a6f00040058009002a000c007801300220d7c171836906d60db42398017045208ac11882390226095c1028535021a0e3c29c81310272050c0a6815702c20a040be8177050a05940ad8151028e04f429b812d04d2098c119811f04ba096411683850a760a0c0b18159029e051409d8271046a0f8c1db823d05260a2411d83ad075e11ac1d484eb09fa031c07180d68a77000400480150006001c009800500220b7c17882e305e60ccc19783df07c210c423e847b08ee005c011802d049a09441298035040a080c16c81dd05a2074416281c50a6a04341c78175051605ec149823b030608f41d683af08d60ea40c583f309fa064c12580d701d2066c15e80e301da068c0da80c701ca06ac0d684f10366069411082bb033a070c0ca82c3031a073c1648299059e08fc0ed841105ae093c0f38315061e0c4c0fa81fb098612cc10b83b909b914e6000800b0006003c1af836106d20dac114822b0462044c12b8115022e046c12f812b04ce0984119811d06e6096c11745378002002c00480150006003c1b68473047204cc139813b046a05141db814f047a0564149816302ea0a0a29ac109020d) (ReplayFast.packedGroup 3 0x6f40db81af034e067c0cb818f030e14d4085810d071e14e429b836f07120ddc1da8235047a09c414a813b028a053c0ac8163050605d414582930476061414d83ab075a0ebc0c6823f032a067415281a5035a06d40dd82bd0386092c16183f7039e13c416780b903b6030c16b80ab03ce13dc0fb8425084e12ec12145378002002c00480150006003c003801300220d7c1b082f306d20db41ef83e1086211f423d847708e6005c0068229045608c411c824d04a2094c0898257022a00d4102820305b2077416881d1058a07140de81b7035e069c0cf8197031e061c29a810d071e14e4117825b023a098429b81850536)) (q (ReplayFast.packedGroup 1 0xc00780070026004417082f105e60db4199833107be0f84218847d08f611dc2398017047209341288253006a081410182d903ba0b440e882c5038a) (ReplayFast.packedGroup 0 0x40058009002a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x8000000000000000000002001000044000000090080020050000810402000260 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000002001000044000000090080020050000810402000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
set_option maxRecDepth 65536 in
private def pr_13 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x484750029)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_13 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_13).2 = 0x8000000008000000000000000000000000000000000000000000000000000000 := by rfl
theorem last_13 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000008000000000000000000000000000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_13 ok_13
set_option maxRecDepth 65536 in
private def pr_14 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x183c5001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_14 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_14).2 = 0x8000000000000000000000000000000080000000000000000000000 := by rfl
theorem last_14 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000000080000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_14 ok_14
set_option maxRecDepth 65536 in
private def pr_15 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x484710029)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_15 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_15).2 = 0x8000000000000000000000000000000080000000000000000000000000000000 := by rfl
theorem last_15 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000000080000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_15 ok_15
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have c0 := Reuse27.link hp orient incl fit
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b4 : plus l z d 4 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j1.mpr trivial)
  have b3 : plus l z d 3 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 3 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j2.mp) (eq.mp a))
  have b12 : plus l z d 12 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j3.mpr trivial)
  have b2 : plus l z d 2 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j4.mpr trivial)
  have b20 : plus l z d 20 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b69 : plus l z d 69 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 69 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 4 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b50 : plus l z d 50 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b60 : plus l z d 60 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 60 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 59 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
  have b32 : plus l z d 32 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b84 : plus l z d 84 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b17 : plus l z d 17 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 17 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j14.mpr trivial)
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j15.mpr trivial)
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
  have b18 : plus l z d 18 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 18 = true ↔ (∃ i,(z i).2.val=17 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 17 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
  by_cases h_127 : (∃ i,(z i).2.val=62 ∧ (z i).1≠(z 0).1)
  ·
    have b127 : plus l z d 127 = true := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 127 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 62 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact eq.mpr (h_127)
    by_cases h_63 : (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1)
    ·
      have b63 : plus l z d 63 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 63 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 62 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_63)
      exact peel_all [127,255] _ (Reuse27.last_15 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b63,b127]) rfl
    ·
      have b63 : plus l z d 63 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 63 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 62 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_63) (eq.mp a))
      by_cases h_109 : (∃ i,(z i).2.val=44 ∧ (z i).1≠(z 0).1)
      ·
        have b109 : plus l z d 109 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 109 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 44 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_109)
        by_cases h_45 : (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1)
        ·
          have b45 : plus l z d 45 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 45 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 44 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_45)
          exact peel_all [91,219] _ (Reuse27.last_14 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b45,b109]) rfl
        ·
          have b45 : plus l z d 45 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 45 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 44 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_45) (eq.mp a))
          exact peel_all [219,255] _ (Reuse27.last_13 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b109,b127]) rfl
      ·
        have b109 : plus l z d 109 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 109 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 44 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_109) (eq.mp a))
        by_cases h_45 : (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1)
        ·
          have b45 : plus l z d 45 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 45 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 44 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_45)
          exact peel_all [5,6,9,25,34,40,47,64,66,77,91,100,103,134,138,156,169,255] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b17,b20,b23,b32,b33,b38,b45,b50,b51,b67,b69,b78,b84,b127]) rfl
        ·
          have b45 : plus l z d 45 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 45 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 44 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_45) (eq.mp a))
          exact peel_all [5,6,9,25,34,36,40,47,64,66,77,90,100,103,121,126,134,138,156,169,218,255] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b17,b18,b20,b23,b32,b33,b38,b45,b50,b51,b60,b63,b67,b69,b78,b84,b109,b127]) rfl
  ·
    have b127 : plus l z d 127 = false := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 127 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 62 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact Bool.eq_false_iff.mpr (fun a => (h_127) (eq.mp a))
    by_cases h_63 : (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1)
    ·
      have b63 : plus l z d 63 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 63 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 62 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_63)
      by_cases h_93 : (∃ i,(z i).2.val=28 ∧ (z i).1≠(z 0).1)
      ·
        have b93 : plus l z d 93 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 93 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 28 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_93)
        by_cases h_29 : (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1)
        ·
          have b29 : plus l z d 29 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 28 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_29)
          exact peel_all [59,187] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b29,b93]) rfl
        ·
          have b29 : plus l z d 29 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 28 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_29) (eq.mp a))
          exact peel_all [5,6,9,25,34,40,47,64,66,77,100,103,121,127,134,138,156,169,187,254] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b17,b20,b23,b32,b33,b38,b50,b51,b60,b63,b67,b69,b78,b84,b93,b127]) rfl
      ·
        have b93 : plus l z d 93 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 93 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 28 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_93) (eq.mp a))
        by_cases h_29 : (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1)
        ·
          have b29 : plus l z d 29 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 28 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_29)
          exact peel_all [59,127] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b29,b63]) rfl
        ·
          have b29 : plus l z d 29 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 28 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_29) (eq.mp a))
          by_cases h_80 : (∃ i,(z i).2.val=15 ∧ (z i).1≠(z 0).1)
          ·
            have b80 : plus l z d 80 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 80 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 15 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_80)
            by_cases h_16 : (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1)
            ·
              have b16 : plus l z d 16 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 15 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_16)
              exact peel_all [33,161] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b16,b80]) rfl
            ·
              have b16 : plus l z d 16 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 15 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_16) (eq.mp a))
              exact peel_all [5,6,9,25,32,34,40,47,58,64,66,77,100,103,121,127,134,138,156,161,169,186,254] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b16,b17,b20,b23,b29,b32,b33,b38,b50,b51,b60,b63,b67,b69,b78,b80,b84,b93,b127]) rfl
          ·
            have b80 : plus l z d 80 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 80 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 15 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_80) (eq.mp a))
            by_cases h_16 : (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1)
            ·
              have b16 : plus l z d 16 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 15 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_16)
              exact peel_all [5,6,9,25,33,34,40,47,58,64,66,100,103,121,127,134,138,156,160,169,186,254] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b16,b17,b20,b23,b29,b32,b33,b50,b51,b60,b63,b67,b69,b78,b80,b84,b93,b127]) rfl
            ·
              have b16 : plus l z d 16 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 15 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_16) (eq.mp a))
              exact peel_all [5,6,9,25,32,34,36,40,47,58,64,66,77,100,103,121,127,134,138,156,160,169,186,254] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b16,b17,b18,b20,b23,b29,b32,b33,b38,b50,b51,b60,b63,b67,b69,b78,b80,b84,b93,b127]) rfl
    ·
      have b63 : plus l z d 63 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 63 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 62 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_63) (eq.mp a))
      by_cases h_126 : (∃ i,(z i).2.val=61 ∧ (z i).1≠(z 0).1)
      ·
        have b126 : plus l z d 126 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 126 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 61 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_126)
        by_cases h_62 : (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1)
        ·
          have b62 : plus l z d 62 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 61 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_62)
          exact peel_all [125,253] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b62,b126]) rfl
        ·
          have b62 : plus l z d 62 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 61 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_62) (eq.mp a))
          exact peel_all [5,6,9,25,34,40,47,64,66,77,100,103,121,124,126,134,138,156,169,253,254] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b17,b20,b23,b32,b33,b38,b50,b51,b60,b62,b63,b67,b69,b78,b84,b126,b127]) rfl
      ·
        have b126 : plus l z d 126 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 126 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 61 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_126) (eq.mp a))
        by_cases h_62 : (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1)
        ·
          have b62 : plus l z d 62 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 61 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_62)
          exact peel_all [5,6,9,25,34,36,40,47,64,66,77,100,103,121,125,126,134,138,156,169,252,254] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b17,b18,b20,b23,b32,b33,b38,b50,b51,b60,b62,b63,b67,b69,b78,b84,b126,b127]) rfl
        ·
          have b62 : plus l z d 62 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 61 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_62) (eq.mp a))
          exact peel_all [5,6,9,25,34,40,47,64,66,100,103,121,124,126,134,138,156,169,252,254] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b17,b20,b23,b32,b33,b50,b51,b60,b62,b63,b67,b69,b78,b84,b126,b127]) rfl
