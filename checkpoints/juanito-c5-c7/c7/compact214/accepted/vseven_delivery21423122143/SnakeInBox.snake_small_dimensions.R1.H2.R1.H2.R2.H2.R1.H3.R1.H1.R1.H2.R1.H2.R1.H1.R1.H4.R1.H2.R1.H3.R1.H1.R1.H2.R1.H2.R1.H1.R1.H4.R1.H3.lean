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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 1049843277800734667185862017064)) (leaf 457201197817)) (.fork (leaf 55777923) (leaf 118210990497927))) (.fork (.fork (leaf 4522389) (leaf 67624059232283)) (.fork (leaf 58399683) (leaf 138005018271867)))) (.fork (.fork (.fork (leaf 4391281) (leaf 476933612333)) (.fork (leaf 57252663) (leaf 132505178595473))) (.fork (.fork (leaf 53746059) (leaf 95119231787051)) (.fork (leaf 52883652708) (leaf 703197093815532109814848192524))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 1228113899115946189564484649072)) (leaf 467537224469)) (.fork (leaf 56498907) (leaf 125907840344261))) (.fork (.fork (leaf 4571561) (leaf 70926889590881)) (.fork (leaf 46843117578) (leaf 140204577906811)))) (.fork (.fork (.fork (leaf 4473257) (leaf 56628540203047)) (.fork (leaf 58039191) (leaf 137997098901563))) (.fork (.fork (leaf 54712833) (leaf 106113677910161)) (.fork (leaf 443643552467) (leaf 931005867666333557035696324664))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 1129071441495703231432567619656)) (leaf 463107498759)) (.fork (leaf 56138415) (leaf 123708011454623))) (.fork (.fork (leaf 4522497) (leaf 68726792233005)) (.fork (leaf 43219853397) (leaf 139104664461493)))) (.fork (.fork (.fork (leaf 4440549) (leaf 42334217674757)) (.fork (leaf 57645927) (leaf 132507191861423))) (.fork (.fork (leaf 54352341) (leaf 99517815234611)) (.fork (leaf 437468783299) (leaf 841863304062557166928214392852))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 472235418401)) (.fork (leaf 56892171) (leaf 130307497500845))) (.fork (.fork (leaf 4972718) (leaf 85216110813211)) (.fork (leaf 50467438656) (leaf 141304224555201)))) (.fork (.fork (.fork (leaf 4497955) (leaf 66526426882073)) (.fork (leaf 58384695) (leaf 138001528610971))) (.fork (.fork (leaf 55073325) (leaf 109412615250051)) (.fork (leaf 453979579121) (leaf 990414902064831194602836918288))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel))⟩,⟨(endC h 26 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 1109252612881106658073752371264)) (leaf 460288582399)) (.fork (leaf 55958169) (leaf 120409073868827))) (.fork (.fork (leaf 4522433) (leaf 68723570810925)) (.fork (leaf 40669405231) (leaf 139100905971885)))) (.fork (.fork (.fork (leaf 4424177) (leaf 29138736029701)) (.fork (leaf 57449295) (leaf 132506789159081))) (.fork (.fork (leaf 53959077) (leaf 97318390276241)) (.fork (leaf 54494462076) (leaf 767577834835439091427274276902))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 1267728283084220674326203465856)) (leaf 470624609051)) (.fork (leaf 56695539) (leaf 128108474212521))) (.fork (.fork (leaf 4588005) (leaf 72018749857795)) (.fork (leaf 48185458718) (leaf 140204578857083)))) (.fork (.fork (.fork (leaf 4489617) (leaf 62129856897071)) (.fork (leaf 58383297) (leaf 137997233135739))) (.fork (.fork (leaf 54893079) (leaf 106115691307167)) (.fork (leaf 452368769771) (leaf 940910596906454227163330347068))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 1188490447982663666200514658400)) (leaf 464852542219)) (.fork (leaf 56318661) (leaf 123709622493385))) (.fork (.fork (leaf 4555177) (leaf 69825498701903)) (.fork (leaf 44964896879) (leaf 139105067163771)))) (.fork (.fork (.fork (leaf 4456897) (leaf 53331750412365)) (.fork (leaf 57842559) (leaf 134702591025205))) (.fork (.fork (leaf 54532587) (leaf 102815008776219)) (.fork (leaf 442032743119) (leaf 911196408632676376074215096368))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 473846227747)) (.fork (leaf 57072417) (leaf 132503030833321))) (.fork (.fork (leaf 53002939) (leaf 85218258542619)) (.fork (leaf 51809779796) (leaf 141304358904001)))) (.fork (.fork (.fork (leaf 4506029) (leaf 66528440279095)) (.fork (leaf 58384753) (leaf 138004481663099))) (.fork (.fork (leaf 55401045) (leaf 114909770817677)) (.fork (leaf 455590388467) (leaf 1015176725534081272640691126410))))) :=
  ⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 585) (leaf 1059748007188411278803332268172)) (leaf 460020114175)) (.fork (leaf 55810695) (leaf 120406925860891))) (.fork (.fork (leaf 4522401) (leaf 67626206978075)) (.fork (leaf 39192829977) (leaf 138005018599603)))) (.fork (.fork (.fork (leaf 4407723) (leaf 478410187567)) (.fork (leaf 57285435) (leaf 132506252353737))) (.fork (.fork (leaf 53926305) (leaf 96218610196615)) (.fork (leaf 53689057392) (leaf 757673105447744466510940487698))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(incC true 19 38 6 (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 1252872095844639916863203786938)) (leaf 467805692693)) (.fork (leaf 56531679) (leaf 125908377247941))) (.fork (.fork (leaf 4571565) (leaf 70927023808609)) (.fork (leaf 47380054034) (leaf 140204578660475)))) (.fork (.fork (.fork (leaf 4473317) (leaf 62125695688749)) (.fork (leaf 58203051) (leaf 137997233119291))) (.fork (.fork (leaf 54860307) (leaf 106115288703145)) (.fork (leaf 450892194535) (leaf 931005867666333557036501762104))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 1129071441495734758279360872520)) (leaf 464584073995)) (.fork (leaf 56171187) (leaf 123709085556881))) (.fork (.fork (leaf 4538769) (leaf 69823216607263)) (.fork (leaf 44025258081) (leaf 139105066770555)))) (.fork (.fork (.fork (leaf 4456849) (leaf 51132995575837)) (.fork (leaf 57809787) (leaf 133606435217507))) (.fork (.fork (leaf 54499815) (leaf 101717107974313)) (.fork (leaf 440556167885) (leaf 871577492225609516479219892256))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 473577759523)) (.fork (leaf 56924943) (leaf 131403384971311))) (.fork (.fork (leaf 5218508) (leaf 85218258296859)) (.fork (leaf 51004375112) (leaf 141304224686305)))) (.fork (.fork (.fork (leaf 4506025) (leaf 66528037642343)) (.fork (leaf 58384725) (leaf 138003542139035))) (.fork (.fork (leaf 55237185) (leaf 112713163448397)) (.fork (leaf 454248047345) (leaf 990414902064898750246649135120))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 1109271653573455062324326301760)) (leaf 461630923525)) (.fork (leaf 55990941) (leaf 123705863954577))) (.fork (.fork (leaf 4522465) (leaf 68725718556749)) (.fork (leaf 42686259806) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 4440493) (leaf 37933755179011)) (.fork (leaf 57613155) (leaf 132507057627309))) (.fork (.fork (leaf 54319569) (leaf 99513654550581)) (.fork (leaf 435857973953) (leaf 822053845287203942044074016780))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4276533) (leaf 470893077275)) (.fork (leaf 56728311) (leaf 130303738617901))) (.fork (.fork (leaf 4588029) (leaf 80823165411331)) (.fork (leaf 49796268086) (leaf 141302345244833)))) (.fork (.fork (.fork (leaf 4489645) (leaf 66524279119897)) (.fork (leaf 58384685) (leaf 138001260109979))) (.fork (.fork (leaf 55040553) (leaf 107211444477955)) (.fork (leaf 452637237995) (leaf 980510172086854270676569718796))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 1198399711211152762293703704676)) (leaf 466194883345)) (.fork (leaf 56351433) (leaf 124801751244899))) (.fork (.fork (leaf 4563499) (leaf 69827109511271)) (.fork (leaf 45636067449) (leaf 140200686117023)))) (.fork (.fork (.fork (leaf 4456945) (leaf 53332555767885)) (.fork (leaf 58006419) (leaf 134705544192197))) (.fork (.fork (leaf 54680061) (leaf 105014166282395)) (.fork (leaf 443375084243) (leaf 931005867408065628105368862776))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4374835) (leaf 476665144109)) (.fork (leaf 57105189) (leaf 132505178579089))) (.fork (.fork (leaf 53565813) (leaf 89619258433539)) (.fork (leaf 52212482138) (leaf 141304358985967)))) (.fork (.fork (.fork (leaf 4506085) (leaf 67623924883483)) (.fork (leaf 58384765) (leaf 138004616012003))) (.fork (.fork (leaf 55433817) (leaf 114912724066449)) (.fork (leaf 455858856691) (leaf 1049828770395719859609753681960))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(endC h 61 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 1054795642494563965795006758954)) (leaf 457335431929)) (.fork (leaf 55794309) (leaf 119311441764553))) (.fork (.fork (leaf 4522395) (leaf 67626072629275)) (.fork (leaf 38118957065) (leaf 138005018534011)))) (.fork (.fork (.fork (leaf 4399639) (leaf 478275953455)) (.fork (leaf 57269049) (leaf 132506252353681))) (.fork (.fork (leaf 53762445) (leaf 96216999387271)) (.fork (leaf 53286355050) (leaf 742796666782183246296282071052))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 1228113899115955198964373258352)) (leaf 467671458581)) (.fork (leaf 56515293) (leaf 125908377215173))) (.fork (.fork (leaf 4571563) (leaf 70926889590897)) (.fork (leaf 47245819920) (leaf 140204578398331)))) (.fork (.fork (.fork (leaf 4473289) (leaf 61029808201775)) (.fork (leaf 58186665) (leaf 137997098901595))) (.fork (.fork (leaf 54843921) (leaf 106114751766697)) (.fork (leaf 443777786579) (leaf 931005867666333557036501631032))))) :=
  ⟨⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 1129071441495734758279226654792)) (leaf 464449839883)) (.fork (leaf 56154801) (leaf 123709085524113))) (.fork (.fork (leaf 4530727) (leaf 68727597867061)) (.fork (leaf 43488321625) (leaf 139105066262651)))) (.fork (.fork (.fork (leaf 4440573) (leaf 48930482233353)) (.fork (leaf 57662313) (leaf 133606032564323))) (.fork (.fork (leaf 54483429) (leaf 100616656707719)) (.fork (leaf 440421933773) (leaf 871577492225609515379708264480))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4292893) (leaf 472369652513)) (.fork (leaf 56908557) (leaf 131403384741935))) (.fork (.fork (leaf 5014110) (leaf 85216110829595)) (.fork (leaf 50601672770) (leaf 141304224686273)))) (.fork (.fork (.fork (leaf 4506001) (leaf 66526963769369)) (.fork (leaf 58384717) (leaf 138003407855771))) (.fork (.fork (leaf 55220799) (leaf 112711552868493)) (.fork (leaf 454113813233) (leaf 990414902064898750246514917392))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 1109271653573446052925511303232)) (leaf 461496689413)) (.fork (leaf 55974555) (leaf 122608365592731))) (.fork (.fork (leaf 4522453) (leaf 68725718491165)) (.fork (leaf 42682916941) (leaf 139103322218701)))) (.fork (.fork (.fork (leaf 4432411) (leaf 33538661785629)) (.fork (leaf 57465681) (leaf 132506789388457))) (.fork (.fork (leaf 54303183) (leaf 99513654485043)) (.fork (leaf 54628696190) (leaf 822053844696854088489839919116))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 1267728283084220674327277469824)) (leaf 470758843163)) (.fork (leaf 56711925) (leaf 129207986053219))) (.fork (.fork (leaf 4588017) (leaf 72019286728707)) (.fork (leaf 48453926946) (leaf 140204713140347)))) (.fork (.fork (.fork (leaf 4489633) (leaf 65427989127267)) (.fork (leaf 58384669) (leaf 138001260044443))) (.fork (.fork (leaf 55024167) (leaf 106115691372719)) (.fork (leaf 452503003883) (leaf 945862961526514563876414799934))))) :=
  ⟨⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,⟨(endC h 13 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 1193447346517305449837751713954)) (leaf 466060649233)) (.fork (leaf 56335047) (leaf 123709890928845))) (.fork (.fork (leaf 4555181) (leaf 69826438291503)) (.fork (leaf 45099130993) (leaf 139105067229307)))) (.fork (.fork (.fork (leaf 4456905) (leaf 53332555702301)) (.fork (leaf 57990033) (leaf 134705544077493))) (.fork (.fork (leaf 54663675) (leaf 103916265447477)) (.fork (leaf 442166977231) (leaf 911196409186092210184164016176))))) :=
  ⟨⟨⟨⟨⟨(limitC h true),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4374813) (leaf 473980461859)) (.fork (leaf 57088803) (leaf 132505178546321))) (.fork (.fork (leaf 53188935) (leaf 87420906365063)) (.fork (leaf 51944013910) (leaf 141304358904033)))) (.fork (.fork (.fork (leaf 4506083) (leaf 66528440279127)) (.fork (leaf 58384761) (leaf 138004481728683))) (.fork (.fork (leaf 55417431) (leaf 114912723574861)) (.fork (leaf 455724622579) (leaf 1030033818471898054197563752480))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 1079557465668652625655670014100)) (leaf 460154348287)) (.fork (leaf 55827081) (leaf 120407194820635))) (.fork (.fork (leaf 4522421) (leaf 67626341195803)) (.fork (leaf 39729766433) (leaf 138005152948451)))) (.fork (.fork (.fork (leaf 4424105) (leaf 13745036271621)) (.fork (leaf 57432909) (leaf 132506252353741))) (.fork (.fork (leaf 53942691) (leaf 97318389293101)) (.fork (leaf 53823291506) (leaf 762606125262424593148619816980))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 1257824460501553204927940493436)) (leaf 470490374939)) (.fork (leaf 56548065) (leaf 127008827564131))) (.fork (.fork (leaf 4587977) (leaf 70927023808625)) (.fork (leaf 48051224604) (leaf 140204578791547)))) (.fork (.fork (.fork (leaf 4489613) (leaf 62129722466349)) (.fork (leaf 58219437) (leaf 137997233119323))) (.fork (.fork (leaf 54876693) (leaf 106115557138605)) (.fork (leaf 451026428647) (leaf 935920755438411884356153589818))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 1158785629363652716749034913876)) (leaf 464718308107)) (.fork (leaf 56187573) (leaf 123709085556937))) (.fork (.fork (leaf 4538779) (leaf 69825364353055)) (.fork (leaf 44562194537) (leaf 139105067032699)))) (.fork (.fork (.fork (leaf 4456873) (leaf 53328528777241)) (.fork (leaf 57826173) (leaf 134702322065461))) (.fork (.fork (leaf 54516201) (leaf 102814739554331)) (.fork (leaf 441898509007) (leaf 871577492225609516479488393248))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4292989) (leaf 473711993635)) (.fork (leaf 57056031) (leaf 131404458745903))) (.fork (.fork (leaf 5218911) (leaf 85218258313243)) (.fork (leaf 51407077454) (leaf 141304358772929)))) (.fork (.fork (.fork (leaf 4506027) (leaf 66528305913909)) (.fork (leaf 58384737) (leaf 138004481400955))) (.fork (.fork (leaf 55253571) (leaf 113812943986823)) (.fork (leaf 455456154355) (leaf 1000319630567095617528907464724))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 657) (leaf 1129071441200555326253214793800)) (leaf 461765157637)) (.fork (leaf 56007327) (leaf 123708011454609))) (.fork (.fork (leaf 4522491) (leaf 68725987057741)) (.fork (leaf 42951385169) (leaf 139104127590573)))) (.fork (.fork (.fork (leaf 4440547) (leaf 40133852209157)) (.fork (leaf 57629541) (leaf 132507057823917))) (.fork (.fork (leaf 54335955) (leaf 99517413531813)) (.fork (leaf 437334549187) (leaf 822053845287203943693542785036))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 472101184289)) (.fork (leaf 56875785) (leaf 130305886822477))) (.fork (.fork (leaf 4596271) (leaf 85214231765019)) (.fork (leaf 50064736314) (leaf 141303419248833)))) (.fork (.fork (.fork (leaf 4489713) (leaf 66526426865689)) (.fork (leaf 58384693) (leaf 138001394393243))) (.fork (.fork (leaf 55056939) (leaf 109411004637315)) (.fork (leaf 452771472107) (leaf 990405230067978467210733617168))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 1228109365533442170262822191216)) (leaf 466329117457)) (.fork (leaf 56367819) (leaf 124802288115811))) (.fork (.fork (leaf 4571537) (leaf 70926621089889)) (.fork (leaf 46173003905) (leaf 140203907735727)))) (.fork (.fork (.fork (leaf 4465183) (leaf 53332689936415)) (.fork (leaf 58022805) (leaf 134705812644067))) (.fork (.fork (leaf 54696447) (leaf 105015105904687)) (.fork (leaf 443509318355) (leaf 931005867666333555936184696888))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 476799378221)) (.fork (leaf 57236277) (leaf 132505178579145))) (.fork (.fork (leaf 53582199) (leaf 91818818592899)) (.fork (leaf 52615184480) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (leaf 4506097) (leaf 67623924949019)) (.fork (leaf 58384767) (leaf 138004750229731))) (.fork (.fork (leaf 55450203) (leaf 117111747322053)) (.fork (leaf 457066963705) (leaf 1049843277505555235159850156072))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(endC h 62 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 1049843277800734667185862017064)) (leaf 457201197817)) (.fork (leaf 55777923) (leaf 118210990497927))) (.fork (.fork (leaf 4522389) (leaf 67624059232283)) (.fork (leaf 58399683) (leaf 138005018271867)))) (.fork (.fork (.fork (leaf 4391281) (leaf 476933612333)) (.fork (leaf 57252663) (leaf 132505178595473))) (.fork (.fork (leaf 53746059) (leaf 95119231787051)) (.fork (leaf 52883652708) (leaf 703197093815532109814848192524))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 1228113899115946189564484649072)) (leaf 467537224469)) (.fork (leaf 56498907) (leaf 125907840344261))) (.fork (.fork (leaf 4571561) (leaf 70926889590881)) (.fork (leaf 46843117578) (leaf 140204577906811)))) (.fork (.fork (.fork (leaf 4473257) (leaf 56628540203047)) (.fork (leaf 58039191) (leaf 137997098901563))) (.fork (.fork (leaf 54712833) (leaf 106113677910161)) (.fork (leaf 443643552467) (leaf 931005867666333557035696324664)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 1129071441495703231432567619656)) (leaf 463107498759)) (.fork (leaf 56138415) (leaf 123708011454623))) (.fork (.fork (leaf 4522497) (leaf 68726792233005)) (.fork (leaf 43219853397) (leaf 139104664461493)))) (.fork (.fork (.fork (leaf 4440549) (leaf 42334217674757)) (.fork (leaf 57645927) (leaf 132507191861423))) (.fork (.fork (leaf 54352341) (leaf 99517815234611)) (.fork (leaf 437468783299) (leaf 841863304062557166928214392852))))) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 472235418401)) (.fork (leaf 56892171) (leaf 130307497500845))) (.fork (.fork (leaf 4972718) (leaf 85216110813211)) (.fork (leaf 50467438656) (leaf 141304224555201)))) (.fork (.fork (.fork (leaf 4497955) (leaf 66526426882073)) (.fork (leaf 58384695) (leaf 138001528610971))) (.fork (.fork (leaf 55073325) (leaf 109412615250051)) (.fork (leaf 453979579121) (leaf 990414902064831194602836918288))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 1109252612881106658073752371264)) (leaf 460288582399)) (.fork (leaf 55958169) (leaf 120409073868827))) (.fork (.fork (leaf 4522433) (leaf 68723570810925)) (.fork (leaf 40669405231) (leaf 139100905971885)))) (.fork (.fork (.fork (leaf 4424177) (leaf 29138736029701)) (.fork (leaf 57449295) (leaf 132506789159081))) (.fork (.fork (leaf 53959077) (leaf 97318390276241)) (.fork (leaf 54494462076) (leaf 767577834835439091427274276902))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 1267728283084220674326203465856)) (leaf 470624609051)) (.fork (leaf 56695539) (leaf 128108474212521))) (.fork (.fork (leaf 4588005) (leaf 72018749857795)) (.fork (leaf 48185458718) (leaf 140204578857083)))) (.fork (.fork (.fork (leaf 4489617) (leaf 62129856897071)) (.fork (leaf 58383297) (leaf 137997233135739))) (.fork (.fork (leaf 54893079) (leaf 106115691307167)) (.fork (leaf 452368769771) (leaf 940910596906454227163330347068)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 1188490447982663666200514658400)) (leaf 464852542219)) (.fork (leaf 56318661) (leaf 123709622493385))) (.fork (.fork (leaf 4555177) (leaf 69825498701903)) (.fork (leaf 44964896879) (leaf 139105067163771)))) (.fork (.fork (.fork (leaf 4456897) (leaf 53331750412365)) (.fork (leaf 57842559) (leaf 134702591025205))) (.fork (.fork (leaf 54532587) (leaf 102815008776219)) (.fork (leaf 442032743119) (leaf 911196408632676376074215096368))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 473846227747)) (.fork (leaf 57072417) (leaf 132503030833321))) (.fork (.fork (leaf 53002939) (leaf 85218258542619)) (.fork (leaf 51809779796) (leaf 141304358904001)))) (.fork (.fork (.fork (leaf 4506029) (leaf 66528440279095)) (.fork (leaf 58384753) (leaf 138004481663099))) (.fork (.fork (leaf 55401045) (leaf 114909770817677)) (.fork (leaf 455590388467) (leaf 1015176725534081272640691126410)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 585) (leaf 1059748007188411278803332268172)) (leaf 460020114175)) (.fork (leaf 55810695) (leaf 120406925860891))) (.fork (.fork (leaf 4522401) (leaf 67626206978075)) (.fork (leaf 39192829977) (leaf 138005018599603)))) (.fork (.fork (.fork (leaf 4407723) (leaf 478410187567)) (.fork (leaf 57285435) (leaf 132506252353737))) (.fork (.fork (leaf 53926305) (leaf 96218610196615)) (.fork (leaf 53689057392) (leaf 757673105447744466510940487698))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 1252872095844639916863203786938)) (leaf 467805692693)) (.fork (leaf 56531679) (leaf 125908377247941))) (.fork (.fork (leaf 4571565) (leaf 70927023808609)) (.fork (leaf 47380054034) (leaf 140204578660475)))) (.fork (.fork (.fork (leaf 4473317) (leaf 62125695688749)) (.fork (leaf 58203051) (leaf 137997233119291))) (.fork (.fork (leaf 54860307) (leaf 106115288703145)) (.fork (leaf 450892194535) (leaf 931005867666333557036501762104)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 1129071441495734758279360872520)) (leaf 464584073995)) (.fork (leaf 56171187) (leaf 123709085556881))) (.fork (.fork (leaf 4538769) (leaf 69823216607263)) (.fork (leaf 44025258081) (leaf 139105066770555)))) (.fork (.fork (.fork (leaf 4456849) (leaf 51132995575837)) (.fork (leaf 57809787) (leaf 133606435217507))) (.fork (.fork (leaf 54499815) (leaf 101717107974313)) (.fork (leaf 440556167885) (leaf 871577492225609516479219892256))))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 473577759523)) (.fork (leaf 56924943) (leaf 131403384971311))) (.fork (.fork (leaf 5218508) (leaf 85218258296859)) (.fork (leaf 51004375112) (leaf 141304224686305)))) (.fork (.fork (.fork (leaf 4506025) (leaf 66528037642343)) (.fork (leaf 58384725) (leaf 138003542139035))) (.fork (.fork (leaf 55237185) (leaf 112713163448397)) (.fork (leaf 454248047345) (leaf 990414902064898750246649135120))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 1109271653573455062324326301760)) (leaf 461630923525)) (.fork (leaf 55990941) (leaf 123705863954577))) (.fork (.fork (leaf 4522465) (leaf 68725718556749)) (.fork (leaf 42686259806) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 4440493) (leaf 37933755179011)) (.fork (leaf 57613155) (leaf 132507057627309))) (.fork (.fork (leaf 54319569) (leaf 99513654550581)) (.fork (leaf 435857973953) (leaf 822053845287203942044074016780))))) (.fork (.fork (.fork (.fork (leaf 4276533) (leaf 470893077275)) (.fork (leaf 56728311) (leaf 130303738617901))) (.fork (.fork (leaf 4588029) (leaf 80823165411331)) (.fork (leaf 49796268086) (leaf 141302345244833)))) (.fork (.fork (.fork (leaf 4489645) (leaf 66524279119897)) (.fork (leaf 58384685) (leaf 138001260109979))) (.fork (.fork (leaf 55040553) (leaf 107211444477955)) (.fork (leaf 452637237995) (leaf 980510172086854270676569718796)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 1198399711211152762293703704676)) (leaf 466194883345)) (.fork (leaf 56351433) (leaf 124801751244899))) (.fork (.fork (leaf 4563499) (leaf 69827109511271)) (.fork (leaf 45636067449) (leaf 140200686117023)))) (.fork (.fork (.fork (leaf 4456945) (leaf 53332555767885)) (.fork (leaf 58006419) (leaf 134705544192197))) (.fork (.fork (leaf 54680061) (leaf 105014166282395)) (.fork (leaf 443375084243) (leaf 931005867408065628105368862776))))) (.fork (.fork (.fork (.fork (leaf 4374835) (leaf 476665144109)) (.fork (leaf 57105189) (leaf 132505178579089))) (.fork (.fork (leaf 53565813) (leaf 89619258433539)) (.fork (leaf 52212482138) (leaf 141304358985967)))) (.fork (.fork (.fork (leaf 4506085) (leaf 67623924883483)) (.fork (leaf 58384765) (leaf 138004616012003))) (.fork (.fork (leaf 55433817) (leaf 114912724066449)) (.fork (leaf 455858856691) (leaf 1049828770395719859609753681960))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 1054795642494563965795006758954)) (leaf 457335431929)) (.fork (leaf 55794309) (leaf 119311441764553))) (.fork (.fork (leaf 4522395) (leaf 67626072629275)) (.fork (leaf 38118957065) (leaf 138005018534011)))) (.fork (.fork (.fork (leaf 4399639) (leaf 478275953455)) (.fork (leaf 57269049) (leaf 132506252353681))) (.fork (.fork (leaf 53762445) (leaf 96216999387271)) (.fork (leaf 53286355050) (leaf 742796666782183246296282071052))))) (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 1228113899115955198964373258352)) (leaf 467671458581)) (.fork (leaf 56515293) (leaf 125908377215173))) (.fork (.fork (leaf 4571563) (leaf 70926889590897)) (.fork (leaf 47245819920) (leaf 140204578398331)))) (.fork (.fork (.fork (leaf 4473289) (leaf 61029808201775)) (.fork (leaf 58186665) (leaf 137997098901595))) (.fork (.fork (leaf 54843921) (leaf 106114751766697)) (.fork (leaf 443777786579) (leaf 931005867666333557036501631032)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 1129071441495734758279226654792)) (leaf 464449839883)) (.fork (leaf 56154801) (leaf 123709085524113))) (.fork (.fork (leaf 4530727) (leaf 68727597867061)) (.fork (leaf 43488321625) (leaf 139105066262651)))) (.fork (.fork (.fork (leaf 4440573) (leaf 48930482233353)) (.fork (leaf 57662313) (leaf 133606032564323))) (.fork (.fork (leaf 54483429) (leaf 100616656707719)) (.fork (leaf 440421933773) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (.fork (leaf 4292893) (leaf 472369652513)) (.fork (leaf 56908557) (leaf 131403384741935))) (.fork (.fork (leaf 5014110) (leaf 85216110829595)) (.fork (leaf 50601672770) (leaf 141304224686273)))) (.fork (.fork (.fork (leaf 4506001) (leaf 66526963769369)) (.fork (leaf 58384717) (leaf 138003407855771))) (.fork (.fork (leaf 55220799) (leaf 112711552868493)) (.fork (leaf 454113813233) (leaf 990414902064898750246514917392))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 1109271653573446052925511303232)) (leaf 461496689413)) (.fork (leaf 55974555) (leaf 122608365592731))) (.fork (.fork (leaf 4522453) (leaf 68725718491165)) (.fork (leaf 42682916941) (leaf 139103322218701)))) (.fork (.fork (.fork (leaf 4432411) (leaf 33538661785629)) (.fork (leaf 57465681) (leaf 132506789388457))) (.fork (.fork (leaf 54303183) (leaf 99513654485043)) (.fork (leaf 54628696190) (leaf 822053844696854088489839919116))))) (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 1267728283084220674327277469824)) (leaf 470758843163)) (.fork (leaf 56711925) (leaf 129207986053219))) (.fork (.fork (leaf 4588017) (leaf 72019286728707)) (.fork (leaf 48453926946) (leaf 140204713140347)))) (.fork (.fork (.fork (leaf 4489633) (leaf 65427989127267)) (.fork (leaf 58384669) (leaf 138001260044443))) (.fork (.fork (leaf 55024167) (leaf 106115691372719)) (.fork (leaf 452503003883) (leaf 945862961526514563876414799934)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 1193447346517305449837751713954)) (leaf 466060649233)) (.fork (leaf 56335047) (leaf 123709890928845))) (.fork (.fork (leaf 4555181) (leaf 69826438291503)) (.fork (leaf 45099130993) (leaf 139105067229307)))) (.fork (.fork (.fork (leaf 4456905) (leaf 53332555702301)) (.fork (leaf 57990033) (leaf 134705544077493))) (.fork (.fork (leaf 54663675) (leaf 103916265447477)) (.fork (leaf 442166977231) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (.fork (leaf 4374813) (leaf 473980461859)) (.fork (leaf 57088803) (leaf 132505178546321))) (.fork (.fork (leaf 53188935) (leaf 87420906365063)) (.fork (leaf 51944013910) (leaf 141304358904033)))) (.fork (.fork (.fork (leaf 4506083) (leaf 66528440279127)) (.fork (leaf 58384761) (leaf 138004481728683))) (.fork (.fork (leaf 55417431) (leaf 114912723574861)) (.fork (leaf 455724622579) (leaf 1030033818471898054197563752480)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 1079557465668652625655670014100)) (leaf 460154348287)) (.fork (leaf 55827081) (leaf 120407194820635))) (.fork (.fork (leaf 4522421) (leaf 67626341195803)) (.fork (leaf 39729766433) (leaf 138005152948451)))) (.fork (.fork (.fork (leaf 4424105) (leaf 13745036271621)) (.fork (leaf 57432909) (leaf 132506252353741))) (.fork (.fork (leaf 53942691) (leaf 97318389293101)) (.fork (leaf 53823291506) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 1257824460501553204927940493436)) (leaf 470490374939)) (.fork (leaf 56548065) (leaf 127008827564131))) (.fork (.fork (leaf 4587977) (leaf 70927023808625)) (.fork (leaf 48051224604) (leaf 140204578791547)))) (.fork (.fork (.fork (leaf 4489613) (leaf 62129722466349)) (.fork (leaf 58219437) (leaf 137997233119323))) (.fork (.fork (leaf 54876693) (leaf 106115557138605)) (.fork (leaf 451026428647) (leaf 935920755438411884356153589818)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 1158785629363652716749034913876)) (leaf 464718308107)) (.fork (leaf 56187573) (leaf 123709085556937))) (.fork (.fork (leaf 4538779) (leaf 69825364353055)) (.fork (leaf 44562194537) (leaf 139105067032699)))) (.fork (.fork (.fork (leaf 4456873) (leaf 53328528777241)) (.fork (leaf 57826173) (leaf 134702322065461))) (.fork (.fork (leaf 54516201) (leaf 102814739554331)) (.fork (leaf 441898509007) (leaf 871577492225609516479488393248))))) (.fork (.fork (.fork (.fork (leaf 4292989) (leaf 473711993635)) (.fork (leaf 57056031) (leaf 131404458745903))) (.fork (.fork (leaf 5218911) (leaf 85218258313243)) (.fork (leaf 51407077454) (leaf 141304358772929)))) (.fork (.fork (.fork (leaf 4506027) (leaf 66528305913909)) (.fork (leaf 58384737) (leaf 138004481400955))) (.fork (.fork (leaf 55253571) (leaf 113812943986823)) (.fork (leaf 455456154355) (leaf 1000319630567095617528907464724))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 657) (leaf 1129071441200555326253214793800)) (leaf 461765157637)) (.fork (leaf 56007327) (leaf 123708011454609))) (.fork (.fork (leaf 4522491) (leaf 68725987057741)) (.fork (leaf 42951385169) (leaf 139104127590573)))) (.fork (.fork (.fork (leaf 4440547) (leaf 40133852209157)) (.fork (leaf 57629541) (leaf 132507057823917))) (.fork (.fork (leaf 54335955) (leaf 99517413531813)) (.fork (leaf 437334549187) (leaf 822053845287203943693542785036))))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 472101184289)) (.fork (leaf 56875785) (leaf 130305886822477))) (.fork (.fork (leaf 4596271) (leaf 85214231765019)) (.fork (leaf 50064736314) (leaf 141303419248833)))) (.fork (.fork (.fork (leaf 4489713) (leaf 66526426865689)) (.fork (leaf 58384693) (leaf 138001394393243))) (.fork (.fork (leaf 55056939) (leaf 109411004637315)) (.fork (leaf 452771472107) (leaf 990405230067978467210733617168)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 1228109365533442170262822191216)) (leaf 466329117457)) (.fork (leaf 56367819) (leaf 124802288115811))) (.fork (.fork (leaf 4571537) (leaf 70926621089889)) (.fork (leaf 46173003905) (leaf 140203907735727)))) (.fork (.fork (.fork (leaf 4465183) (leaf 53332689936415)) (.fork (leaf 58022805) (leaf 134705812644067))) (.fork (.fork (leaf 54696447) (leaf 105015105904687)) (.fork (leaf 443509318355) (leaf 931005867666333555936184696888))))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 476799378221)) (.fork (leaf 57236277) (leaf 132505178579145))) (.fork (.fork (leaf 53582199) (leaf 91818818592899)) (.fork (leaf 52615184480) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (leaf 4506097) (leaf 67623924949019)) (.fork (leaf 58384767) (leaf 138004750229731))) (.fork (.fork (leaf 55450203) (leaf 117111747322053)) (.fork (leaf 457066963705) (leaf 1049843277505555235159850156072))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x54c21b81c30732111221bc1bf003609b418f8017033a08a4116814f028a10fc0e083530882071c0a88237045605740a1813b043a08540de8397039208fc1228169039605ec14e83dd04de09c421a443f837e0c7c112843f043a071c10a8383037910c600d8181063e059c0b081590476057c0e3824107360722220c1bf0036060418f816702c20d4c0e3823b0472054c0af822d02ca09040a28169027a05ec10f844088670c7421984310386057c115843702a110e6001824f037e0c7400d82ed059e06cc18f818306ce0d8c21981cb0862070c122815f045210dc0a78151087208ac0e38143046e04ec21d815d043a058c11f812b042a0724092811d041a04540868105040207ec0da81f3088e06c405482e305ca02bc0508400889306fc18e801b05da06040d9831f02ce05841d483a7074a071c0e1823b02a608b40a2813d043e11240fd8105021a045408e81250256085c10e81bd02760d9c1b18143086208ac0af843702a1112600182cf030603f40f981b105c60b9c1728401013201d404e8093012e02242244443800606fc18e82bd055a0aa41768247059e0aac0d981ab030606840d280b908860a041b282d706c20ae4218815f02b210dc0a98151085a051422783a7074a070c0de822b028604ec10e82150246046c089810b020607e407d81f101ea06c407782e305ce0b94073840101be026403a80d7013a024c0678097011207841fc80c9073a075420480bf05c207440e681a2889f06fc18e82bd00360bb40d981ab063e072c122844f06560d4c0e181c70456050c09d821d08a20e5c18381c9035208fc0ec815d03c208dc067814f01ae08a406f814101ce04e4077821b01ea04a407d812303f2046c081811302151146001824f057a0ab4154826d05da091c1678019055606cc0d58249002e060c0ce81a1034a02e40de844b042a0e241c783910246046c10581130216040c0ff81f9036a03ec0f880f5036203bc17182e501ce100406f8099014201d406b809d015e024c0678097015202240f083f9083a032419181d5037202fc13b826f03a20f1c0e68025034600ac17080290816067c1ef444f837e0c740e08225043a113422583990736070c21d822b0285113618e83790706070c21d822b0285112e001824f057a0ab415482ed048e0b3c00c82ab036606ac00b8183033a06840d280b9037a0854091811b0226042c08181ff03f206d407d81f101ea06c407782e305ce0b94073840101be026403a80d7013a024c0678095012e022404881e107f203240ea80bf03a207340d182e10576102c1fa819f067610aa221c1bf063a006c176818103660c7c21e80fb03f2040c08581130236048c094821b0272050422181c707520e6c1c1835506a610e40e181c102a2055c0ae816308960724120815f02b210dc0a98367045a06f40a28215044a0872225c26d04920da4144829303960f1c0b7824288870c7400d826d030209240b381610476054c22181c307320e9c19581c10446050c0a4814f046e05740b1844506d20a2414981cb078e05bc12144458036060421981c906ce0904217815f085a0512221c003049e06fc15e801b05da0b3c0d981ab030608b41148145029e04f411b821f02ba058c21f81c10886057c11c81510456050c09d821d02560854092811d041a04540868105040207ec0da80fd03e606c417182e705ca100404c80a100ea02740578093012e02a40448445088e072411f82450892072c1b381bd06120c1c0d781a903da076407781e101ce033c06f80d688930af415682a9048e0aac0d581a1034a02e41d183a5035e0fe40f6839d01de102407382e101be068c06b81cd019e07440f080bf01920752223c24d059e09241cb83ab071e0e440de841d050a0d9c19181cb0372090c13b826f02ea0f42222c26d04920da4144829306c60f1c0de816f074a090c0e54443803609b40c0824902ca09040b4817b02de11041448293078d1106001824f04da0bb416781b3002e060c0ce843103920a741b38397071e0e440de8217024a04741068115021a041410081fb036a07cc0d882e305ca100405080af0152107419181b904ee09bc1ee443f837e0af400d82ed030206cc0d58225044608740a1812b042a08ac0928151023a08e408a815f021a05941208105048a07ec07e843f035e07b407780e701be035c06781e103b206a418381bd06ce0d8c218443f872a0e8c0e48369039510f615e81ab01ea07ac07781af01ce0b6406f81a901ae076406781e08877000c0df82bd05da0c9c16781b30306070420d8223009e086c02f812900ae048c08d81130216040c0fc81f103620b8c1728400887306fc18e82ed03660e041aa8353035e070c0e081eb045603ec0a181f90446040c10d810b0252044c091811a886f006c18f823902ae071c0ae83a90736072c0e48245047d10d6001824f037e0bb416781b3030604ec111821d038204ac0928211023a08340dd811503720434082820103f606d40f9830106060c8c0d8841105c60b940538401015e0282219c01b063e0e641d38355065607240e581c703820914111823f028605740a48237029d10c600d818102ca090412281c90756072a217c1bf05da06cc1bc8377065606f40d781c103d6089407d821d03f2085408181230216046c089442d863a0c7c0a5822d02a2070c11c8355038d) (q (ReplayFast.packedGroup 6 0x40c100810b036a044c08d820d0246084409482150436087409d8143086608ac14e81510472057c0b2816902f610f41ee81bb032609bc18081b906461074208805100be016a217c003057a0ab41548247059e0aac0d581830342069405c844701f607c40f581b101da0b8c17280e50802037404c807501aa027404980cd012a025c04481df07f2031c06180bf03a207340d182bb05c210241f782e905e602c405a818d0165112e00182bd055a0aa41768247059e0aac0d981ab030606840d280b90176073c05e80c10886069c157844704ee112c0f580ed01ca037406a80cd03be031c0eb80c3035202fc0e881cd03460b2415d842f03f207c40d882e505c2100404c8075013a024c04a808907de102417982e9016a02c40c680b2885f000c12782cf0306040c100810b036a044c106842f037202a40288323015e017c050805b07fe0b1417880b1081e02cc17e80b50319112e001824f05da0b3c0d9818301f607cc0fc81b10206080417182e5021606d420081130142083405780a9085d1126001824f037e006c17682cf030206cc0c181c90482057c11c81510456050c09d821d025611240928445023a03ec08a81f9021a040c1008105021606d40fd811303e6046c10681b102460b8c17281290802086c0508139015e05040548229029e08c411b815d047e09140b481cb02f60a742258277085e10d41a78271038a0a9c22044498006093c17682cf003206cc00b8183033a110c0d382b5088e03e40fb8101021204440de82150246046c10581130216040c0ff81f9036a07c40d882e305ce0b942008061014201d403880af012601ac05480a70112023c0488449084a10bc1b8834f081a067c2154445857a0ab415482ab035606840d280b90176073c05e80c10886069c15882af06120c1c0d781a903d6075c07681df01ca033406e80d48893001c18e800504da00640c2831f002e067422181a7056a0ac42238449084a0a741b882d907ce1034204801d033e061c011842b07f6008419d843f07bd111e15e82ad05520aac0d581a1034a02e405d81cf017a030406281dd0196034c06d80e301d6110c0d382b1055e03cc0f480ed035e039416c80dd035203540eb80cd03bd1126001824f000e09b417682cf003206cc1288249002e060c0ce8443034e092c07c81f103ee06c408081ff05c60b9c1728109036a100408880a100ea082c0578093015202240478091084a0dc42068409033e061c21583e5069e00bc01c8033078209540dc835b06461072221c003049e06fc18e8013057a0ab4154801b04da0bb412382cf003200541558181036606ac18f8017030606740d081a5017202ec0e780bd03a6031c0ef80cd01aa037407280ed01e603e40fb81010212044422182b3056e1124223843102a611140e1822d028a10dc07a81eb01de06bc073836f072a0e041b8830906d6037c0e481c7037a035c12080cf02be078411c80c902a2075411580bf0286074409d843b039a08740d182150592048c08d820b02260814085810303fe07e40da81f103620b942008061014201d403880af012601bc03680a9014e0224048840d033e10ac0cd834f0676101420f843f05e6066405a842f07be0084011801d003e0f9c14e829507d60a5c0db835101620634059442f859e0d5c13b841d064606e2220c01b04da005c0ce824502d2072c0bd829d07c110de0df82ed036603ec0fc81030216044c08d81230252086c09c81410452053c21b8397037a085410e813b044a050c0e0822b0882054221bc003049e06fc00d826d05da0b3c0c081b3063e005c0c1819d039210dc12081c702be08e411b815104620574115823f028609140b4813b0876072c0bd821d053a04ac092811d041a04540868105040207ec0da81f303620b8c1728401014202bc054844b06ae09dc21a81b904e20c8c1f0841d054e0d3c0e2444b84da005c0ce843d07ba09bc21a444587320de41bb84450262112a223c31d0036060418f816702c20e4c1b4828905260a4422381cb038609141aa842f02ca071c0a2815f0476054c2164449874611240f581ae888f000c12781bf057a0ab4154801b04da0bb412382cf00320aac0d981ab063e005c0c1819d0342069405c81cb048a05940af815902a610b40a2842f086e071c11c81510456050c09d843b043a10e407a81eb01de06bc073836f06e20c2406f81bd01ae0854067812303c2046c10580c90226075408580bf020607fc0e881f9036a07340f881a303620b241728401014201d405780930152029c0448091081a067c215834f067610fc1ef802f007200dc1f4828d03720d6c191841c887f000c127800d0306064c1378413064606e221cc1bf05da06cc07d81f90206042c089811b024604a410d8139087205040a78228886f06fc1c0838306a6112c0e08225043910e6126800b049208dc11c815d02a2058c1158243028605d40bd843d086a0644137828d07a110f61368017033a09ec13883dc888706fc18e82bd00360bb40d981ab063e110c165827f087a03ec0fc81030216044c08d81230252086c09c8141089210e421b8369039609140b2815f02b2054c2168145085e070c21f81c106a6071c11c81510456050c09d821d0256085409281bd023a0c241838115035e06a408681d9020a07840fd80cf01fa035c0f680df01de039a21bc31d0862) (ReplayFast.packedGroup 4 0x6c13682ed059e00640d98185063e005c0c1819d0886069c15a824b088e03e40fb810102120444218839306d20a4c148828b039609140b2815f02b2054c2168145088a06f4224832b06a6070c0e3823902a208ac0a1813b043a0854091811b0416044c085810303fe07e40da81f103620b8c17382e5085e10041b882d900c2028403a8071015e024c03580a7011202442068409033e061c21583e907f600dc19d8039087e00bc1ef4449837e070422482250439111618e831f06f20e0c22281c30872071a224c003057a0bb419382cf0366060c22181a7056a111c0de82150246046c089810b020607e40f881b105c60b9c172842f08020e041bb80570836017c0274431800606fc15e82ed064e0b3c0d981830886069c15a84470862054c22481c108960514112821d089a06f410a81230236044c085810303f207c40d882e305ce0b94200805700be013c217838106ee106a217c443034e0ac421781ae889b006c0c0831f088e0e5c1c1844d0392071c0a8824102be08e2225c31d00360604216822d02be070c120839903911126001824f037e0c7413682ed059e00340d9831f002e060c0ce8443034e0ad4158832b06a6070c0e3822d028a04f410f8449072e0e541c4838f072206f40d78217024a047408a810d020a07ec225842f03f2))) (q (ReplayFast.packedGroup 3 0x5a40e4817d02f605ac149829105160fa41e0819f0546094c0e283dd06720d3c13c842f036207cc0f580ed03ca03940d680dd05a603541ff80cd00c2077c03880c700de030c21080bf067607440e681a2885f000c00381bf063a006c17682cf003206040d98251063e09240c1816702c2110c0d382b5049610c41d483a7074a0eac0e381c3037a08ec22381f90206042c089811b0246085410e813b028608ac0a882330472057c0b2824102d207240be816b05260a4414583e90782067c1518187038a0ce417382e50802102c03a80930111111e223843107460e940f8842f05ce06c2218c003049e001c0df831d000a) (q (ReplayFast.packedGroup 2 0x6840d281670172058405d81cf017a030406281dd0196034c06d80e30886069c15a824b056210c41d483a3074e0e941d581c7035e070c0de823b02a608b40a2813d0892087c10b8125023a0454086810503f6111c0fc81030402042c0da81130236048c10a821d0276050c1158151046608e40af81650482) (ReplayFast.packedGroup 1 0x1824f037e0c7415e82ad0552006c13682ed048e0b3c00c82ab030206cc0d58251063e092400b8183033a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x80001090000000000202200180004880a000199000020050020a1140a000228 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80001090000000000202200180004880a000199000020050020a1140a000228 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0x69c0ea80bf03a207340d182bb05c210241f782e905e602c405a818d016510fe15e800305560ab400d831f05da091c0c181b3037a0c7415482cf035606940c081a1017202ec0e780bd085a05a4122816f02da05ac0e583a307520e9c1d581c703860724120815f047205441158143027604cc10b8125023a0454086810503f610f40d381d3018e077c06680d501ba039407680f3087e04c410a81230236044c085810303f203ec0f880f5036203bc17182e705ca039c20080df00ea026406b8093013a033c044809703c20fe4064839d03aa102405f82e103a207340d1443f857a000c15582ad05da091c0c18249036609b415482cf035606940d080b9027210bc111814102ba0704114823108760a0413e827f05660f1c1ab8277087e110407a80ef01ce037c06b80cf03c203240ec81d5035202fc0e881cd03460b24221841d088a07e40f881b105ce0b941ce82e10802102403a80930111111612781030402042c0da8113064608340dc4443857a000c0c182cf00a20194054805f00e202bc02b806d014610041ff82db058a02c420180b3080a063417980b48883000c17681830366093c16780fb03e607e40d8810304020b8c172810b036a10040898057041a017c0dc80510646107221fc251065a0d3c1e18265038910ee17681b3085a06bc0f580fb03f2040c21d8113021510f6128824904b6092c12b83c0885b0a4c144828f052210b221dc2bd00060aac156801b063e0bb41238183036606f418e82a9059e06ac0d28181034202e421b8169048a05ec21c81cb07460ea41d383ab035e071c0e181c90482057c11c81510456050c09d8133042e049408e8115021a04140fd80fd03e607b40d880ef05c60b9c17280e70802037c03a809901ae024c04e80cf0112025c0f083f901920e740ea8409017e0b840e881cd034510e6139826d002e0674152829d07c110de001824d04e60c7c1768183049206cc0de824f063a09b41678017033a059411f815f03920e6c1cc81c7038608e40a8822b028604ec11181330382085c1c78391024a04741068115021a041410081fb036a07cc0d882e305ca100402b805f00a2107419181b904ba09dc1e8802702ea00ac2198029053a0f7221ac2bd035603d40f580ef035e039c16c80df0352035c0ec80cf03c110be0ab8151085d10ce11f81630392090c1d581ca8863000c0c182cf01f607c40f581b1035e0b8c17382e506e210342008089012601d2217c31f063a04e40a0842f03860d5419581c7038208dc111814f0292050a217c31f045608a40a1814f044608dc0e08353038d10b6139826d002e06741c982a107be0fa40178039006d) (q (ReplayFast.packedGroup 4 0x70405f80e5042e0e3c1c881d101da04940e6843b023a068c140827d04fe04541648443078e043420e82770889111e15e800304e60c9c18f82ed030606cc00c81bd049e0c7413682cf002e06ac0ce842d01f603d407780e701be035c06781e10192111c1ca838107460ddc16b82d903920f9c11f801d02ba008c217802102620854091811b0226042c22081df019a035406e80e501da03cc21880f903e2067c0fb81b107be04040ff82e305ca0d5c13b8109036a1004088805700ea082c02f8093037201440278091083610ac191834f0839110615582ad055206940d080b90176073c05e80c1018e075c0e981a9055e069a223c44703e206c417182e50881111e15e82ab055a0aa40d581a5034202e405d81cf017a030406281dd0196034c06d80e301d603cc0f480ed035e039415880dd034e03540e980cd03be031a220c2bd00060aac1568273048e060c004801905520b3c0d581a5034202e405d81cf017a030406281dd0196034c06d80e301d6100403a8099012602740448097012a0fe422080ed01ca037406a80cd03be031c06181d3017e069c0e882b104b6095c21e81cd035e00ec0d181e900860aec0f8803f03620b9c170840b07ea067c0c783d28883000c15582ad048e060c15481a5034202e407981eb03e206bc0d882b105ce) (ReplayFast.packedGroup 3 0x2fc0e881cd03460cec179841f016a0d44058818d016510ee15e82ab055a0bb40d981bd055206ac0d281a1017202ec0e780bd087e0d9421c802f007200cc21e81a703a6031c0ef80cd01aa037407280ed035e07ac07d81f90206042c089811b02460854098842f0876057221fc2bd05560ab418f82ed048e09240d981bd063a09b415482cf035606940d080b90176073c05e842d087e05940af844703f2040c08581130236048c10a8131085e057421b8433047e03d40b7816b039203bc21e839507360e6407381a7038e070c06f81d30472035c0638151019e077c11581e1019a050c06480d50276088c0ea80dd0266))) (q (ReplayFast.packedGroup 2 0x3b407980f903ee0404084843b072a0e041b783a306ee0dac0e4823f02ba10bc09882150246046c08982050216040c0ff81f9036a03ec0f8843101ea10d40d880ef052a0b8c17280e707d6100406f829700ae018403a80d7036e017c0388093019e013c037806d0122078420d842b0192066c1a781d5080a) (q (ReplayFast.packedGroup 1 0x6ac0ce81a5034202e405d81cf017a10b421f82a505360a741b28439005e00840bd8039004605a4019801f087a069c0e980c703be033406a80dd01ca) (ReplayFast.packedGroup 0 0x15e800305560ab419382ed048e00540c181b3037a093c15482cf002e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x80001090400000000202200180004880a00019a040020050020a1140a000228 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80001090400000000202200180004880a00019a040020050020a1140a000228 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0xc74218843702be10b40a8822b0872070c1cc81c8886f006c1b38181086209040b281c9048a0eac0e5443384a2093414282ad00360c7c17681b305060604218843b06a6071c21983ab039209040af823902a208ac0a1813b026604b4093811f022e043c08381fd086e01d404c8093013a022404b83f9088207ec082810d022a10d41968331079a05cc0b4842e88830af415582ad0572091c15a82a9035606940d381a1017210f421d81af01fa07cc0f681b101de0b9c172839d01ce102406f82e101ae068c06781cd03c2074406481d5017d10d6126828504e6092408e820f024a04ac0988139028208a40a78231046e057411f816902e605ec0ba843506ae0d6c1e881b8886f0af400182ab055a0ae413982ed048e060c15a81b3049e09b415482cf002e06ac0ce81a5034e068405c843d087606bc1ff8401086e0b1417882e504f202c40d880b303e607d40c681fb03da02d4082820301de0cc408681b501ce045419080df023a035c09280cf0256078409880c9027207540a080bf045207440a78231039a08dc0d1815d047e05a40bd83dd07c20d5c14f841d038a014419d805f00b6103a219c2bd00060aac156801b057209cc176824703060ad40d9824f06ce09b415482cf002e06ac0ce81a5034e068405c843d086210ec0d781cb048a05940af823902a208ac0a1813b026604b4093811f022e043c08381fd08660504114814f046208dc0ae823f02c607241218391071e05cc0bd843507fe100421b82f105ca09e40d883dd07c207cc0fa8277053e07ec0f681c50406110407781b5083a039c02880df00be035c02d80cf081e078419d80c9034607540e680bf03a110d612882bd0556093414282ad057209cc176824700120ad40d98019050609b415482cf002e06ac0ce81a5034e068405c843d087606bc02b8061013210d402f8071013a0f2c1e6805100de025c04a818f04ce10741fc81c50842067c1ef8277088207ec07e81f303da06c4077843f01ce068c06f81cd01ae074406780bf03c203240ea4441849e0414101810d036a0454191820f037110fe001824703060b8415d83f488670af400182ab049a0a1415682b904e60bb4123818304920ad40d98019049e09b415482cf002e06ac0ce81a5034e068405c843d01f607e4081810b0226046c0918129025e10ec0d78139026204ac092811d022a0434082820103f606d407e81f303da06c407782e705ca039c20080df00ae01d404c80d700be024c04e80cf00a20224047809703c210941fc80c907220e3c0ea841d086602fc191827703a20f440e68027034600ac17080290816067c1ef443b8006006c139831f05da060c0d9801906ce0c7413682cf002e067421e80fb03f2040c08581130236048c094812f08620e541b8838106de0e8c1bb81c9038e072c0e1843b048a053c217822902f6050409c8221026207040958125023a0454086810503f607cc0d882e305ca100403a809301220224206819f08560f7c1a7835704ee10ca218c289052210c221ec2bd05560ab415c82b505520adc0d581a5034e068405c80bb039e02f40e980c703be033406a80dd01ca03b407a81eb01de06bc07382d901be06a406b81d9019e078221dc01b063e0d9c1c083a3038e072c11b8245047e057221cc01b063e0d9c18e81490456053c0e183a706aa072c0e38245046e08fc0ae442d80360c7c1b38239085a071c12283a9039510de15e800305560ab40c182b505520b3c0d581a5034e068405c80bb039e02f40e980c703be033406a80dd01ca0ffc20082d305ca06b40d881e703ea07b221ac2bd00060aac15682ed048e060c15a81b3049e0aa416781ab034a069c0d080b900ae026402f809d00a2025c04a841d07f20c840da820303f603f40f981ed036203bc07380df01ae033c0f080c903aa02fc0e881cd03460b8417982bb07dd10ce00182ed030606cc12782cf0272088409881c10256049408e820d022a06e40868105040207ec0da81f3064606c420e82e305ca0144200805f00ad10be15e82ab055a0bb415a81b306ce0c7415482b7035606940d381a1017202ec0e780bd03a6072411f815d046e053c0a48143085e0e8c1bb82d90396070c0d4824303b208f40f0815b019e08d406b814d01be089c073813f01de04dc07a812f01f604a40fc81230206046c089810a885f0af400182ab055a0ae4176824703060ad40d98367063a0aa416781ab034a069c0d080b90176073c05e81d3018e077c06680d501ba039407681af03d603ec0fc81030216044c08d8123025204bc09b842f027e070419581c30452089c0a0814d027208d4098815b025608f40928243023a072c08a810d020a07ec07e81f303da06c407782e305ce0b94073840101be01d404c80d7012602740678089012e07841fc80c9073a075420480bf05c207440e681a288630a14139826d002e06741c9829305420f7c1f4802f007200da217c2bd00060aac15682ed048e060c15a81b30032093c18e82a9059e005c0d5819d034a069c0d080b9044608840988141025608a409281c3023a0e9c08a810d020a08040fd81b501fa07cc0f681b101de0b8c17382e501ce100406f80750132035c049809d019e02440448097012a07841fc80c903aa02fc0e881cd03460b8415d83f508160cec0cf842a885b0c7c11c8157038e05741cd823f0391) (q (ReplayFast.packedGroup 3 0x6cc15481ab034a069c0d080b9087606bc2188143027604cc0968127023e045c087810703fa10f416482e3034606c40e681f503a207b405f80ef03aa039c06480df03c2035c067443d863a10f41958433038510f615e800305560ab415c832705da091c0c182b50366006412782a9059e005c0d5819d034a069c0d080b9087a03ec0fc843b035e10c40a181c1044604c40958125023a04540868105040207ec0da80fd03e607b40d880ef05ce0b94073840101be015c03a809901ae017c049809d019e013c0488089012e02540f083f9019211040ea80bf03a207340d1843f05c20cec205819f08560e6c1cc841a8863) (ReplayFast.packedGroup 0 0x15e82ab055a0ae41768247056a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x80001090400000000202200180004880a00019a08002005002021040a000228 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80001090400000000202200180004880a00019a08002005002021040a000228 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0x4fc113814d045e08d40e2815b069e08f421d824302ea10d420e832307a206e221ec2bd0706000c155824d06120ab4139831f05da060c1bc8249072e06cc0e3824f063a09b415482cf002e06ac0ce81a50386068405c80bb039e02f42168431034e074c22080fb03f2040c08581130236048c094812f026e04fc113843d05020a240d781c9047e057411b814f045e08a40e28141069e04e421d813107be04ac0148125005604741068027022a10d40868105040207ec0da80fd03e607b40d880ef05ca039c20080df00ae035c02f80cf00a2078420e80c906460f44217443d870609cc18f8397038e09b400b819d085a10fc0e4823f02ba08dc117843d038a05ec1a7843b07bd110615e8307061206ac21c81df019a035406e80e501da03d40f580ef035e039c15980df0352035c0ec80cf03c110f61c18309063e0bb41bc81b3038e0c741d281c301f607e4081810b0226046c0918129025e04dc09f8227029a08bc11a81c502b60d3c11e843d048606bc1b281ca887f09cc1cb826d002e067414983e907be00dc01c802e887b0af41c18003049a09cc18f82ed03060de412483970366071c127831d04da0b3c00b81ab033a070c216843b07be00bc0148039005600dc01383e9039208fc0ae8237029e08a40a08139026204ac092811d041a045421a810d020a08040fd81b501fa07cc0f681b101de0b94073840101be015c06b805f019e01440f0841d01920c8c1e8842e88770e0c001831f05da060c1bc83970366071c127831d059e070c2168357052609dc0e4823f02ba08dc0a78229028204e4098812b024a0474106811503720434082820103f606d40f983230362107417280510802017c02b4431857a0e0c1848273063e0bb41bc83970366071c18e826d074a005c0d5819d038610e40ef80cd01aa037407280ed0562092c0d7843103d600cc0b580fb007207e4017810307be0f840858293053a044c0e481cb0236090c091823d0252056c0978235026e0534113813e88730aac18382ad055206940d080b90176073c05e80c1018e075c0e981a9055e069a21bc3db038910d6126827304920d5c1ad83d1037110ce00182470306093c1968267038a0cec20f8351016202cc0c680b505e60c841f882ef081d10c6128824904ae0f02217c2bd0706000c15582ad064e0bb4123818306f206cc12782a9059e06ac0d281a1017202ec0e780bd03a6075406380bf03be074406681cd01aa068c06e82c901ca03b40f580fb03e607e40d8810304020b9408581b50802044c02b820d00be06e4028804f08360c8c20e442d803609cc13683a5002e06740b4824502f6072c152829d07c1) (ReplayFast.packedGroup 4 0x2f421a8431034e074c21981c905120a4421f44338706000c139831f05da060c1bc81b3038e093c18e826d074a0b3c00b819d038610b421c80fb03f2040c08581130236048c094812f026e04fc113814d046a056c11f823d02ba08dc0a7822f0452050409c81310256049408e8115040e0434082820103f606d407e81f303620b8c172840100c2028404c8071015e027403780a7012a10cc1ef83e108760a74196834f039610f4121826504d205e421b4433857a0aac1838309055a091c00a82a9074a06ac0d281a1017200bc010817b0072008c1218035003e072c14d829d06ca06bc0f680ef01ce037c06b80cf03c203240ec81d5035202fc14a81d107d6073414b81a3036e10cc21e819b04ca0f6a21ac383063e0bb41bc83970366071c18e83a5038610b421c80fb03f2040c08581130236048c094812f026e04fc113829f05420a940e481cb047e057411b814f045e08a40e28141067204e4098812b024a047408a810d020a07ec21a4439857a0aac18482ad055206ac0d281a1017202ec0e780bd0872077c06680d501ba039407681eb088206bc0e982b1034d10d61c18003049a09cc18f82ed03060de412481b3038e093c18e82cf038603ec0f981f90362040c10082e5021606d4200811300ae046c106805f02460144094812f026e)) (q (ReplayFast.packedGroup 3 0x60c1bc83970366071c127831d04da0e941678017033a070c216843901f607e4081810b0226046c0918129025e04dc09f8227029a08d40ad8435051e09740e4823f047a057411b814f045e08a40a08139044204c40e0812b024a04741068115037204341ad8105040207ec0da81f3064606c417182e50802015c02f8051083a0cb41a781c5053e099413483db02f200d41218039039600bc14e83e0886b0e0c18f82ed06f20e5c0d981c7063a070c216843901f607e4081810b0226046c0918129025e10d40e08221028208a40a7823702ba08fc0e4828905220a8421f443585560ab41cb82a9034a068405c80bb039e) (ReplayFast.packedGroup 0 0x706000c139831f05da)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x80001080800000000202200180004880a00019a000020050020a1040a000228 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80001080800000000202200180004880a00019a000020050020a1040a000228 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (ReplayFast.packedGroup 2 0xab400d82b904e60c7c17681af06f20e5c15a81b3038e0d9c18e826d05520e9415b8017035606740d281a7038606840e581a90172091405d81cf017a074c0ec81e1019e035c06f80e701de07b407e81fb020a043408a811d024a04ac0988139028208a40a7823702ba08fc0b181c904860a4c150817b07bd) (ReplayFast.packedGroup 0 0x57a0e0c15583070612))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x80000080800000000000000180004880a00018a08000004002000040a000028 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000080800000000000000180004880a00018a08000004002000040a000028 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x102c03a8093011110de16781c90006006c1768183030206cc120815f02b2111c0a2842f0266085c10a8125026204741118115028604341158105046610dc0fd826503e607140d883af05ce0b9420584010112024c03a4449859e0aac12782bd055207240d0800d0006006c123801705da0ab40c181ab04da067405c81b3034a02ec0e780bd018203140ee80cb01a6036c07180eb088e0514217813301ea03bc07380df01ae033c0f080c90892069c15882b5035e06f40f481eb042e03b409280e5023a037408a80d5021a03340ef80c7018602fc0e881cd03460aec1868443036207c422581f90262040c1008223021606d40a18113062608ac10683f502a2027c04a8157015e02740ae80a7013208fc1ff8169048a0bc40bd81cb082a0a740c9831907ba09dc0dc4443859e000c0c182e705ca10cc20082e9013202c404e80b3012a063422180b488930b3c15582bd055207240d080030036091c1568183035602e40d280bb039e02f40e981d5018e02fc0ef81d1019a073406a81a301ba0c3407280ed03d606bc1b281cb048a08fc0ae815702a208ac0a18223026211240d882e705ca10cc20082e9013202c404e80b3012a063422180b4889b0b3c15582bd063e0aa40e481a10006006c12382ed00320ab40c181ab017206040d981a50482057c0e38239089a06c417382e50866100417482dd013201d4058809d012602cc04a808f0112063421d840b016a0e9c195819f075e110c0e081a3039a074405f80c3018e077c06680d501ba039407684510292050c1118131089e06f410a81230236044c085810303f203ec07a81eb01de06bc07382b101be069c06b81d5019e0784064444f857a06ac15a844f034e03bc0ea80e70192037c0f080d7019d11460e4814f046208dc0e2815d04ca099c134823f07b605e40b4444f8392006c17681b306ce0ae40e581af048a07b411f80fd02ba07ec11b8105029e04340a48115028604741118125026204aa226c327059e0aac12782bd05520684001824705da0ab40c181ab017206cc0d28447028a10bc099812d024e047c08b810f020e07f40fa844d03e607ec0828203021a06d408a811d024a085c0de82b9056a06bc0d381ed01de039c06f80d7019e078406481d5017e07440e681a305760c3418983f500aa027c04a805f015e027402780a70132026c1ff8401058a0bc416d80b1081e02cc0c680b505e60cbc190840506f6106a226c2ab057a0aa40d08247055a06ac05c81a501ea03bc07380df01ae033c0f080c9089a0c340d181cd03a202fc06181d5018e069c0ef82af0562033421880d501da039406e444d864e0b3c155824f057a0aa40d08003048e0bb41568183035602e40d981a50176073c05e8447028a10bc099844d034e074c0ea80c7017e077c0e880cd039a03540d180dd0576039407680f303d607c40d781f906ca0ae42228125023a04540868201036a0c4c1fa8055013e025402f80af013a013c053809901360ffc20082c505e20b6c058840f0166063405a82f3065e0c84202837b0835113619382cf0556093c15e82a90342000c12382ed055a060c0d580b90366069405d81cf017a030406281dd0196034c06d80e301d6111c0a2842f02660ac415a81af037a07a40f5821703e203b409281f901ca047406e811501aa0434066820103be06d406380c3017e07440e681a305760c4c1fa8055013e025402f80af013a013c053809901360ffc20082c505e20b6c058840f0166063405a82f3065e0c84202837b0835112e15582bd0552068417682ad035602e40d981a50176073c05e80c1018a077406580d301b6038c075844901da039406e80d5019a077c06381d3034e0ac415a81af037a07a410a81f1024607e408d81030226042a224c2ed036603cc0f581f1035e07e415c8103037a042c10a81130246046a223c31f0392006c18e81810482057c0ac8153045a052c0e1815106aa08e40e344458392006c0958217026206f409c83a50282072c2168245047e0572221c003048e060c15d82f307dd11060e2834f068a108221fc01503360a9c1ed443d8032067c1d781c504ce0f6a21dc30705ba10941db840a88730b3c0e4800300360bb400c82ad030606cc1d4838306a607041108223028204c4114812b042a053c09281bd02aa04741b3815b022a072c11e810d048609140828179047e07ec0ae81f302ae06c411882e305ce0b942198401013201d404e8093012e02241fc82dd0816067c1d781c504ce09a41ed4437859e0c7c0e4800300360bb400c82ad030606040d9824102be05640a882330472055c0e3815d07520e0c11f8169048a05e40e5829b06ce06f410b8125023a0454086810503f607cc0d882e305ce0b942198401013201d404e8093012e02241fc82dd0816067c1d781c504ce0f6a217c31f0392006c0c0824102be089421781c102a20d4c11c81c6886b0c7c0e4801b05da06040d9824102be0dbc1c0837107460c240e3823902a210bc0998433036207cc0fd8105021a045408e81250256085c09881bd02720d9c0a081cb045209140a7823f02ba08da219c2cf0006060c17182e5080201d40498089081a0eb42044431857a06ac07a81eb01de06bc07382d901be06a406b81d9019e0782217c31d044a04ec0e08143065608ac0e1442d863e0c741c18379038e070c11b814f0451) (ReplayFast.packedGroup 5 0x4cc0e981d5086202fc15b81d1037a073410b8215034604941088131023a04e411181150282070408682290402053c11881b5046e0c4c21b815d00c2028411f8071015e05a4122806f014e05e40bd81cb08860a7414d83e1087e067c220444985560af415481a1055a06ac05c81a50176073c05e844901ea07ac07781af01ce0ac415980df034e06a406b81d3019e07840ec444585560aa40d082ad0172069405d81cf017a030406381d703a606a415781a688930b3c155824f057a0c7c15481c90342000c00d8247002e0bb418e8019055a060c0d5826d033a02e40c081b3034a09040af80fb03f2040c08581130236048c094812f026e04fc2248383074a0de418281c7038608e41138151029a08ac11a814302b608f422281fb01fa07cc07b81b101e20b9c17280e908020384050807501b202bc04980d1014e02240f18439017e07440e681a3061e102c0cf83af08a208a40a08139026204ac0928211023a04540868201036a0c4c21e81cb053a0a6c22183e102f600bc0b48039047e00d40ae843f046e08bc0e24443849e00340018183032609c420a8301037510f60e4801b048a090c11f817902ba08dc11781c504ca09a421e4439857a06ac061842d03c2033c06b80df01ce03bc0f681af05620acc0d381a903b60752216c0c903b207540d482af034d111612781c9002e0064136819d088e05142178133025a049c08f8117021e0414101810d036a045408e820f024a04ac2228131053a0a6c09c822302820704216822902ba08c411f816902f205ec21b805700c2017c038805100de10fc2208439033e0d5c1f2443f84ca099c21f4439859e005c00c826d033a0714220834f033e10741f0832304de06e221bc2cf049e000c0c183ff08020b141788359016202cc0c680b5062e0c84198840f083a016c02f805088930b3c15582bd0552068400182ed055a060c0d580b90366069405d81cf017a111c0a2842f026604b4093811f022e043c08381fd07f2025c04e809908020b940d881f503e607ec082810d022a04740928217037a0ae415b82b5035e06a40d381ed03a603bc0ec80e703c2037c06b80ce889b072400d82ed063a06cc2238145085e04cc18382d9089a0ea41aa83530386070422480fb03f2040c08581130236048c094812f04420504114843705ba10cc0d881f303f604140868115023a04940958217026206f411183670286072c115824502a208fc0ae815688670b9c2194437859e0724001801b05da060c0d98437037a0d9c0e58245047e05740ab8151046208ac0a18223087204c4132812b038a049408e8115021a04140fd81f303620b9c17283af0802)) (q (ReplayFast.packedGroup 4 0xb6421c81f303f604140868115023a049410b81bd05720ad40d781a703da075407780c901ce078406f80d7019d10e615582bd0552068412382ad035602e40d2844d0592068c0e681d1017e030c06381df019a035406e80e501da10b416c80f503d603bc0d780e70562037c0d380d703aa033c0f080c8885b0aac15e82a90342091c176831d055a06ac05c81b3034a111c0a2842f026604b4093811f022e043c08381fd089a0b2417181a3036207340fa81d101ee02fc07880c301d2038406c80d103c610b421c81e106ee033c0e180d7086a037c07a80ef01cd1136155824f057a0c7c15481c90342006c123801705da0c7400c82ad035609b40ce80b9030206cc0d2824102be111c0a2842f0266113422281df019a035406e80e501da03cc224838106e20ddc1d1830905ae071c21981c3047206c421a815103e203d411581f901de050c08180e70216037c08980d70236033c09181e1019211440d382af056a10c40de80c3042e085405f8125042204c40e8811d0272088c0e68115028207040d1810d045208040a78231036a08dc189843702ba0184050823f00e202bc0b4824500de029c0bc817b0396110c14e829b07c210fc0cf844088a30aac12782a90392068400d8247002e0064156826d033a02e40d280bb039e02f42238145085e) (q (ReplayFast.packedGroup 1 0xaf415481a1048e0bb415681ab017206cc0d28447028a10bc099812d024e047c08b810f020e07f422682c905c6068c0d881cd03ea074405f842d060e) (ReplayFast.packedGroup 0 0x556))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x1800010a0000000000202200180004881a000198000020050020a1040a000228 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1800010a0000000000202200180004881a000198000020050020a1040a000228 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xa440c0816702c210ec0d3828b06560d4c0e181c7045208ec0a98437037a085c099813b028608ac217823302be07140b282a302d205f41f4443786c210ec0d382af061210dc0d7443b86d20aac15e831f0552068400d824706c20bb418e82ad035602e40d981a50176073c05e81d3018e077c06680d501ba039407680f308760e0c1d283790612071c0e581c3035e09140f5816501f6057c0fc823902060544085822b0226050c08d813b024604cc094812d025e049c09b811f027e045c113810f020e07f422282c905c6068c0d881cd03ea07440f680bf01de075407380c901be078406b80ce888b0aac12782bd0552068412382ed00320ab414881ab017206cc0d2844108860184050807500e202bc049806f014e022422281b105ce0b9422381fb01fa07b407780e701be035c06781e10192075405f81d1039a068c187840b033e0ebc22581b50402043408a811d024a04ac0988139028208a4216823102f20714132826907b5112e1278293001a000c00b8291030609b40ce83130896050409c813102560494108820d087a090c0b1815d046e08bc21a826504d20f6c01a8039005e0f7c0c98271082a0c040dd443d82fa05ec21e444b852208a4216823102f210d4132826907b5112608e820f024a04ac0988139028208a4216823102fa05ec21f4447849e00541488105040604340da8115023a0494095813102720504114842d046205e421a819b0546099413483da888b0aac12782bd0552068412382ed055a06ac05c81b3034a07d40f981ed03f603bc082820301ce04340da80df022a035c08e820f019e04940f0812b019204c40ea8139017e05040e88229085a0734118817d02f6068c189843e88870b3c127800305da060c0d983ff08020b14178835905ca02c40d880b303e606340fd80b504060cc40da8321062e103c20e805b00be0142220c327059e0af400182ed030606cc0e0841b0446013c098805f0256015c0928401023a0b9408a81b1021a07cc08281fa88770d8c1b482cf0556093c15e82a90342000c00d824706c20bb418e82ad030606ac05c81b3034a06f421d81c308820ea41c08353039606bc0e0824503d6059407d815f03f205640a9822d028a08940998217024a047408a810d020a08040fd81b501fa07cc0f681b101de0b8c17280e70802037c04c80d7013a033c04b809503c20fe406481d5017e07440e681a306260c3c15d83f488830da415582bd063e0aa40d0801b048e0d8417682ad035602e40c081b3034a059c0b081c70476054c1168145027a04d410c8127023e045c087810703fa110416482e3034606c40e681f503a202fc0ea80c903c2033c06b80df01ce03bc07a81ed03e606bc0fd83a3020a072c0868245022a059408e815f024a08e410b8151026608ac0a1813a88830da416782ab049e0af414982a903420034001824706c2005c1768019055a060c0d5826d033a02e40d981a5087206c40fa81f103f2040c08581130236048c10a813102720504114814f046e05740b1844103960e8c0d781eb03da07cc07781e703f6039c082820301be04340da80d7022a033c08e820f03c20494064821703aa04cc05f813b044a07440a181c1039a08ac21781a30466057c189816502d205f40bd843f07fe0b4c16282f1035a02c413c80b307ba0f940c68193033e0a8c05a8415038a0cc4031842100e201ba220c2cf0556093c15e82930552068400680030036091c00b82ed00320ab40c181ab04da067405c81b3034a0914121816502fa05ec0af823902a208c411581430276088c09981c1042e049408e820d022a0434082820103f606d40f980f501de079c07380df01ae033c0f080c903aa02fc0e881cd03460c4c21f83ff05a60b1417881ad016209e405983dd07ca06340c9819f054602d420a81c50662018c210807100dd10fe00c8061014201c4057806f014e10f40cf82a3038a0d3c210443d849e0a4c144800d0006005c148818304da06741f483df051a064c0dc8323082510e6167800303060b9c172843908020dc403a8093011210341d6840888770da416782ab049e0af418f82a90342000c00d824706c20bb41568183035602e40d981a5074e0d541bb832b0396071c0d781c1048a07ac0b280fb02be07e411c8151029605141128133042e049408e8115021a041410081fb036a03f40f981ed036203bc17182e501ce100406f809901ae02740678097012a07841fc80c903aa02fc0e881cd03460c4c18682bb07e910e61678003055a060c17182e705ca100404c8075013a024c04b808f01120fe421283b7081a0b74205443786d20b3c12782bd002a000c00d82ed0522060c0d581b3074a0c1c21681cb035205e412281d902ca07840af80cf0472035c0a8823101be08ac073814301de04ec11181ed0266070407e812d03f6049c08f8117021e041c10181fd036a07d40d882e305ca1004030807100de10d40cd82a304ca09a41ed4435838a0d3c1a283af084110ce1b182bd06c20bb40d581b30256085409281bd023a0c241838115035e06a408681d9020a07840fd80cf01fa035c0f680df01de039a218c2bd06c206ac07a81eb01de06bc07382d901be06a406b81d9019e0782217c31f045a08ac0a28151044a08e40e08353038d10b61b4831f063a0e0c1d28379038e072c0e182430452058c0a7815d046d) (ReplayFast.packedGroup 6 0xc241838441038e072c0d781a9048a075c0b281df02be033411c80d502a2037411580e5028603b409d81eb026603ec09681f9024e040c08f810b022e044c087811b0886048c03080a100ea04a403880af012604bc03780a7011204dc09f8227086e030c05f81d1039a068c21681b50626112408a810d020a07ec0f981b105ce0b94187840b033e0ebc225442d85260a241768019052206cc21d81a705160804101810d03f604540f9811d0362049417382e5061e04ac2058131033e04e41f4814102fa10b221bc43b034e0abc21981310272050421b8228889b0d8c155824f057a0c7c15481a1048e0bb415681ab017206cc0d28435037a0864093811f022e043c226832b06a6071c21c81b103e207e4081810b0226046c0918215026204e40a08229029e08dc0ae816308aa077c06680d501ba0394076842f08a607cc0fd8105040604340da811506260d1408e81a3024a073422281d1018602fa229c36905560a4c15481a10512006c1238361055a0a4405c81a50876069c157828b03d610c40d780c3074602fc0e581d1048a090c0e6816502fa068c0af83e9068608e41518231038910be1288369059e0aac14980070552068414480030036091c1b08019055a0a440c182490172069421d81a7055e0a2c21781eb086206bc06183a3017e072c0e88245048607340b2817d02d6068c0af83e9078208e40cf82a3030e08c40e28453069e0afc21083ff00de01c4030442f849e0bb40d9844702a607cc22181fb020a080c08681b5022a04741078125042e04cc09d8143045610bc119815f02ca05a40be817b087d1156155824f05260aa40d082890006091c00c82ad0522060c05c81a50176073c05e80c10876069c157828b088e054c06381d7018606a405f81d1039a068c18682bb08aa06d4100810d022a04740928217026604ec0a1822b085e08cc0af816502d205f41f4819f054607141a1834f07ea108404f80af01551156167824f0006091c0c1831307ea027c04a80af013a029c04c83ff058a0bc4058840f01660c8405a818c88a70a4c14480030036091c00c8291030610ec0d3828b048a090c0b2817d02be0fa411c819f054608c40e28343069e0fd4210809f015e02aa226c25106d20b3c155824f057a0a4c1268007063e0aa40d0828900060d8400b82ed00320ab41488183035609b4124819d017206cc0d280bb039e02f406080c503ba032c06980db01c610ec0d3828b088e07041128133042e049408e8115021a04140fd844d038e0ea41c081cb035e113c0fc81030402042c0da8113023608340918211042a04c4111814304560544119815702ba058c121817d02f605ac0ba83e90782067c151818704a607141ee834504f209ec0dd830108a206c40f981eb03ca06b416983ff014202bc053841506320f440dc4451859e000c0c182e705ca1004205807501260222227c2cf05560af415481a10006091c1568183035602e40d2843501f607c40f581b101da0b9c17280e50802037404c807501aa027404980cd012e025404481df07f2031c06180bf03a207340d1830f057610241fa82e9062a02c405a818d016511361b48327059e0aac15e82a90342000c00d824706c20bb41568183035602e40d981a5089a06c417382e50802015c04c807500be0274049804f012e0254044844f08360e9c1bb81cb035e0fe4122816502be08e40a8822b0286088c09882150246046c089810b020607e407d81eb01da039406e80d5019a077c06380c3017e07440e681a3061e0aec20483f505d20c5405880b5031a02ca227c36905560af415481a10006006c123836105da0ab40c181ab017206cc0d283a90702072c0d783f9048a05940af823902a208ac0a1822302620854091811b0226042c08181f901f607ac07680e501ba035406681df018e030c05f81d1039a068c18782bb08120fd41748315016202d40c680b2889b09441b48327059e0aac15e829305520684144800300360d8400b82ed055a060c0d5826d0492067405c81b3034a02ec0e780bd018203140ee80cb01a6036c071843b034e0a2c21a81f303e207e4081810b0226046c09182150262088c0a1822b02a208e40af816502d209140bd816b03960f041d483a3074e094c20d81af07ba013c0f5827900be079402b81ad05a60ffa21ac2ab057a0aa40d08361055a06ac05c81a50176073c05e80c1018a077406580d301b6038c075843b034e0abc07981e901da06bc07282d901ba06a406a81d7019a077a220c36905560af418f82a90342006c1b082ad035602e40d280bb039e02f4060843b034e0abc1c183a506f20c2418381c7039606bc0d4824503ae05940ef815f019a08e406a815101ba08ac072814301da11040f5443d86c60aac15e831f0552068412382ed063a0ab40d580b90366069421d81a7055e0ce416482e3034606c40e681d1017e030c06381df019a035406e80e501da03cc21881f103e607e40fd8103020a042c0868113022a046c08e8123024a04a4219812f0262088411181410286052421e8145044a04cc10b81bd07060de40e38437038510f61b4829305120c74148843b034e0a2c2238153029608b40a882330386055c0e283a702ba0a8c0e5816307d205f4121444786d20c7c00d818102ce058411d8159038e057c1d48165048a072a222c36305260c7c144801b063a)) (q (ReplayFast.packedGroup 3 0x6ac1368249033a02e40d981a50176073c05e80c1018a077406580d301b6038c21d81a70516111c0e183a706fa0d541bb83790656072c0e381af037a113c0e0824503f20594081815f021608e408981510236052c0918145042a089409881330446085c0a18125029204740a78231022a08dc086815d020a08040b181fb036a090c0be817b02d60fa41e0819f0546061c12981c508a20f741a281b104f210840f9806f03d601c40f28061035a0b4c1ff444786d20aac12782bd063e0aa40d0801b048e0d841768019055a06ac05c81b3034a02ec0e780bd018210ec0d382af088e054c1168145027a04d42268383074a) (q (ReplayFast.packedGroup 2 0x10d4223833905920b8c21e81a3036207040e681f103a207e405f81030186042c063811303be046c066812301aa10cc06e813101ca04e40768141086211140f9812503f6047408281150219111e128836306d20b3c155824f057a0a4c003831f05520684144800300360d8400b82ed063a006415682910306) (ReplayFast.packedGroup 0 0x2ab057a0aa40d0824705da0ab40d580b90366069421d81a7055e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x1800010a0000000000202200180004882a000198000020050020a1040a000228 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1800010a0000000000202200180004882a000198000020050020a1040a000228 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x75c06181d3017e069c0e882af056a07340d481bd0346085418682bb062604c41fa822300aa02540e0805f013a014404c841d07fe0c8416280b501620634059443d859e0aac1cd831f055206841cb8003048e071c18e8399055a060c05c81c3034a02ec0e780bd0256085c09881bd0272088c15b82b5028207040d3822903a607540a781d9017e08dc0d481d102ba07340b181a3087a0c3415d831306460fd420e805500be014221fc3ab0036005c136819d02d209140bd81cb053a0f7221ec3ab049a09241b3828503960f440ba824288770b3c15583ab07360af418f82a903420e5c001801b048e071c00b82ed063a0e641568183035609b40ce80b90366070c0d280bb039e02f41b282b905620acc0e581bd034e09140e98165018e057c0ef8239019a054406a822b01ba050c072813b01da04cc079821703e204940fc811d02060454085810d0226041408d81fb024607cc10a80f5026203bc0f3813901ce050406f822901ae053c067823703c2057406481d902c607540d48243017e05ec0e883dd039a09e40d181ad061a0aec18982d307ea0ffc04a809d013110de16782ab0756093c1cd82bd063e0aa40d083970006006c0e382ed063a0e641568183072a06ac05c81b30386069405d81cf017a10dc0d7836505720ac40e581bd034e09140e98165018e057c0ef8239019a054406a822b01ba050c072813b01da04cc079821703e204940fc811d02060454085810d0226080408d820d036a048c0dc8319042a04c411181c1071e0c8c21d841d07fe014402f8056886f0c9c16782ab049e0e6c15e831f055206841cb80030036071c176831d07320ab40c181ab017206040d981c3034a02ec0b381cf02c202f411d80c102a6031411681dd028a032c06980db01c603ac21c8127023e045c08781e903e207e4081810b0226046c0918437071e070420d8225009e04cc02f805700b60ffc16282f1016202cc0c680b5065e10b40da8201040604340fd811503e604740f5812501da085c07281bd01ba0ad406a81a7019a074c0ef80c6885b093c0018183062e103a21bc327059e093c1cd82bd00060bb41cc8183035606cc21c8127023e045c087843704f210b40ef80cd01aa037407280ed03d607cc0fd8105040604340da8115041e06e418c843b07fe015c02f8051009e106c191841c88770c9c167824f07360af400182ed0732060c16282f1016202cc0c680b5062e0bfc20a805b00be0144027841d083510b615583ab0736005418f82a903420e5c001801b048e071c18e8399055a060c05c81810386069405d8167039e058405e823b0182031c0eb80c303a602fc0d381d1055e0ad40e681a9037a068c10a830d057604c409c81410452053c11b815d02c610b421d8125042e04cc09d814304560544119823902be059412281cb085e066c1a1842107ea02ac057809e885f10bc15381c488770e241278003048e060c08e820d022a06e4086838d0402109c0da80ad062602bc04f83f4885b0eac1cd831f038e005c18e8019073209b40ce81c3033e0ed4217822b028610b413883e102f600bc0b48243007205940e5803502be0a6c11c8231038a099413383da885f0e6c18f801b038e06040b38161047605441198239038a057c132826704d205941ed817902d110de1c482cf0556093c1cd82bd063e0aa40d083970006006c12381c705da0c7400c8399055a060c0d580b9030206cc0e181a50176059c0e78161017a08ec06080c503ba032c06980db01c610e4093843701ca037406a80cd03be031c0eb80c303a602fc0d381d1055e0ad40e681a9037a068c18682bb085e07ec0f981eb03ca06b416983ff0132028404e80af012a02b41fa8313068606d4100810d022a047410781250372085c1c68133084e04ec0cf8143045605441198239038a057c132826704d205941ed817902d110c61d88430885f0c9c127839b057a000c12382ed0732060c21c8127023e045c0878105040604340da81150626083c1fa81b900aa027c18c805f015e013c053841b0646104a21bc2ed036610e4093811f022e043c08381fd01da10dc21781ea88730eac1cd831f072e006c0e3831d073206040e1816702c208ec0a9822d028a04f409a812d043204cc0de813b06ce050c0e5822b048a05440b2815f047110be167824f00060bb40c181b3023e10bc08b83b1021e06c40f981f503f607b4082820303ce04340da81ad022a0b4c10783ff0372015c191805f00a2107221bc327059e0e6c15e831f0006006c0e382ed063a0e640c181810366070c0b381610476054c11681450382106c112804f0266017c0968057024e10041ff811f05ca0b4c08b81b1035a043c0f3810703da07f40fa443585560af415481a1048e0ab40d580b9034a0b2417181a3036207340fa81d103da02fc07781d501ce032406f81e101ae033a217c431085e06c2219c327059e0e6c15e800305da0e640c1839106b2106c200804f00be015a218c389059e0e5c00182ad03060e541728401013201d404e8093012e02241fc840b05ba1032217c389059e000c1768183036607cc0fa81fb03da04140f3810d035a0454169820f07fe06e4050838d015e02b4213442d859e093c00181830276088c09981c1042e0e3c1c881250422047410681bb022a06e40868201036a0c641918301083a1044028805f00b5) (q (ReplayFast.packedGroup 4 0x48c21c81bd042a04c409c81410452053c11b815d02c60544118822b038a050c133813b0266085c092811d022a043408281fb03e607ac0d78365050209f40e583c302da090a21cc2ed072a06cc21c8127023e045c087810703fa10cc15c82b5035e10d40d34433864e0b3c127839b057a0c7c00181c705da0c741cc81830366070c21c8127023e045c087810703fa10cc21881b103ea10dc1378277087e05940af823902a208ac0a1813b026610f40da843b071e106c027805f00ae016c1ff82c505e202c4059818d016a0cbc216443d85560af415481a1072e0bb41568395035602e40d981a50176073c05e8439024e047c08b810f040607ec0f9843d034e074c06381df019a035406e80e501da03cc0f581f1035e07e415c8201037a043410b8115024a047221ec2ab057a0aa40d0839705da0ab41ca81ab017206cc0d280bb039e02f406080c503ba032c06980db01c603ac15882b5035e06f40f4821703e204940fc811d04020454086443b859e0aac15e82a903420e5c001824705da0ab40c18395035602e40d981a50176073c05e80c1018a077406580d301b6038c075843b035e07a40f681f101de07e4073810301be042c06b8113019e046c0f08123019210f4092811d022a043408281fb03e607ac07680e501ba035406681df018e) (ReplayFast.packedGroup 3 0x2ab07560e6c15e831f055206841cb801b048e071c176831d07320ab41ca81ab017206040d981c3034a059c0b0823b08660ce416482e3034606c40e681d1017e030c06381df019a035406e80e501da10e40de84350472057c0b2824503960d940d781eb03e607ec082810d022a04740928217026604ec0a1822b046610ba21ac25105560eac1cd82bd063e0aa40d08397048e071c176831d07320ab41ca81ab017206cc0e181a508660b1c19c82c905c6068c0d881cd03a202fc06180c703be033406a80dd01ca03b407981f103f2040c08581130236)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x2800010a0000000000202200180004881a000198000020050020a1140a000228 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2800010a0000000000202200180004881a000198000020050020a1140a000228 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x725)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x2800000000000000000000000000000028000000000000000000000000000000 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2800000000000000000000000000000028000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xc8c0da820103f207c40d882e705ca0edc1ce840c88b3000c127831d057a0bb416781b30356094418f818302ca057c22c8379072e0e0c18381c30392071c0d4823f03b205740f08237019e053c06b843901be04c4073812b01de049407a811d01f604540fc810d02060804082810b036a07ec08981f3023606c409182e305ca04a4200812f00c204dc038813f00de10ec113817902da08bc1e18451065a099c1a283af0841116617681b3037a1164218814308b604c410a81230236044c085810308ae07e417181f10361116e18f84390446053c0e0844d06a607240e383ab046e072c0ae824302c511661368251049205bc0b683c707860d5c13b832d04ce111c0e4823f02ba055c22a84570216044c08d8123042a04c421c844d029d115e001824f057a0ab415482ed048e0b3c15581b30356060c0d081a50172040c0ff81f9036a03ec0f880f5036203bc17280e70802037c04c80d7013a033c04a809703c20fe406481d5017e07440e681a306260b8415d83f488ab0bb40d9833905c607140d8823103e210e40fc81310206085408581230236044a223c31d05da06cc18f839907360e240e181c7047205441158143027604cc10b8125023a0454086844706720b8c0e281b1046207c421c81f90262040c10a810b0246046c0894447849e0af41768327059e112403080a100ae01c4057805f00de02b4054804f0836107422381c5046210e409882150246046c10581130372042c19181ff0369111e12783b50842109c1a2838d036a06e40ff820d0226042a224c003049e0bb416781b303060ffc20082c505e20b9405881b1016607c40c681f9016a040c100810b036a044c18b811b041a048c0dc821505fe04c4207822300b6070402f8051083910f600182bd04da0bb4167801904e606cc18f80170306067421a81f90206042c089811b024610f4220810d022a0474092812b026210e40a7844503920e541cc83ab07360e240e3823702ba058c229816502be08e4219842f04620a141b382830286072c09d82230892090c09981c104f205cc0bd8179025a0e3c1c883dd07c211440938277033e0a7c19c820f03720e3422380af014a028405183ff058a02c420180b3080a063405a832505f61074210806500e201ba229c01b048a05a40e5817b089d111600d81810482057c222443d80360e9421e824502d2072c0bd844e888b000c127831d00360bb4167801503660c7c0c18441021a045408e8125025604c421c814f089a09140b4817502e605ec0bc844f03960ea41d183a7038e06bc0e1823903d60544118822b028604ec1118133038204b410b8127037a047c10782850506045c222810f06b611440cd8339069e114c1ff8401058a0bc417280b1036202cc0f9818d03f602d41018325036a107418c834500a2105402f805a88a70934167800904a201840508071015e01bc054841d064a0f2c0c78421077a107a228c1c5053e099c13483da889f09b41398017033a0a7415283e0889b0c7c11f842f02ba050c11b8223038e0d4c0e0444b84da09cc1248017033a0a2414982a1078e0f7c012802b0051112617681b3063e10f42198285050611040868115023a049409581310872053c21781430276088c09981c1025a0d4c09381c7023e083c11c8237022e08c40ae810f02c608fc0838243039207f40ba817302f20e541c4838f072206bc222838d088e02bc05084490672071414f826704d20f6a224c003059e060c1ff840105a60b940d681b103ce07d40f64447849a0b3c12880ad0152109c20e83b5064a071413383cc888b09341398249037209dc1e844438762103416e840a8883000c12782bd055a0aa41768247059e0aac0d981ab030606840d280b9020a08040fd81b501fa03dc07880e901c2036406881e3087e0dbc1b882d9035207640ed81e103aa033c05f80d703a2037c0e680e7034603bc16480f503e606c4172830f0802102403a8093011110fe00182bd055a0aa412382cf055606ac0c181a1034a02e40d781eb03da07cc07781b101ce0b8c17280df0802035c04c80cf013a078404a809701920fe40ea80bf03a207340d18313061e0aec1fa443d857a0bb40d981ab063e0e5c1c18309060e07240e381af035208fc0ec815d03c208dc067814f01ae10e406f813101ce04ac077812503da047407e811503f60434082443380060ab417682cf03660c7c0c181bd042a04c421c814f085e050c09d84330266071c10b8237024a057408e823f022a07240868395071204140d781fb03d607cc0d883b105c60b94200809900ea0274049809701120fe420682dd081510be18e831f085e071c1cd83550392070c11f822b02ba055c0a844398292050c21c443580060b3c0c180fb03e210d40f581b1075a06bc17182e705ca0dc4200840900ea024c044443b863a0de421681c3029a089a21cc31d0272088c0a081c104520cac0e14437863a0ddc18481c3037a08a410a8141027204c221ac003059e060c07d81f103d606c40d782e305ce0b941b88401081a01d4049808888670bb40d9838107060d4c0d781bd038207ac11180fb026207e410a81030246042c08d811288630c7c0a4814f02aa056c21781c707520e6c0e581c9048608f2217c31d047208dc0a8815d045608fc0e18399039110b618f839707060e940e481c7039608d4121823d02b5) (ReplayFast.packedGroup 6 0x33406a80dd01ca03b40d781eb03e607ec082810d022a0474092812b026210e40a7843302d2114c0bc83a9075611440e381c9046209040af823888670af415682a905da091c15581b303560c7c0d081a5017210f422e82c705920ce417181a3036207340e880bf0186031c0ef80cd01aa037407280ed01e607c40fc81030216044c08d812302ca057c219844d085e0d9c0e481430736116c0e38179047208c42284445857a0ab4154801b05da091c1558181036606ac0d081a5017210f422e82c705920b8c0d181b1039a074405f80c3018e077c06680d501ba039407680f303e207e4081810b0226046c091839507460b5c0e484530482057c21982b5056e11140d3445d857a06ac18f843d08ba0e541c083a306120b5c16c81c9038e114c22a823f026205740958237024a053c08e8115021a10dc0ef80cd01aa037407280ed086a03ca21bc2ad05520aac0d081a5017202ec0e780bd0182031c0eb81d303520abc0d34435855a0aa417682ab036606840d280b90176073c05e843503f2040c08581130236048c21b82b5056e069c22081d288bb0af415682a905da0aac0d981ab0342069405c80bb039e02f422e80f903ee0404084811108ca113c0d381d308ae031c08581df0226033408d80d50246037407280ed08c607e42238459026204ac10a8125037a047415b8115021a110222cc24f063e10f421c8459029e06c422a81c907320eac1cd8453038e05940af842f047210cc0a1823106ce04ec22d8223026605e40e0812d08be0e3c09381c508c2047c1da81170842043c1a284490369115600d81810482057c22a44478036060421e828106ca0ae413e82b304fe06f4225821504ca04c421c814f088e114c1d581c90482057c22a444784da092421e816502be115421781c90286116c111816f03820f1c1c7839104ee111a22cc003055a0b3c0c1843d05ce0b9422c840108a6026403a8165013a024c0af8097011211541fc84430391118e00182cf030610f40f8843508c606c415c82e705ca11640de840108a6085403a81650262024c0af84550112110c0e4444f85da06cc1288249087a0ad4125825b04ae06f41e0803302d600e40b4802f02ca113c0af8431028604ec22d81330262085c092811d022a043408281fb01fa10fa232c31d057a0ab4154801b05da0aac0c081b30356094418f82490342069405c80bb039e02f4060843d06f20e5c1c183a5060e070c0e481c708a6090411f815f02ba115411b8131029e04ac11481250282047408a810d020a07ec23281d3034e092c158825b055e095c0d483c103ae00cc0b581df0072033401780d5089e037421d80e5027e03b409b8435025e07e409481030246042c08d811288cb093c15e82ed036606ac06381df019a035406e80e501da118c0fc81030402042c0da81130236048c094812f026e088409f81c1044e0534117842d08be07141a7846108ca06c40f980f503d603bc0d780e70566037c0d480d703b2033c0f0442d887a05e401a842d007200bc2274465838a0d3c1d783450841118e15e81ab01f610d407a82b301de06a407381d901be078406b80ce887f000c15e82ad05da0b3c0d981ab030610fc0fc81f103620b942008099013a025404b83f908c6031c0ef80cd01aa037407280ed086a0ae415881bd034e085422b81230216046c08944638006093c15682a9048e0aac0c181a1034a02e405d81cf017a030c0e980bf034e074415a81cd037a068c10a82e105760fd40918313023606d4089810b03fd10fe12782bd055a0aa415581ab0342069405c80bb039e02f40818201021606d4089811b024608540de82b50572069c0e9843f018e03b40ef80e5019a037406a445d857a0ab415482ab035606840d280b90176073c05e80c1018a077406580d301b6038c07580f303d203b40d780e5056203740d380d503a603340ef80c688ab0c7415e82ad05520bb412382ab036606ac18f81a1034a02e421e8439029e11340b4845302f20ea41d183a7074a071c0e1823902a208c411581430276088c09981c1025a049c08f8117021e11640d8845f038a0d3c230845508ba0d0c0fc81a303e2073407981d101da02fc07280c301ba031c06a80cd03bd118600182bd059e060c03780ab00e202bc0308065014a028c1ff8401058a0d6416d80b1083a02cc0c680b505ea1014160840288bb093c15e82ad0552091c15581ab0342069405c845d08aa06d41a18449034603b40e680e503a2037405f80d5018603340ef80c688bf005414f819b04ca099c13483da88bb07141a7834508a9112617681b3040608040fd810d03e604540f5811d035e049415c82170379115621083bd083d116600182ad059e060c17382e5076e100404c8075013a024c04b808907f20e74206443d84da09cc00b819d07260a241498291051e0a841f483df006e00e4017444b84da09cc00b819d08960b2c13f843d07260a24148828f05420fa41ef8037007200ba225c24f063a0ab400d826d05da0b3c0c081b304a20c7c124844b087a0a041b282d7057211640b4845302de05b41d483a7074a0eac1e383c3038e070c0de81c906ae09dc19682670482057c11c815108aa08ac22b8143021604ec08981330236085c0918125042a04741068131022a06e4111810d0382112404c80a100ea02740578093012e02a404483f9083a)) (q (ReplayFast.packedGroup 3 0xbb412382ab036606ac18f81a1034a02e421e845d058e0b2419c82e3034606c40e681d1017e030c06381df019a035406e80e501da03cc0f881f90206042c089811b024604a40978137027e112c1bc839707060e940e181c9038e114c113823f029a05742168237045e1142225c44b088a10e2225c2bd055a0aa41768247055606cc0d581a1034a02e422e82c70592068c0e681d1017e030c06381df019a035406e80e501da03cc07c81f702020424088827d05620acc22581a688730af415682a900360bb412382ab030206cc0d5831f0342069405c843d08ba0b1c164833905c6068c0d881cd03a202fc06180c703be) (ReplayFast.packedGroup 0 0xc7415e82ad0552)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x800010a0000000000202200180004880a00019a000020050020a1140a000228 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800010a0000000000202200180004880a00019a000020050020a1140a000228 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x110c0d881f103f2040c100810b036a044c19d820d087e0f040c3842f08020ffc1ac82c5057e02c41fa80b300d2063403880b500ca0c8420e442f8006060c13a8247014201840578071015601a420f83f307ea0bcc19980b501620634059443f849e000c0c182cf04b609540df81b906320d6c191841d0826014402f805a8887001c128824905ca111403a80930112102420683ad030e06fc12d83c0888f0bb400c81b304da09d400b801b063a09ac0ce818101ea03ec0fc81030216044c08d8123025204bc09b813f088e110c0e18227045a05340a28235027a056c09a843f06ce06f410a82190262049c09c811f0282045c114810f029e041c11b81fd02ba10bc1ca81c9048208fc0af8169047205ec0a88231045607140a1813b0266087410b8125023a0454086810503f607cc21881b1033e0ebc0df827307c60d5c13b8438887f0bb40d9800704ea110421f815f030e08e40a8822b028604ec099812d024e047c08b810f020e07f4217837106de10f40ae8237029e08bc11481c502820ce409c81310256049408e8115021a04140fd81f303620b94222840900ea024c044444785da06cc18e836905260d8c0de8215026204e40a08447028a04f409a8219024e047c08b810f020e07f42178377074610ec0e181cb02f608a4121814f02c6057411b444780360c740a5822d02a2070c11c83a702be072c122816488770bb400c81b304da09d400b801b063a09ac0ce83770746070c0e58229048a05940af823902a208c411581c5028604ec099821d042e049408e8115021a04140fd81f3086206c40cf83af07c609cc0df443383520aac176824f003206cc13682a904ea0b3c18f8247002e0ab415e801b063a0684135819d034a06ac0c080b902ce058421b81c70476054c2168433072e0de418481c9038606bc120843b03da057c1b380fd04720efc0fd8151006204141158039021a050c0178115027604740998125025a04ac0938131043a047c10781390446045c0a081c1021e08a40838203046207f40da81c501fe07d419c834f03de06c4078844501d2028407080af01b202ac05480d103c6076c0ea80bf03a207340d1833b0842067c1d781bf04e60f8c1ab8277083a0c8c0dc443385560bb400c81b304da0aa413a801700360c74135819d0302110c0e18227045a05340a28235027a056c09a843f06ce06f41df8215043200c40988127007204e408f802f0282045c114810f020e07f42178395039209040af823902a208c411581c5028604ec099821d042e049408e8115021a04140fd81f3086206c40cf83af037e09cc1f1835704ee10e221fc2ed036611040af823902a208ac0a1813b026604b4093811f022e043c08381fd085e10f40ae8237029e08a40a08139026204ac10a8125037a04741438285022a10fc086810503f510be15681af07f207b404181f5012606c403a844488870bb40d982ad003606041cc83a706ee110c0e481af07f206f412081ed01060d9c0af8093039601d41228445085e06c409981f5025a07f40938107023e045c087442d85da06cc156801b063a0a0415c836505ae10b40de844107f208540af8083026208e4049813902a201d40a08445036207cc0fd8105021a045408e8125042e10cc09982450276072c0a183a70456070a21bc01b063a0e6c1d4838306a60d5421b81c90382070c15c8365037a072c10a8245026208fc111815d0286055c0a8822a888b000c0c182cf05c60b94200442d85da093c0018183036609b413a82cf00360c741248397074a0de40e481cb03860914113823f029a0574216823702de053c11783c7045207141ab827702820ce409c822102620704095834f024a0474106811503720434082820103f606d40f983230362107417280a9080202bc050444385da06cc00d818107320ddc19581c9035e070412081ed02be03f411c81fb02a204140a5810d028a0454112811d0266085c0924441803606041208165039209141d581ca886f0bb40d9801b063a0e6c1d4838106a60d5421b81c9035e07040e1836703da072c07e824503f608fc082815d021a055c08a8151023a08ac09281430256088c098443f803209d407e81f3086207b40d8819f035e0e541d1843d0392072c0ae823d046e090c0a7822f02ee08a40e28141075e04e410d81bf04e60f5a21ec01b072a0e8c0e481cb048a08fa21dc2ed03660c7c00d8397074a0e0c18481c90396071c0d7824503da08fc07e815d03f608dc082814f021a08a408a8141023a04e40928131025510e6176824f0006060c0d98275059e0544118822b038a050c19c813b044604cc0e08217069e049408e820d022a06e40868105040207ec0da81f3064606c420e82e50152100405780a0886f0bb40d9801b063a06041cd838307020d4c1aa81c9037a06bc0e081c3048207b40af80fd02b207ec0a98105045a04340a28115044a04740998217024910d618e83a506f2072c0e182430452058c0a7815d046d10ce18e842f0266085c0de839706f207240e1823f0452057411b814e8863000c0c182cf01fa07cc0f681b1035e0b8c17282e706e21004206807501260222217c31f063a04ec0a18149029e10bc0e3835306aa07040e18225045a0512217c31d047208dc0a8815d045608fc0e18399039110b618f8397074a0e0c0e481cb038e090c11a823d02b5) (ReplayFast.packedGroup 6 0x3040eb81df019a035406e80e501da111c0e3839b07520e0c1c0835306aa0fe40d781c10386020c0f5809300ea11140d881f303f604140868115023a049409581310446050c115815102ae057421881c9048208fc0af824502b2072c0a98367045a06f40a28217044a04ca218c01b06d20d8c0e581bd048a085c0b2813302be08940ac814502a608b2223c1a905560bb40d982a9055a0af400d831d034206940d581810172059c05d8161039e02f406081d703be033406a80dd01ca03b411d8153088e0e5c1d2837507060de41b98309038606bc0f580fb03f2040c08581130236048c094812f026e04fc1138431024a04ac0988139028208a40a7823702ba10f40e08223028608ac0a8823902be09040b281c9048a0da40e5443d83520aac176801903660aa413a8247055a0af400d81a1034a06ac05c80bb039e02f421e836905120a4c14881cb086a09140b5817d02ea05940af823902a208c411581c502860ce41a7813b026608740968127023e045c087810703fa03fc0f780f101d2038406c80d103c6076c22481a703a6075421781d9017e0fa40f081d1033e0a8406781cd037e035c0d180df0686039c21080ef00de07b403881f500c211140d844498516112221ec1a905da093c0d98275057a006c0d581810392090411f815f02d208e40b5817502a208c411581c502860ce41a7813b026608740968127023e045c087810703fa03fc0f780f101d2038406c80d103c6076c21e842f034e092c12d81bf088606c40f981fb020a080c08681b5022a0d14107843e888709d4173844508860ebc05080af015610842118347066e02d4058818d016510be0d482ab05da093c0d982a9048e0ab415e81a1034a06ac05c80bb039e02f40e981d503b202fc0f081d1019e073406b81a301be039c07781ed01fa07d40fd81b1020a080c222810d036a028408a833b015e083c21780a9061e10e40df825d037110f60d482ab05da093c0d980070552091c15682bd034206940d580b90176073c05e8449034e074c0ea81d9017e07840e880cf039a035c0d180df01ce03bc0f680fd03ea07ec0d881050406111408681b50142045419d80af041e10bc05580a9030e10f4165843288930bb4127800b0366001c128824904960f040c38257037e11240d881f303f60414101810d036a0454107843b03220d6c1918439063201f420b80930115112617282e7088a0ebc03a840b01260222218c1a905560bb412781b3055209d412382ad057a0c9c00d81a1034a06ac0c080b90176073c05e811d041a04540868105040207ec0da80fd03e607b40d880ef05c60b94173844501ce01d4050805701be024c057805f01ae022404580ab0152013c067841b03c2076406181d3017e069c0e8824b039a068c21881c90482057c11c8449038a0d3c21c81b904ee095421e444980160944124822f046208dc114815d028208fc09c8169043605ac0ba843b03220d6c1918417063206fc12d8257078110ee1268249037209dc137825507a110c600c800704ea0944124836905260a4414581cb087a0714117823702ba058c121816b02fa0f041f48187033e102a21ec01904da09d41268017049209ac0ce834f067610e421081b9033e09bc1e883e3004e00ac014444783520aac176824f003206cc13682a9048e005c15682bd064e006c18e81a104d606740d281ab017202ec0e780bd0182075c0ef80cd01aa037407280ed01e603e40fb81010212044422380ef01ce037c06b80cf03c2076406181d3017e069c0e8824b056a07340de81a3059210f41b8839506ee0dbc1d183810862070c1b4829305220a2c0e5824502ca057c11c81510456050c09d843b042a048c08d820b0226042c08181ff03f206d40f881b105ca111403a80a100ae024c057805f01120244054804f0812103420d830f033e10ac1f4834f006e10e401c81b9005e09bc1f1443b8032000c0c1800704ea0b3c1288247049204c410e8139044605040e08229029e08c411b81c502ba0d3c0b1824302d605f41e083e9030e095c0cf81bf0686108421780ab07fe02bc15f809f07e910f60d482ab05da000c0c181b305520b3c15682bd063a06840d281ab017202ec0e780bd0182075c0ef80cd01aa037407280ed035e0fe40f58083012601d403c8077088a10041ff81b105b60b140f980b103f602cc082818d021a02d408a82f3023a049410b81330276050c21e81c306fa0dec202443d84ea0b3c15e822d045605141198225038a07041a7832b080a0b04201443183520aac176824f003206cc13682a9049a005c15682bd064e006c18e8249034209ac0ce81a50356060405c80bb039e02f406081d703be033406a80dd01ca03b407980f903ee0404084811106e20e541bb836f07460e040e481c30482057c11c81510456050c09d8133042e049408e8115021a10c410a81230236082c089810b020607fc0fc81b503e206c4172844500ea028402b8093015e017c04480910152013c204840d08360c3c0cf842b069e10e40dc827704de09541e883e3004e00ac0144439859e0d6c191841c886306a415582ed049e000c0c181b3000e0aa413a82cf04a2091c15682bd049206840d281ab017202ec0e780bd0182075c0ef80cd01aa037407280ed01e604c410e8139044605040e08229029e08c411b81c502ba0d3c11f816902d6)) (q (ReplayFast.packedGroup 2 0x6cc154831f055a0af40d081a5035602e405d81cf017a111c1b08365056209fc22081a702be074c0ac81d902a6078406780d701be039c07780f501f607e4081810b0226046c0918129086e04bc0e38137085a04fa223c1a905560bb40d982a9063e0ab415e801b063a06840d281ab030202e405d81cf017a) (ReplayFast.packedGroup 0 0xd482ab05da)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x80001080000000000202200580004880a000298000020050020a1144a000228 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80001080000000000202200580004880a000298000020050020a1144a000228 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x4740a58125028a085c112813288670aac17682af03660aa413a8247055a0af418e81a7034206940d580b9088a0ce416482e3038a068c0d88233039a052c0e88145017e075406481e1019e035c06f80e701de03d40f981fb020a043408a811d024a10cc099813b044a050c0e0822b0656070a219c2ed056e0acc0d9812d042e049c0de811f0612045c0d7810f03da041c0fe81f4888b0c7c00d818102ce058411d8159038e057c1cd83a9048205940e4824506d2072a21bc26d001e005c135819d032a09cc21b839305120a4c14882a1051e0f8c1f4802f007200da21bc2ed056e06cc13a831f055a006c0c0816702c210dc0de83f9042a020c098809300ea1114219833905c607140d881f303f604140868115023a049410b81330276050c1158233047605640e3815f073609040e444338006060c16783ff08020b141ac80b1086602d421f4445863e006c0c0839906aa0cac0e481c703820904111815f028608e40a8822a886f0aac1768003055e060c0d9800704da0aa418f82470012005c15682bd0036069c0d0826b033a06940d58181017202ec0e780bd03a6031c0ef80cd01aa03740728397074a0e0c1bc81c9038e09040af823902a210dc1158143027604cc0968127023e045c087810703fa111421d8443046e063c12c815d047e09140b481cb02f605c414a82a507c60d5c165843500ea02840308093015e01c40448091014e02a40348431016a10fc058844903f603f40f981ed036203bc0f382e505ce039c06f80d7019e078406481d5017e07440e681a305860fd40c384410856103417581ad04c20f22224c24f0006060c0828203021a06d408a8209041e06dc0dc82f70646103a222c2ed0006060c0d982cf057a0c9c0e0841b0446013c098805f0256015c0928401023a0b9408a81b1021a07cc08281fa88870bb40d9800704da09d400b801b04d6067421d823702ba08fc1228169039605ec0bb817f02e20a54152844307c6061c1ab82cb086a01d40508061012602bc0388089012202ac054806700da10c405a843f0162111c22281c5085608c41148141027204c40958125023a0454086810503f607cc0d882e505ce102a222c24f04ea0b3c1288001069e111417282e708120cdc16f841f080a0fb419d8341036a06dc10082090219111e135826304be0faa222c2ed036609d400b801304d606740d8842903e6108c0fd819906a204141f5810d053208240db443b85da000c0c181b3059e053c21d822900a2050402f813900ae04c4200812b05ca04940d8811d03e604540fd810d0209110e15582ed055e06cc13682a904ea005c15682bd034e0684135819d034a06ac05c80bb039e02f40e980c703be033406a80dd01ca0a5415283d507c60a641ab82cb086a01d40508093015e022404880a9086202d421f80b10882071421582310452050409c81310256049408e8115021a04140fd80fd03e607b40d881e705ca0b9c20682eb035a09841e44441869e110221ac003030609b4167826b07fe10d41698261079111061278003030609b4167826b058a0ffc03a80a1012602bc0428089012202ac054841d088209841e48443036e0824103810d041e08040dc83230369110e0028275002e06140ce8351083e108c1a0842907f60b9417382eb08111106155800505da093c15781b3055209d415682bd034e06840c281a5035602e405d81cf017a074c06381df019a035406e80e50882083c0dc8323036a080c10081fb021a03f40f9820903da06c40db81e705ca0b9c1a881ad083e0bac1a083fb08111106155800505da0abc0d982a904ea005c15682bd034e06840c2819d034a06ac05c80bb039e02f40e980c703be033406a80dd01ca0454103810d036e04141a881fb083e108c07e8341085207b41fd82e505ce079c20482eb035910fe0c680b2887b093c13a82cf042a085c0988125027204741068141022a06e4114810d046208040e281b5069e0c8c20e443b849e09d4167814f045e08a40e28141069e04e4098812b024a04741068115037204341ad8201083a0c8c0da442f82d210bc11f8369039110e60018183059e0b941d78401081a01d40498088886f0bb40d9827506720b8c0e281b1046207cc11481fb0282041409c810d026204540958125023910d61558003055e060c15482cf055a0af40d381a1034a06ac05c80bb039e02f40e980c703be033406a80dd01ca0ffc20082d305ca06b40d881e703ea07b2219c2ed056e000c0c181b304ea0b3c18f82ad003606040de83f9042a020c098809300ea01f403d8433038e0e6c1a981c903820904111815f028605641158153046608b40e2814506720894200813305ca085c0d8812503e604740fd8115021a0412219c2ed057a0c9c00d818102ce058411d8153045a051409e81350432049c21881c10836088c1cd8143039208ac120815102be08e2218c24f059e0cc420e8325064206e40da820f04020454086442f863e0e8c1c081cb038e090c11b816302b910b615582ed049e000c1578183056606cc15482cf055a0af419381a7034206940d580b90176073c05e81d3018e077c06680d501ba039407681af03d603ec0f981f90362040c10082e305ca042c0da8401022601d402b811b041a024c02f81230372020c045804f02520fe410d837507060de41b981bf08360c641ad8323082d) (ReplayFast.packedGroup 6 0x73c05e81d3018e077c06680d501ba039407680f301f207dc0808109022210cc22280f503d603bc0d780e706e20e541b783a306120dac06f81bd01ae033c0f080c903aa02fc0e881cd034610f40fc81f103620b9420080750142018404980af00e202240408087012202ac054806d08a61024206819f08560d3c20282f305f202d420f843f01620d4422382150246046c10581130372042c1ad81ff083a0c8c0da44478556001417682b7049e0abc15981b304da0aa4167831f0002005c15682bd00360c740d3824903420614135819d034a06ac05c80bb039e02f40e980c703be033406a80dd01ca03b407980f903ee11140f581af072a0ddc1b783a307020c241b681c3089e071c0de815f047205441158143027604cc10b8125023a04c410e8139037e05041398229029e08dc0ae842f02f605fc1f1829306ae0724203841d047e0fdc1228323039606d414a81ff088e042c10381b6887b0aac15b824f00060abc0c182b3055209d4167831f048e0ab415e831d034e06840d281ab017202ec0e780bd03a6031c0ef80cd01aa037407280ed0866111407a81eb01de06bc073839506ee0e8c1c0830901be070c22781c7037a035c0af80cf047207840a880c9045607540a180bf0276074409981cd042e068c092811d022a04340818201021606d4089811b041a048c0dc821506b60c8c098843d027201440a0805f0452016c02b823107fe0714178833b081d111617681b3063e0c742228153086603ec0fc81030216044c08d8123025204bc09b813f0886070c1168227028a04f409a844906a6071c218844b087608dc0ae8163089a06c40f981fb020a043408a811d024a04ac0988439027208a40a0444d85da000c0c181b304ea0b3c21982e505ce100403a80a1012602bc0418089015602a4226844f02be08e40a8822b028604ec099843708a2114c1b88455038a08c41148141027204c40958125023a0454086810503f610b222ac27508660d3c1d7842108460d1c19b80b5016210fa229c43308120eb4206445188a208740df4437856e0064136801704d606742198273086e0dc4184842f081a06f40bd819f087a0d5c1f14437856610dc0d74451856e093c1598275059e04ac10a8125037a04741068309022a06e40d78437021a0d6c0df8201043606d409c832302821074114834f04620712225c2ab05da0adc12780190006002c1578183056606cc13682a904ea09341678247002e0ab415e81a704920684135819d034a06ac05c8433032209dc137844b0256085409281bd023a0e941848115089e06bc086815f020a080411c81fb036a03f40f981ed036203bc17280e70802037c050806101ae02bc03880cf015601a40f080c903aa02fc0e881cd0346114422081c5069e0cec210819f07c605ec01481690056009c1e8828d04ba07240df823f0436057409c82370282053c1144441849a09241178231046e08a40ae814102c604e4220821b039206fc11f825d02d205d41e844518006060c1238433061e0c4c1f983f505e60b0c05a80b1087d112e0988139028208a40a7823702ba112c0b1443185da0adc1278003030606cc16782ad08660e5c1ca838f072206f41fc82190106049c049811f00ea01f408b83ff0802107408782c505ca02c40d8843f03e602d40fd8321040606d221cc2b70006060c1678433089610e411c815f089e0e9422681bd01060864049812700ea01f41ff8401058a0d640588431016a10fa21cc2ed056e093c0018183056606cc13a82cf02a208c411581c502860d3c09d8133043a04b410b8127037a047c1078309022e06e40d78437021e0d6c0df8439036207cc0fd8203036a0d1418c8323083a104c028805f00b510e6001818304ea0b3c21982e505ce0ebc21c8401014202bc05580a9084610c419b80b5016210fa227c01b030209040b281c9048a0da40e5444b85da093c00c800b036609b413a82cf04a2000400b801b04d606740c08433032209dc137844b00ea02840308093015e01c404180ab00ce01b422684410392090411f815f048a05a411c81cb02f6054411883e3045607140cf82a502860d3c2108423027604cc10e812d037e049c1a383450686047c05a81b507da045c21f810f0162080c19a81fb080a07cc17381b0889b0ab41d283a307f1112e17682b7049e000c0c181b3059e0ab421983ff08020b141ac82e5016206c421f81f3016a07ec198844b074a0e8c0de83f90432020c0938093023e01f408b841d021e0c8410181b48897093c00c826d04ea0b3c00b801b04d606740c0843308820724120823f02be09140b48239039605ec0a8823107c608ac0e2819f054a050c09d8133043a04b40df8127068e047c210811700ba043c02f820300a206d4190841c888309341248369051a072c1e881750485112617682b70006060c0d982cf063e006c0c0843303820894099843508020b940d881f303f604140868115023a04940958217026206f41118397074a0e0c0a181c70456054411c815f048205940e4824506d2072a21ac2ed055a0af4193807500ae024c02f8083009e106c1c1838107f1110e17682b70006060c0d98275059e0ab4222843306fe0df41bb837906f60cac0de83f90382020c049807500f201fc1ff8401058a0b6c17280b1080a06c421f81f3016a07ec17d8105083e04340e281150466)) (q (ReplayFast.packedGroup 4 0x8e40f080c903aa02fc0e881cd0346053c1188237038a05741a78343085e05ec1f1819f08420174037805f00e20134030840507fe0bcc16280b5016210fa220c2ab05da0adc15782b303660aa413a824d063e0ab415e831d034e09240d081a5035602e405d81cf017a074c06381df019a035406e80e501da03cc07c81f7020204240888119024211140f581af072a0ddc1d183810612070c22781c7037a057c1098239025e054409b822b027e050c113813b088207141a784470236048c10a8131043a04e40df814104ba08a41e8814f02ea08dc217815c888f0aac00282ed056e093c00c8003055e060c15981b304da0aa413a824d059e0c7c1238001002e0ab415e831d0026069c12481a1030a09ac0ce81a5035602e405d81cf017a074c06381df019a035406e80e501da03cc07c81f702020424219844501ea07ac07781af01ce0dc41b783a306da037c06b80cf03c203240ea80bf03a207340d18113040a042c08181ff03f206d40f8833b03620b9420080750142024c05780890102021c05380ab081a0fdc20f819f080e06641f1835d00520084207802b00460bdc013801d003e06dc1e8828d07ce0a5414b83ea887b0aac17682b7049e006400182af03060acc0d982a904ea0b3c1238017055a0af40d381a1033a06940d580b90176) (q (ReplayFast.packedGroup 3 0x8540d8812303e2046c0fc81130216040a21ec2ab05da0adc001800b055e060c15981b305520b3c15682bd063a069c0d081a5035602e405d81cf017a074c06381df019a035406e80e501da03cc219844503d606bc1b8837706de0c240e181bd087a064413b826f088210bc1148141027204c410a81230236044c085810303f207c40d882e508a61004044809300e910be155801900060abc0c182b304da0aa413a82cf063e091c00b82ad057a069c0d0826b033a06940d580b90176073c05e81d3018e077c06680d501ba03940768433088a03d40f580ef035e039c1ca836f07460e041b580df089e071c06b815f019e) (ReplayFast.packedGroup 2 0xaac17682b700060abc0c182b303660aa4167831f055a0af418e81a7034206940d580b90176073c05e81d3018e077c06680d501ba039407680f3086611140f581af072a0ddc1d183810612070c22781c7037a057c11c81510456050c21e81c1086a088c200813105ca))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x80001080000000000202200580004880a000298000020050020a1048a000228 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80001080000000000202200580004880a000298000020050020a1048a000228 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x71417483b308191106183831f05b20bb418e81b3085e110415d8433036207c421e81f9061a040c08581130236048c22281af086e06f41b1843f03e607ec082810d022a0474092812b026204e40a08435029e10ec0e1822b028610e411181c706a60702222c307063e0c742178361057206f410a81310272050421a814f0876070c11581430872088c0e383530381110616c82ad05520af415581a10356069405c80bb039e02f406080c503ba032c06980db01c603ac07981e901da06bc07282b101ba069c06a81d3019a077c0634439860e000c16c827500320ab413581cb05520bb415e824f059e0aac00d801704da060c122819d034206cc0d581a502ca02e40af80bb039e02f406080c503ba032c06980db01c603ac2168133025a049c08f8117021e08e421c81af03d207c40fc81030216044c08d8123086e06f41b1843f03e607ec1018105036a043408a820f023a04940958131043a04e411181bf028207041398435029e08c411b81c502ba0cec1a78163047e090c0e4817b0722110405a844301620b141ff80a1015e02ac0548421083a067c19183e304ee06e2221c18d016511061238003059e060c179832107e21074034807100c910de17681b3085a04cc10b8215024a087408e81bf022a10dc086810503f510e6183800304ea0ab412481cb05520bb415e824f059e0aac00d826d030609140d081b30356069405c80bb039e02f4216813305020d8415c82b104fe06f40d3821703a60494063811d03be0454066810d01aa037407280ed01e607c40fc81030402042c0da8113023608340918215026204e41118141038210d40a78231046e07140ae833b069e058c11f8243039205bc1c883c704ee06e4191841d00a2017c02d8057081e0bc41ff443d860e0c7c123800305b209d4156824903960aa417682bd049e0b3c155801b063a09b40c18245034206cc0d581a502ca02e40af80bb039e02f42168133085e10f40fd81f3087e06f410b8125023a04540868439035e0a041b082b104fe069c0e980c703be033406a80dd01ca03b407981f103f2040c100810b036a044c08d820d024608540988139028210d40a7843b038608ac0a1822303820d4c0e38239046e08c40ae81c502c608fc19d834f048607241fa816f072201a41e3807104ee01940dc8323083910e615682a905da0af415581a1036606ac0d280b90176073c05e80c1018a077406580d301b6038c07581e903e207e4081810b0226046c21c8122887f0b6415682a9057a0aac0d081ab034a02e405d81cf017a0ad415c81a7035e074c0f580c701da077c07280cd01ba035221ec307063e091c00182750396093c167801b063a060c122816502be10b4099812d024e047c08b810f085e080c08281b5021a045408e81250256085c09881bd02720d8c0a08435029e10ec0e1822b0286088c0e08353038e08dc11c815d046208fc0e281c906760d3c1c883f500d201c4030806507fe10741628321016202d40c680b288770c7c0e5801b048a0e641aa81c9038e08fc0ae823688730c1c18f8247001a000c156824903960aa415e824f059e0aac18e8183049a06840d581a5017202ec0e780bd085a04cc21781f303d603b407280dd01aa03340ef80c703a6069c15a81bd042e10dc10a81250262087408e820d027206fc08a8141021a10d4100814f036a0c4c1fa8069013e01c40578061014e0ffc16282f10162105420780b303260c640c681b9016a09dc12a832107a207040ba82230486050c0b1822b02ba070c11b8355038d10ce1708432886f0c7c156824904a2072c15482ed057a0aac18e81a1036606ac0d280b90176073c05e842f03e207cc0fc81eb020603b408580e50226037408d80d50246033410a81df0262031c09c81d30282069c125825b04ae0f040b5824302c6057421a814f046e071c1a983550382070c111822b028510d618e81490452050c0e1822306560702219c24700060b3c0c182e705ca1004030807500e2024c034808907de102417982e9016a02c40c680b2885f0c1c18f824705b209d4156826b03960aa417682bd0556006c00b826d048a06740d081b3035606940b280b902be02ec0ac81cf017a030406281dd0196034c06d80e301d610b40998151046608e40ab81c5038e057419c839b02c608fc12181c902f605ac0be829305220d841b181af037a07a410b80f9024a07dc08e8115021a04140fd80fd03da03bc07380df01ae033c0f080c9086202fc0e881cd03460aec21782a104e60f8a218c003000e00641248251057a0b3c0c181ab03aa030c0d380c704960a2c1e081df07d2061c066819f01aa037407280ed03d607cc0d882e705ca1004205807501260222217c247000609d400c82ad05520bb415e82cf0556060c0d081b30356069405c80bb039e02f4216842f086206c40f881f303f207ac08180ed0216039408980dd0236035409180cd042a077c10e80c7037e074c18681a707ea092c1458069013e0fa403880af033e0184055842107fe0d3416280b5016206340594431848e000c167818305ca0b8420083f500c201c4034442f849e10b41a1833b037e06d410e81ff042a042c091811b022510b618f81cb00360c74122816502be05640a9842d02a208e40e3835306aa07040e18225045a0512216c14b028a0c7409d822502860704115832b0385) (ReplayFast.packedGroup 4 0x4140868115023a04940958131044610d40a1814f045610ec0e14431863e072c17682bd063a06cc0d5842d026610bc10b8215024a04c408e8223086a04540a1814f021a08ac08281c303f60e641aa843b01fa071c149829103da08dc077815d01ce058c06f824301ae05ac0be80cf086207840644443860e0c7c0e582ed003609140d9816502be10b409983530656071c11c8443087a06f410b8433024a07ec08e8105022a043221bc307063e072c176801b063a09140d9816502be10b4099842f06c20ae40de8217042a0494098811d027204540a0810d086a04140a781fb0876070c1158143044607041a981c7047210ca222c2d9057a06ac07a81eb01de06bc07382b101be069c06b81d5019e07840644433860e000c16c827505da0b3c0c181b301f607cc0fc81b102060b9c172810b0802044c03a811b0126048c0478089042a10942198131076604e40e28141046210d221ec2d9057a06ac15a82b9034e06bc0ea81ed019203bc0f080e7019e037c06b443388160b742064443860e000c16c827505da093c1678183036610b4099812d024e047c08b810f020e07f40fa80fd036207ec17382e50406041420081b5021a028403a8115015e024c08e80a9011e0224092842502560e441c78131083a04e41908141016a10d422182310162)) (q (ReplayFast.packedGroup 2 0x33409280d5023a037408a80e5021a03b4082844503f607ca217c307048e0b6415682a905da0af4155831d034206cc0d581a5017210bc22081a3039a074405f80c3018e077c06680d501ba0394076844501f607e4081810b0226046c0918129025e10dc0d78443038208840a08431037a0d8c21e80fd03f6) (q (ReplayFast.packedGroup 1 0xbb415e82ab034206cc0d581a5017210b4099812d024e047c08b810f020e07f421782c905c6068c0d881cd03ea074405f80c3087a031c0de81df042e) (ReplayFast.packedGroup 0 0xc1c12382ad0552))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x480001080000000000202200980004884a00029800002005002021140a000228 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x480001080000000000202200980004884a00029800002005002021140a000228 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
set_option maxRecDepth 65536 in
private def pr_13 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x28405780ab015210e4210841d00520ed4191802b037e06e4013827304b609dc1e84449860e091c00182d904ea0d9c1b482ad05520af412781bd06ca0aac00d8183034206ac0d781a5030202e421d843103d603b407280dd01aa03340ef80c7018602fc0e881cd03460aec0b2824102d207240b58391088211240da8201021a045408e8125042e087c0df830d06860ed41fa8421013e02bc0554449860e091c00182d904ea0d9c00382ad0492094415482bd037a0d9416782ab030606840d581af034a02e421681a7049610ec21881eb01da039406e80d5019a077c06380c3017e07440e681a305760cec22383ff014201840578071015602a40348421083a0fd41da8323030e06fc1e0821f04aa085c0dc81250419111e001824f059e060c16282f1016202cc0c680b506421074207805100be016a221c30706ce06f4099821d042e110c092820c888b0c1c18f824705b20d9c1b482ad05520af412781bd06ca0aac0d081ab035e069405c843103d603b407280dd01aa03340ef80c7018602fc0e881cd034608941118133043a050c10b822b024a054408e820d02ae04540ae810d040206d419d844302d2059411f815f039208e41cd81c68887091c006800305b20ab412482a9057a093c1b282cf0556060c12681a1035606bc0d280b9085a069c21d843103d603b407280dd01aa03340ef80c7018602fc0e881cd03460aec0ba816b088206fc18683f500d2027c03880af00c2029c1ff82f1082a064c18c81b904ee09541e84433848e000c16c82ad05520af41b282cf0556060c0d081ab035e069405c843b086207ac07680e501ba035406681df018e030c05f81d1039a068c15d82e705ca0b84200806100ea01c4049806901120fd4204833d05d202d4058818d016510c6183800304ea0d9c1b4832705da0af412781bd059e0c740c181b3087603ec0fc81030216044c08d8123042a04c409c8141086204cc10e8217024a04741068115021a041410081fb036a07cc0d882e705ca1004050805700ea02bc02f8093009e023c04484330382088c0a18149029e10fc0e28443037e11040b58169085e070c20d822b073605440e48157047e0572221c43b075e0c4420544418492094421681a70496095c12d83c0887f0c7421a8233046208ac21e81c288670c1c18f82d9001609d4124831d049a10b40d3843b06a60cac0e381c3084a08a41c8838f086609bc0c8827704aa0f440ba802702d200ac0b2802902be10e411c8231038910c6183831f000609d41b3836905da06f4167801b063a060c0d98181086a054c21d813b028610dc0a88233038a10f40e18431045a071c0a28239027a08940af8135038205941208219069e05a40e4812702f60e241c8811f022e043c21f81fb03e606c417283b3080201d4049808908160b74206443f860e000c1b3824f037a0b3c0c1843b020a080c08681b5022a04741078125042e087c21c80af01420ffc16282f1016202cc0c680b5067e0c84207841d00b6017c028443d863e0da400d818107320d540e481c70482057c11c443b860e091c16c827506ce0ab415482ed057a06f41b282ab034206cc0d581af034a02e421a82c905c60ce40d181b1038a073411981d1017e030c06381df019a035406e80e501da07ac0f981fb020a043408a811d024a085c099813b086e050a21ac31f06d2006c0c0816702c2056411d815f038e09041cd81c8885b0c1c18f82d904ea0d9c15682a905da0af40de83650556006c0d081b3035606bc0d281810172059c05d8161039e02f40e980c703be033406a80dd01ca03b40f580fb03f2040c08581130236048c10a81310272050421681c70476054c21a82e3067206c40e281f3046607ec082810d022a04740928217026604ec21b8142886b0c1c001827506ce0da4176824f037a0b3c00d831d030606cc0c0843503f604140868115023a049410b81330276050c21b8151046608e40e2815f02ca09040b481c902f60e640e1822d028a04f41128135043e070410c8391071e049c08f820f022e043c10181b5087202bc05083ff058a0bc405880b3031a02d419f8321081e107402d805f00a110e613a801904d60b3c00b826d033a02ac054841d064606e4137827707c6067c1528421068a06fa21bc31d029608ac0a281c3044a0cac0e04435848e000c16c82ad05520af41b282cf0556060c0d081ab035e069405c80fd03e607b40d880ef05ce0b94073840101be018403a80d700e2024c06780690112078406481d5017e07440e681a305760b841f7840905e60ba405a80b1031a02ca216c307048e000c16c827506ce0da415682a905da0af412781bd06ca0b3c155801b063a060c0d081b3035606bc0d2818101720e6c1a98355039207040e18241044608a4218815f028604cc0ac842d042e07140928339023a04540868105040207ec0da80fd03e607b40d880ef05ca039c20080df00c2035c03880cf00d2078406481d5017e07440e681a305760b8419d83f48867000c19382ed057a093c167818303660474106811503720434082820103f606d40f981b105c60b9420080a100ae02bc02f80a9009e106c1c8838f06461072218c369003606041cd835303920704120822502be05140ac8153045910be18f836907320d540e481c7047e057411b442d863e0c741188233047208ac0e383550385) (q (ReplayFast.packedGroup 4 0x10ec0d881f103f2040c100810b036a044c08d8123042a04c410e8139044605040e083530656071c0e18229046208e40af816502d205ac2218441062606fa21dc24700060b6415682a9057a0d9416782ab030606840d581af034a02e421d843103d603b407280dd01aa03340ef80c7018602fc0e881cd03460aec17382e505c21004030807500e2024c034808907de102417982e9016a02c40c680b2887f09d421981c5087e0522219c307048e0b641b382ad05520bb415e824f037a0d94155831d034206cc0d581af034a02e405d81cf017a030406281dd0196034c06d80e301d607a421881eb01da039406e80d5019a077c06380c3017e07440e681a3086606c40f881f90206042c089811b024608540988139028210b40e1832b087a07040a882230286052421b814f02660874217821702d204940b5811d088204540df810d0686080422181b4885b0c1c18f824700060b6413a836706d20ab412482a9057a093c0de8365059e0aac0c1824d034206ac0d781a5017210b40d3843502a610ec21881eb01da039406e80d5019a077c06380c3017e07440e681a3045a08a40a2814f027a11140e08353069e071c11b815d0892057c11c81510456050c09d8133043a085c092811d041a04540868201036a0cec2218169047e07241c8844707fe) (ReplayFast.packedGroup 2 0x307063e091c16c827506ce0ab415482ed057a093c0de836505560c740d081b3035606bc0d280b90176073c05e80c1018a077406580d301b6038c07581e9086207ac07680e501ba035406681df018e030c05f81d1039a068c21981c5087e050c09d8133042e049408e8115021a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_13 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_13).2 = 0x480001080000000000202200980004888a00029800002005002021040a000228 := by rfl
theorem last_13 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x480001080000000000202200980004888a00029800002005002021040a000228 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_13 ok_13
set_option maxRecDepth 65536 in
private def pr_14 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x77c06680d501ba039407681eb01f607e4081810b0226046c0918215085e087411c81bf02be096c0b283c102d605a2219c307063e091c00182d904ea0ea41d58019055a09ac15482ed057a0b3c155801b063a005c13683a7030606740e381a1036606ac0d28181038602e40b380bb02c2073c11d80bd03a6031c0ef80cd01aa037407280ed01e610cc165827f035e07ac21a843901f606c40fc839d05ce0b9421881030802067c1dc810b00ea071408980930466046c044822b024610240a1812905c20c4409d812f034604cc09b81cd027e074411380bf045e075411b80c902ba078406780d701be039c07781ed01fa07ec082810d022a0474092812b042e08740de81bf06c609cc0e483e3047e05ec0b44433860e0c7c12382d907520eac15682a905da0af4155831d074e071c0d081b3035606940e180b9086606bc1408361057210b40e481bd02be08e40a8822b028604ec0998217024a047408a810d020a07ec21d82c905c6068c0d881cd03e6074407a80bf01de075407380c901be078406b80ce88770c7c123800304ea0ea4156824905520bb415e824f059e0aac18e826d074e060c0e381a1036606ac0d281c3017210ec0fc81030402042c0da8113023608340918215085e04c407a8139044603bc0a081c101ce08a406f814f0462035c11b81c5019e05741a781e1047e03240b481d502de02fc1e381d106ae09dc0e681b903460c8c19d841d00a2017c02d8057081e0bc41ff443b848e000c15682a9057a0b3c1558183034206ac0d280b901f607c407a81b101de0e7417382e501ce100406f807501ae024c067808903c2102406482e103aa068c05f81d1039910ce183831f048e000c13a83a907560064156826b05520bb415e82cf0556006c18e801704da0e9c0c1819d038e06840d981ab034a06040e180b902ce058411d81eb01f607e4081810b0226046c0918129025e04dc09f822708660b3421a843903620e7417382e5086210040cf83b900ea0714049822f0466022411b822b081205740a182e1062204ec0d18133039a074405f81d50192078406780d701be039c07781ed01fa07ec082810d022a0474092812b042e08740de81bf06c609cc0e483e3047e05ec0b44439860e0c7c123800304ea0ea41d582ad05520bb415e824f059e0aac00d831d074e060c0e381a1036606ac0d28181038602e40b381610476054c1168145027a04d40f981fb020a043408a811d024a04ac0988139028208a40a7823702ba10e40a1822b02a208cc11c81c502be05941208169039205ec1b181bd0432085c093821f0266047c21b8225022e0704087834f020e080c0fe81b503ea07b407780e701be035c06781e10192075405f81d1039a068c19d82bb084202ac05780a1013e0ffc1f882c505e602c405a818d016510e6183831f048e000c13a83a907560ab415482ed057a093c16782ab0036060c0e381a1036606ac0d28181017204ec1118133043a07040968217024e06f408f8363022e07240878241047e041c101815f02d207f40da823902f607d411881ed038a03bc1a780e701be035c06781e10192075405f81d1039a068c19d82bb086e108405580af0142027c1ff83f1058a0bcc05880b5031a02ca21bc01904d6005c136819d033e0eec1f18273037d10d618f824704ea0ea415682a905da0af4155801b063a0e9c0e381a1036606ac0d28181038602e40b3816104760b241718339034606c40e281cd0466074411580bf0286075409d80c90266078409680cf024e035c08f80df022e039c08780ef020e07b40fe81f488670c1c18f824707520eac15682a905da0af4155831d074e071c0d081b3035606940e180b9085a057c11c81510456050c09d8133025a049c08f8117021e041c0fe842f037a0d8c0e4843305920b8c0d181b1039a07d40e881ed017e03bc0ea80e70192037c0f080d7019d10ce123800304ea0ab415482ed057a0b3c155831d074e060c0d081b3035606940e180b9086607141188229028204e4098812b024a047408a810d020a07ec07e81f303da06c4077839d05ce0b94073840101be01d406b8093019e02240f0840901920b840ea81a3017e07440e64433863e091c00183a900320ab413582a905da0af412782cf05560c7400b826d074e060c0ce81c7034206cc0d581a5038602e4219819f07720eec0d881f303ea07ec0f68203020a03bc0da810d01ce045406f820f023a035c09280cf02560784098821d019204e411181bf03aa05040e08273017e08a41a781d1029e073411b81a302ba0cec11f816902f60f8c1ab827703720c8c20e805100be016c02b840f05e20ffa219c31f048e09d41d482ad04920aa417682bd049e0b3c155831d04da0e9c0e381a1036606ac0d281c3017210c40d881f303ea07ec0f68203020a03bc0da810d01ce045406f820f023a035c09280cf0256078409880c90272088c0ea8141038202fc114834f03a2053c0e682370346057419d823f084205a402e816f00be0f1c028835704ee107419181b88863000c1678183073a0b9c172840d080202240498074885f000c13a82ed059e0c741d381830366070c10a82170262049409c811d02820454114810d046204140e281fb067207cc0d883b9073a0b9c172840d080202240498074885b0eac124801b04da06040b2824102d207240b78293078d) (q (ReplayFast.packedGroup 5 0x91c16c827507520ab415482ed057a0aac00d831d074e071c0d081b3035606940c081c30172059c0b0823b0866069c15a82b1037a06bc21882c905c60ce40d181b1038a073411981d1045602fc0a180c30276031c09981df042e033409280d5023a037408a80e5021a03b408281eb03f607ca218c307063e091c00182d904ea0ea41d5800700320ab4124825105520bb415e824f059e0aac00d831d074e060c12681c7034206cc0d581a50302070c05c8167017605840e7823b017a054c060822d018a05140ee813d019604d406980db01c603ac21981a7056a0ac412581bd035e08640f48127023e045c0878431036207c40fc81030216044c08d8123042a04c409c81410452053c11b815d085e050c1158151046608e40e2815f02ca0904216816903920b2c0ba816b02fa0a4414583e90782067c1508187086a068c0e681d1017e030c06381df019a035406e80e501da07ac0f981fb020a080c08681b5022a04741078125042e087c09981bf044a0d140e0834f08420174055805f015e014405083ff058a02c4059818d016a0c8420e835b037209bc1e84435860e0c7c123800304ea0ea4127801b063a0e9c0c181c70302070c0b381610476054c1168145027a10cc0d382b5037a0aec21a81b50402043408a811d024a085c10f8133037e08941a181c107ea0d3c04f8421015e02aa21ac24700060ea419382ed057a0b3c1d3818306760fd4034805500e2017c030804f07fe10d420d442f860e0c7c123800305b209d41d483ab000e0064156824904a20aa417682bd049e0b3c1558183038e06840d981ab034a02e421981a7056a0ac412581bd035e04ec1118133043a070410b8125023a04540868105040207ec0da81f303d603b407280dd01aa03340ef80c7018602fc0e881cd03460aec217815f047208c40e2834f067610d41ff80a100c202bc03880ab00d210841fa819f0776061c0df825b078205ac0b4823f03920a4c148843707d200bc01c8036886b091c001824f03060b1417880b10166063405a832105e6103c1f880a7015e027a217c24700060eac003824904a2093c167801b0306060421981a704960594120842d02d20724165816b02fa0a4414583e907820a840c381bf06260fd4034809f00e202bc03080a707fe0b1417880b1081e02cc19080b5031910c6183831f048e000c16c82750752001c156824904a20aa417682bd059e0aac00d831d074e060c0e381a1036606ac0d28181038602e40b38161047610cc0d382b50562092c0de81af073a0b9c172843108020ee403a81c5012608cc044822b0812050c0c382e1062204ec0d18133039a074405f80c3018e) (ReplayFast.packedGroup 0 0x307063e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_14 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_14).2 = 0x880001080000000000202200980004880a00029800002005002021140a000228 := by rfl
theorem last_14 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x880001080000000000202200980004880a00029800002005002021140a000228 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_14 ok_14
set_option maxRecDepth 65536 in
private def pr_15 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 4 0xd9c1d483ab06d20ab419382a905da0af412781bd06ca0b3c0e482ab00360c741d38183038e06840d981ab035e06940c081c30172090405d815f039e08e405e8151018208ac062814303ba04ec065813301a6085c06d812501c60474075811503d2043421882e5036207c40fc8201085e06d41fa806900aa027c038805f015e018402780a707fe106c16282f10162103c0598321016a0632218c24700060b6415682a905da0af41b282cf0556060c0d081b3035606bc0d280b90176073c05e80c1018a077406580d301b6038c07581e90802018403a8071012601a404483f5085e07e40f881b1073a0b9c204442f860e0c7c13a836707520eac1b4824f037a072400d831d074e071c0c081c30482057c11c81510456050c09d8133042e049408e8115021a080408181b502160cec08981c5023608c40918229042a050409c8130885b0c1c18f824700060b641b383a907560da415682a905da0af40de8365059e0724155801b063a0e9c0c181c7034206cc0d581af034a06040e180b9048202ec0af81cf047202f40a8822b028604ec0998217024a047408a810d020a07ec07e81ed01de039c06f80d7019e078406481d303aa031c05f81df03a203340e680d50346037416480e501da07ac0f981b1073a0b9c17282e10802102403a80930111) (ReplayFast.packedGroup 3 0x10b40d181cd03a202fc06180c703be033406a80dd01ca03b40f581f301f606c40fc839d05c60b9c17281030802042c03a81130126046c0448123081a08541dc8131038a04e41188229028110b6183831f05b20d9c1d483ab000e0da4156824904a20aa417682bd037a0d940e482ab00360c741d381c7034206cc0d581af034a06040e180b9048202ec0af81cf047202f40a880c1045603140a181dd0276032c06980db01c603ac0f4842d034e092c16482bb0862061c18682e1036207c40fc81030216044c08d8123042a04c410e8139037e050412d82290782053c0b5823702d208fc0ae4431860e0c7c123800305b2)) (q (ReplayFast.packedGroup 1 0xd9416781c90556006c18e83a70306071c0d081b3035606bc0d28181038602e4120815f047205441158143027604cc10b8125023a0454086810503f6) (ReplayFast.packedGroup 0 0x183831f048e000c16c827506ce0ea41d58369055a0aa417682bd037a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_15 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_15).2 = 0x880001080000000000202200980004888a00028800002005002021040a000228 := by rfl
theorem last_15 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x880001080000000000202200980004888a00028800002005002021040a000228 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_15 ok_15
set_option maxRecDepth 65536 in
private def pr_16 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x7ec0a18105027604340998115042e049408e443185560bb418382b7049e006400181bd055e060c15981b304da0aa416c8275059e0c7c00b82ad057a0c740d381a104d606740d781a5035602e405d81cf017a074c06381df019a035406e80e501da07ac07d81f90206042c0898431087610b40e1843d086e0e6c1c4838f0722071c21c81c5046608c411582390286057c09d8165026605a410b817b024a04741068115021a041410081fb036a07cc0d882e5080201d40508093015e0224054841d06420c8c05a81b9086a09dc13780b107c60ba40cf840c88730aac1768307056e093c00c8003037a0abc0c182b3036609b415482d904ea0b3c1238017055a0af418e81a7034209ac0ce81af034a06ac05c80bb039e02f40e980c703be033406a80dd01ca03b40f5843b02a610b40e1822d028a04f409a8219024e047c08b810f020e07f421c80b5086a02c416283ff00ea028404980af011202ac054841d086606c40f981f503f607b4082820301de04340da80e7022a0c8c06f811d041e06e406b812504ee09bc067821703c204cc064813b03aa050c05f822b03a205440e682390346057c19d8165084205a40cf817b07c510ce17282e90766103221cc2d9059e0af4216818b016e062421c80470142018402580af00e20114054806d083a0bd420282c1080510e615582ed060e0adc1278003037a0abc0c182b303660aa416c82cf055a0af418e81a7034206bc0d281ab017202ec0e780bd03a6031c0ef80cd01aa037407280ed03d610ec0a9842d038608b40a2813d026a0864093811f022e043c1ff840105e20b940d881f303f6080c0da8321067e1074207805100be016a216c32b085a070221ec307056e000c0de818304ea0b3c18f801b063a060421d8153038608b40a2813d086e0d4c0e3843d038a0d3c21c810d022a047409282170266087c09d81430456054411c815f0482059421981c902d20a4c0bd843f088202c421a80b5088606fc1a3842100ba01bc02f807100a20134030840106b20b6c20e842f05ea0b04202444384da005c135819d04e60a841f144418006060c13a82cf058a0e7c1ff8423014202bc055443f803209b400b826b033a067c1dd83e304e606fa21cc2ab05da0c1c00182af03060acc0d982a905b20b3c15682bd034e06840d781a5035602e405d81cf017a074c06381df019a035406e80e501da07ac082843903f602d40f98435036202c417282e705d2100403a80930112023c20683b9084910f615582ed060e0adc00c8003037a0abc0c182b3036609b415482d9059e005c15682bd0036069c0d0826b033a06bc0d281ab030202e405d81cf017a074c06381df019a035406e80e501da07ac07d81f90206042c089811b02460854218843b046608c411582390286057c09d824102ca10cc099821d039205a410b829302f6049408e8115021a04140fd81f303620b94173839d080201d40498089081a067c1db83e304e606fa21bc2ab05da0c1c15b81bd055e0acc0d982a905b209d415682bd034e06840d781a5035602e405d81cf017a074c06381df019a035406e80e501da07ac07d81f90206042c089811b02460854098843b0382088c21b8143038a08cc115443b863e006c0c0816702c208ec0ac81c702be0e6c1d48432886f0bb418382b7000606f40c182cf063e0af4193801b0302059c0b084370736071c20d823b009e054c02f822d00ae05141ff8225058a04cc0588217086a049405a811d087204540864437860e0adc0de831f003606040b38161086e02c421a80b50872043408a811d024a085c0998225028a08b40a9823b02b2071c0af83a9086510e615582ed049e000c1578183056606cc15482d9059e091c15682bd034e06840d781a5035602e405d81cf017a074c06381df019a035406e80e501da07ac07d81f9020a08040fd81b501fa07cc19f81ed036203bc17280e70802037c03080d700e2033c03481e10192075405f81d1039a068c17082bb07e910de15582ed060e0adc00181bd055e060c15981b305520b641678247055a0af419381a7034206bc0d281ab017202ec0e780bd03a6031c0ef80cd01aa037407280ed03d60b141ff807500ae024c02f8089009e106c1d4843302be05640a9822d028a08940998217024a047408a810d020a07ec07e81f303da06c407782e505ce0ba4073840901be0b8406b81a3019e07340f081d10192075405f4435831a02ca216c2ab05da0c1c15b824f000606f41578183056606cc15482d904ea0b3c128831f00020ab415e801b034e06840d781a50356060405c8167017605840e780bd03a6031c0ef80cd01aa037407280ed03d603ec0fc843106fe0e641d3837d06aa0dec0e3823b02a610cc0af8239085a08c40a281c5044a0ce40998217024a047408a810d020a08040fd81b503e606c417282e70802028403080af00e202ac033806d083e101419f833b07d910ce00d8181048205940e4824506d2072a218c2ab05da0c1c15b81bd055e0acc0d982a905b20ab415e831d034e06840d781a5035602e405d81cf017a074c06381df019a035406e80e501da07ac07d81f90206042c089811b0246085409881390282052411481430386088c19581c0885f0b6416782bd00920174025805f008a01440268403083a0bd4202442d863e0c740a5822d02a2070c11c8355038d) (q (ReplayFast.packedGroup 1 0xab415e831d034e06840d781a5035602e405d81cf017a074c06381df019a035406e80e501da07ac21d842d038610c419c82e3038a06c411981f30456) (ReplayFast.packedGroup 0 0x15582ed060e0adc0de82af056606cc15482d904ea)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_16 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_16).2 = 0x80001080000000000202200980004880a000298000020050020a1048a000228 := by rfl
theorem last_16 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80001080000000000202200980004880a000298000020050020a1048a000228 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_16 ok_16
set_option maxRecDepth 65536 in
private def pr_17 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x10c40af8159086e08e411981310436071c115812b042a0e1c1c28143024a048c08e811b022a044c086810b088607fc0fc81b503e206c417282e705c210b40e4823f048a05a40e5817b053a10ec0398093010e02240408091011a101c205840907ee067c18582e907c210ac058827306260c640598419031a0c6c05a443b8552091c00181830556006415682cf04da06840d28017033a02e421c80c3017e07440e681a305920fbc1fa82f3062602d40df827307c2067c2058089012601d41fe82c501620634059444185520af415582ad035606840d280b90176073c05e80c1018a077406580d301b6038c075843903a6069c15882af01e607a407681af01ca0b6406e81a901aa075c06681de887b0aa412382bd0006093c0c182ab05da0c7c00c82ad059e09b40d581a1034a005c0e2801b0366067405c81810176059c0e78161017a030406281dd0196034c06d80e301d610e406181d3017e069c0e882b505620abc0e681a305920e9c1be839906aa0de41bb832b06f610c40e381bd035e07040af823b03d208e411980f90462052c0fb8149028a04040a1842f0212088c09981110262085c08c8215024a0484091811d0426046c08a812f0436044c08682210216110c0a081ff03f2051c0da80fb03e208bc0f581b1046e03b417282e702ba03940b180dd01aa03340ef81d703520b8415d842d087a072414e823f02d205ec22083ef07ea0bcc18980b5037e09cc1f0819f08160224049807507fa0b14058818d01651106154824705560ab416781a1034a02e421c80c3017e07440e681a3059201cc04a8093013a022404d8409080a0ba417980b1016a0634059442d8552091c124800303060aac00c82ad034209440d280b90176073c05e84390186074c05f81a703a207340d182c906d20a2414982910516072c121816b02fa0f041f48257033e06fc205831301120fd4049807288730af4176831d063e06ac0e281b3018e077c06680d501ba039407680f301f207dc0808109022204640908439056e0acc21f812f0866070c1d3839906aa0de41bb832b0862071c0de81af0382057c0f5823901f608c40fc81490206050c0858223022604c408d8215024510ce176831f038a006c0d9818102ce058421981c70476054c119822d045605140a1842f026610b40af8441037a10ec092811d022a043422181f901f607ac0d78395074610c2221c24f0206080408581b502260ca408d81c10246088c098821488830e941cb8430885b07142168239038208c41108229028110fe17681b30252084c09181bd02360c2408981af021607ac08181f901f510ce17681b307360ea41c08383086206bc0de815f03d610dc07d813103f2085408181230216046c0894439849e0c7418f81c5003610e41b28361057210d40af843d038610dc098812b024a047408a810d086604bc21f81b5065207041108141045208c40ab823902ba071c1cd83a90392072c122823e887f0af417681ab036607fc100810b03f2044c07d811b01ea048c077821501ce06f406f830701ae06a406781e103b110ce15e82ed035606cc0948213024606f408d8307022606a408581d9020607840fc80cf01f6035c07a80df01de039a21ec31f038a006c1d3839906aa0de419581cb0392071c0de81c1048a084c11f812f02ba088411b8141045e051a21cc2ed063a0c7c0e2801b036610e407d81f90206042c089811b024604a4097843d03860e9c1cc83550656071c0e082210282051c117823702ba10c40af843306c60d9c0e481cb048a08fa218c01b03020594120824503920da40e5443d849e0c7c0e2801b0302059c0b0843d035e10c4098843702be05941208245087e071c11d8153046608b41158145028610bc111813303820ca40da8201021a045408e812508760e941cb81cb06d2072221fc39b075207241b481ca886f07140ac8437046608ac0a14431849e0bb418f81c5003606cc0958125023a04540868105040207ec0da80fd065210c40e0836306ce088421a814102be08a41188157047205740e3839b075207240e58245047d10f6127831f038a006c0c0816702c20e0418481c70476054c119822d045605140a1842f026610ec092811d022a043410081b5065207041108223028204c41148215046206f411c836306ce10d40af443b8256085c09881bd086e0d8c1b3843502bd10e615e81ab01ea07ac07781af01ce0b6406f81a901ae076406781e0886f0c7c0e28139044605040e0822906a608c411c81c6886b006c0c08165048209140e483ab039510ce176831d063e07140d981590466052c0a2842f026610cc0e1835506f20ddc19581c7037a06bc0e08239042e08c40928149023a050c08a8223021a04c4082843103f603f2219c2ed063e07140d9822b028610b40e08223026204ac092811d022a043408281fb01fa10c40d783810612071c0de8239042608c4097822902820882218c2bd05da06ac0d981ed03d603bc07d80e703f2037c08180d70216033c08981e10236076409181a9042a0c1c0de442d849e0bb418f81c503660d4c19481c7036a08e40ff8231021608a40898141023604e40918131085a04ac0d7812503d6047407d811503f20434100442f863a04ec1128143038208ac19581c2885b0c7418f81c507020ddc18481c7038606f411c8215046204c411481410271) (q (ReplayFast.packedGroup 4 0x85c098821d024a04e421b811d0282057c08a814704520594086822f046209140b48443046e05ec0fc815d03e2058c0d882e505ce0b8421d80930112102c204839d0862072c14e843488770aa4123800303060aac15682cf0342069405c8439018602fc0e881cd03460b24039807507de0ff417982c5016a02c40c680b2886b00641368017033a067c1d883e104e606fa216c2a9048e0af412782ab05da0c7418f82ad064e06840d281c5003606cc05c818102ce058421c80c3017e07440e681a3087a070c22080f903ee07041108141045208c40ab815d02c610b4218839b07260e240e3841b047608e402781530466057c02f822d0456059421a8055028a050c0b4829d085e088c0bd81330262086c10b8215024a048c08e811b022a044c086810b088607fc0fc81b503e206c417282e1087510b6154824d048e092415e8003000e00240c182ab05da0c7c1568327034209440d280b90176073c05e84390186074c05f81a703a207340d182c9087a0e841d481c7083608e4027815f00be059421a805502d20a24148828b02d605cc1e0818707de0fd4179818f079d10c615482470492093c15582ed063a0c7c00c82ad00020b3c13680050342069400b81c5003606cc0c2819d017210e406180bf03a207340d182c9087a070c22080f903ee) (ReplayFast.packedGroup 3 0x15482bd05560bb418e82ad035606840d281b3017202ec0e780bd018210e40e981a7056a0ac4157843d0386110407c81f7020204240888119024210b40de83070352075c0ef80cd01aa037407280ed087e10cc097442d8552091c15e824f05560bb418e831f055a06ac0d081a5038a006c0d980b9030202ec0b381cf02c202f406084390186074c05f81a703a20ad415882af039a068c164843d0386110407c81f70202042408881190242084c097843301da039406e80d5019a077c0eb81a9057610b41a98329038e06d411d81ff02a608cc085822d0456044c0a28143023610bc0918133042a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_17 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_17).2 = 0x80102080000000000202200180004880a01019800002005002021040a000228 := by rfl
theorem last_17 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80102080000000000202200180004880a01019800002005002021040a000228 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_17 ok_17
set_option maxRecDepth 65536 in
private def pr_18 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x4740d38125056a085c0de444d857a0bb415683270366110c0e0841b044601ec02781310126017c09582150106015402b8125037a0fe408e82b5022a069c086810503f603f42264437849e110c11b8437029e072421e8229036a050419482210381110e13282ab063e099c1368269002e067414982a306c2110c1ed82d1008200d40218039007a00bc1e2827907c9111e127831d063e006c0c084490896111c097839507020e8c1bb81c9038e10ec0e18241047e057c0ae8239046e05440a7822b0452050c0a0813b044204cc0e0843d065206d2224c2bd049e0bb418e831f035606cc1c18379074a0e5c18381c7038610ec0e481a9047e07640ae81e1046e033c0a780d70452037c0a080e7027203bc09880f5025603ec09281f9023a040c08a810b021a044c100811b036a048c194812903820884097444784ca0bb418e831f04ce09440d98447038211240b2815f089604bc1108141028e053422781c707360ea41aa81c9038608fc114815d029e055c0aa815102b608ac11e8143044604c40958125023a0454086810503f603f422883650502072c1e1816d04851146154824d048e0af4132800303060aac1768019055a099c0d58269034209440d281b3017210e40d780fb03e607b40fc81b101de040c17182e505ce039c08580df0226035c08d80cf0246078410a80c903b206f40ea81a906ce0a1414180bf0396074412181cd02e605e40d183cd07b60bcc17082bb033e0fbc205807301260222227c2a9049a091c15e800303060aac176831d055a099c16781ab034209440d281b3017208e411a815102b6113c0e183a706fa0e641bd81c9047e08f40ae8237029e05240a18223026204ac092811d022a043408281fb01fa114421c81af01f607cc0f681f9036203bc08182e305ce039c08580df0226035c08d80cf0246078410a80c903b206f40ea81a906ce0a1414180bf0396074412181cd02e6068c1e682f305c20aec20283ef0136027404a445184ca099c128836505020ae41e1816d0859113e15e826505da0ab4193826704a206cc11582290286053c111823702620574095823f024a072408e839b0732045420d810d00f6013c082809300be07ec041805500ae03f41fc844d06ca0a0421a816d078511361548247057a0994001800903060aac17682ad04ce0b3c0d58269034206940d980b9087206bc07d81f303da07e40d880ef02060b8c17280e702160ff406f8113057e035c08d80cf0246078410a80c9037a07541b380bf086a07440bc81cd07b2068c0c782e107e9112e17681b30252084c09181bd02360ae40898439021603ec08181f888930994176831d063e0064133826904a2006c0d9818102d210ec0b68179074e0ea41d583c307b6070c0e381c90502067c14f82410872057c07d823903f20544081822b0216050c0898441023604a409144478552093412382bd04ca000c127818305560bb418e831f00320ab413381ab04d2068412881a5003606cc05c818106560d4c19481c3038e06d40ff810b0226046c0918129025e111c0e4824102be08e40a8822b028604ec099812d024e047c08b810f040607ec07e843d02d210ec0b9816d02f20f0c1ed8281033e0a7c21c81af01f607cc0f681f9036203bc10082e305ca0b9c073810d01be045406b811d019e04940f0812b042e03240ec821d037a07540d481bf050a0a0c05f839d06220f340e8840d039a02240d1809305e60aec03983ee887b0bb40d9823f087a05740928237023a053c08a8229021a0504100843103f206f407d82b90871111e17681b307560e2421d816502be08e40a8822b028604ec099812d024e047c08b810f040607ec07e844702ba10dc11b82b9029e06f411481410861111e132826704a211140d78365050210d40b683c2888b0aa41268247057a0994001818305560bb400c82ad04ce06ac13481a104a206940d980b903d607b407d81f301de07e40d880e704020b8c17280df021a035c08a80cf023a078409280c903b2085c0ea81a9037a02fc1b382850506074421a81cd02e605e40d183cd07b60bcc17082bb033e0fbc205807301260222221c24904ca099c136826905120a4c15183c707b600b401c803488830af417682ad064e06cc0e0841b044601ec098821b012604ac0df8089010604941fc811d022a043408281fb03e606c417182e505ce0c44205443f849e0c7418f839507020e8c1bb8309038e070c21d816502be08e40a8822b028604ec099843d024a047408a810d040206d419481c1044608840988141042a08a40de814f06c608dc0e4823f02b910f60958217026206f409c836302820724114823f029e057411b443b84ca099c134801b048a05a40e58179054e0f6a21cc2bd035603d40f580ef035e039c16c80df0352035c0ec80cf03c110de12782ed063a0c7c0d9839b072a0e640e381af038608dc0f5814f01f608a40fc8141020604e40858131022604ac08d8125024604740948115025e0434110820103820ca40da443582c608fc12181c90756072a219c26d002e067414e82a707c110c61278139044204c40e082150652048c0da811b03fe044c085442f85da06cc0948213024606f408d8309022606bc08581eb020607e407d442d863e0e9c1cc835506f20cac0e581c9038e06f40e08243042608f4097815b044208d40a0814d028d) (ReplayFast.packedGroup 5 0xc7c1cd8399038e070c11b814f045110de15e8265049e0bb4193826704d2110c11f81c907360e6420d835f06520e3c0da81ff0216044c08d8123042a087421b81bf053e09cc1ed8179006a10d401c802f086510de0018183059e110c1d8840b00b2022402f809300a601d421383fd07160b1405a80b1031a02ca21fc2470006060c03d804f0126017c044805508120fbc17482f3016202d40c680b288830bb418e831f0366110c07980f903ee0404084811102320484109812f08620504220816502be10e40a1843f038e111c0fc80fb03d606bc1ca83770392070c11f822902ba08dc0a744478206111c08581c10226088c08d8131042a048a21fc2ed03660e041a981af038207ac11180fb026207e410a81030246042c08d811288730c7418f84430292053c21c81c707360d540e481c3047e08ac0ae815702a110e618e8443047208dc0a8815d045608fc0e183990391111e127831d063e0cac1a983290386071c0da823904020544086822b022a050c08e813b024a04cc10b444184ca093c176831d063e00641338269003606cc0c0844302d210ec0bc83a707460ea41d583db038606bc0e381c9033e0a7c0f5824101f6057c0fc823902a208ac0a1813b088204cc1948217036a0494100811d022a0432225c2a9048e0af413280030012093c0c182ab05da0c7418f8019055a099c0d582690342069400d81b30172060422180c703be033406a80dd01ca03b407980f903ee0404084811102320484225812f088e10e407d81f90206042c089811b024610fc0d7843702d210ec0bc83a707520eac1ed83d90386071c0e4819f053e063c120815f047205441158143027611040998329025a06d40938201023e043408b8115021e0474101812503f604ac10b80fd03e608740de81ed036206fc15a80ef05c60b9417381a701ce037c06b80cf03c203240ec81d5035202fc1ce831103a210340e680890346024c15d807307e910de0b2815f086d111e221827d0562111c0d3443785da0c7418f81b3088610e407d81f90206042c089811b024610fc0d78437038e0e6c1d4835506a607240e181c1047e08840ae814102ae08a40a8814f045605540a1815b044608f4098812b042a04940de811d056a04540d3810d020a07ec07e8450886f0bb418e81b3088608e40a8843703860e9c1cc832b0392070411f822102ba050411b8147029e05340a482350286056c111823d026204ac10a8125037a047415a8115034e043408281fb01fa114221bc24f05da06cc221822b028604ec099812d024e047c08b810f086e057411f81c907360e641c4844d065206d41008203021a07ec08a80fd088a)) (q (ReplayFast.packedGroup 4 0x39406380dd03be0354066444b8552091c15e8265000600240c182ab05da0c7418f8019055a099c0d582690342069400d81b30172060405d81cf017a030406281dd0196034c06d80e301d6110c22580c303a602fc0d381d1056a0ac40e681bd03460b2422080ed01ca037406a80cd03be075c0d482d9057606bc0f480f903ee0404084811102320484109812f0862050421c8169087605e41d383a907560f6c1ec81c3038e07240cf818f0482057c11c81510456050c22381f903e206c417282e705c2102c1fa8089012601ca21cc24704ca000c004824f03060bb418e826704d206cc221816502be10e40a1813b088e07e40f881b105ca0b9c170843f086e057421a81c908a2053c11481c306fa0cac1bd81c1044604c410d82150246046c089810b03fe06d422683f5031e0c4c1ec81bf02f200d4139842d007200bc219444d859e01cc04a8093013a022404d8409080a0ba417980b1016a0634059445184ca093c18f826704d2055411b815b038e08f41d48387070a0d4c0e082230262086c10a81230236044c08581ff036a114414f827307b605e401a82430072072c017843288a3091c124800303060ab400082cf000a06140df831307ea01cc049808701120204046840708120fdc18582e9063202c420c80b3063602d40c64435863a) (q (ReplayFast.packedGroup 3 0xc7418f82ad035606840d281b3017202ec0e780bd018203140ee80cb01a6036c07180eb0886112c1c18379074a0e5c1828309038e070c21d81c9047e057411b814f0452050409c81310256049408e8115021a11240d781e901f207dc080810902220464090844103be033406a80dd01ca03b40f5842f01f604bc0fc82210402070419481b488830aa415582ad0342069405c80bb039e02f4060844b060e031c0eb81d303520abc0d3444985520aac15681a1034a02e405d81cf017a110c22582b10566069c22481d288970aa415e82ab055a06ac0d081a5017202ec0e780bd08960adc15982af037a11040d380ed03a6) (ReplayFast.packedGroup 0 0x5520af412782ab05da))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_18 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_18).2 = 0x80102080000000000202200180004880a020198000020050020a1140a000228 := by rfl
theorem last_18 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80102080000000000202200180004880a020198000020050020a1140a000228 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_18 ok_18
set_option maxRecDepth 65536 in
private def pr_19 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x2f406080c503ba032c06980db01c603ac21b80ed01ca037406a80cd03be031c0eb80c303a602fc0d381d1056a0ac415781cd0352068c18382d9057606f40d781e901f207dc0ff810b0226046c0918215085e057421a83a706fa0e641aa837b0872071c0e4823b048208fc0a9815f048a05a421681cb02f6051414e82250266087410b8125023a0454086820103f207c40d882e505ce0b8421883fd058a02c4059818d016a0bcc1f78405012a027404d443585520d2c12382bd00060ce4127818303820aac176831d063e0ab41938349059e06ac0d081a5003606cc0da80b9030202ec0b381cf02c202f406080c503ba032c06980db01c603ac21b80ed01ca037406a80cd03be031c0eb80c303a602fc0d381d1056a0ac415781cd0352068c18382d9057606f40d781e9038610d40e3841b0476013c0a9805f045a015402b8145044a04cc10b8125023a0454086820103f207c40d882e505c20ff41f782c505e602c405a818d016510d6154834b048e0af40018339049e060c0e082ab05da00641568349059e09b40d581a1034a005c00d81b3033a06d405c81810176073c05e80c1018a077406580d301b6038c075843701da039406e80d5019a077c06381d70186074c05f81a703a20ad415882af039a06a40d1830705b20aec0de81af03d203e40fb810103fe042408581110226046408d81210246084c10a812f04420504217815d07360ea421c81c9048208fc0af816902b210d40bd8153053a10b40a282250266087410b8125023a0454086820103f207c40d882e505ce0b8421883fd058a02c4059818d016a0bcc1f7807301260224205819f075e0f8413981be88630aa412382bd00060ce40c182ab00320ab413681ab0342069400b819d017202ec0e780bd018210dc07680e501ba035406681df018e075c06181d3017e069c0e882af039a06a40d182bb013201d404e8093012a02241fa840b0686067c0df827307c110e6154834b048e092415e8003000e0ce4127818303820aac17682ad06920b3c13681ab034209440d28017036606740da80b90176073c05e80c1018a077406580d301b6038c075843701da079407280dd01aa03340ef80c703ae030c0e980bf034e074415a82b1055e07340d481a3060e0b6415d81bd035e07a407c81f703fe042c089811b02460854217815d02c60da414482930516072c21c824302ca05ac0bd815f078205640c3825304ae054c1ee842d04f205140d6822505a60b5410e83fd037e02641a1809d012a0fd2217c2a906960af412781c105560bb418e831f055a0d240d581a1034a06cc0da80b90176073c05e80c1018a077406580d301b6038c075843701da039406e80d5019a077c06381d703a6069c15a82b1055e06a418382d9037a06bc0f480f903ee07fc08581130236048c10a81310446050c0a4814f02ae08dc0a881c704560d540e1443985520d2c12482bd00060ce40c182ab05da0ab419382cf04da06ac0d08251034a005c00d819d017202ec0e780bd018203140ee80cb01a6036c071843701da079407280dd01aa03340ef80c703a6069c1228169039605ac0bd83a707520f0420d8253009e0f7402f827900ae06b416982d507f910de1a5824f03820bb418e831f0692006c0d981b5030203cc07c81f703fe042c089811b024604a40978221028210dc21c81c707360ea41c0838306aa06bc0e181eb01f607e4100810d022a0474092812b0262088c0a1822b02a2055c0ae842f037a085c0998225028a08b40a9815902be0594120824503920da40e5442f80360d8c1b381c90396091411f44398696093c0e082ed063a0d2400d81b3036a06040b381610476054c21c81c3045208b40a78145046e08940ae8133085e090411f815f048a08e421881510456050c11181310256049408e8115021a08040fc80fb03d606bc1d1830903960d9c0de442f849e0bb41a4801b036606d4217815f02ca0914219843b03920da40e583a3074a06bc0de81eb042e03ec09281f9023a080408a810c8877093c1768349036606d41ca8397035e06f40f5821701f604940fc811d04020454086443386c60d9c219442f8696093c0e082ed069206cc0da8239086205441158143044604c40958125023a0454086820103f203ec0f581af072a0c240e48363037910e61a5824f03820bb41a4801b036606d41d3839906ee06bc0f580fb03f208040868115023a049409581310446050c0a4814f046e057421c81c906d20d8c0e5842f048a04cc0b2822502be10b40a244398696070400d8181048208fc0af8245085a072c0a28367044a04cc21744378696070418e831f00360d941b082b90866057c21a81c3074e0e641aa8379039607240e381bd048a085411f813102ba088c11b8143029e052221ac34b03820c7c00d8229029e10d40e3839b07520e0c0e481cb037a091410a823f0262057411181570286054411544358696070400d8239046e05440ae822b0286088c0988215037a0e941cb81cb0392091411f4433803606040b28241048a07241d581ca88630d2c12781c105da0c7c1a481b3036a085410b8131024a088c08e8143022a08ac0868151040208e40fc81c701f60e040f581ae885f093c1768349036606d41bc8377037a06bc10b81eb024a03ec08e81f9022a0434100442d863a0c7c0a5822d02a2070c11c8355038d) (ReplayFast.packedGroup 1 0x154834b048e0af40018339049e060c0e082ab05da0c7c1568349059e06ac0d081a5003606cc0da80b9030202ec0b381cf02c2))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_19 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_19).2 = 0x80202080000000000202200180004880a00019800002005002021040a000228 := by rfl
theorem last_19 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80202080000000000202200180004880a00019800002005002021040a000228 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_19 ok_19
set_option maxRecDepth 65536 in
private def pr_20 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xac4157843f01da039406e80d5019a077c0eb81a9060e0b640de81af03d203e40fb81ff0216044c08d8123042a04c411181430292053c11b823902ba05440b1822b0486070c1d381ca887f0aa41a582bd049e070415582ed055a0d240d581a1034a06cc0da80b90176073c05e80c1086e069c15a82b1055e03cc07c81f703fe042c089811b024604a40978221028210fc0988223028610cc1b48431085e03940de80dd060e03540d480cd03be075a219c31f003606040b38161086e069c1588433038e08ec0a98434887f093c1768349036606d421b81a7056a0ac40958215024a06f408e8309022a06bc08681eb040207e407d44358696070418e801b030210dc0d382b5056210d40e1822d045605140a88225047204cc0af843f0482072221ac01b030210dc0d382b505620e641bc81c9037a09040af8434886f0aa41a582bd049e070415582ed063e0ab41a481ab0342069400d81b3036a02e40c080bb02ce073c0b080bd03a6031c0ef80cd01aa037407280ed01e603e40fb81ff0216044c08d8123025204bc1108141028e053421b827d086210cc0e3823b02a611041d3839906f20ddc0e4824102be08e42168151028a10ec1128245026610e40e5444186960af412781c105da0c741938349003606cc0da81810386106c116807b009e0514049805f044a020c02a8057026604b4093811f022e043c10181fb01fa11041ca8309039209040af8239087a05441b3822b037a050c10a822302611106154834b048e0af40018339049e060c0e082ab05da0ab41a482cf035606840d2801b036606d405c8181035e07ac0f680fb03e603bc0fc81b101ce080417280df021a0ff406b8115058a0afc067811d0162078409280b3019204ac0c681d5026202d405f822303a2050c0e6822b0346054417983ef04720b840af83f904820e5c0e44433863a0d5421981c2887b0d2c15e833905da0c7c15683270036071c11c8151087609140e583a707460e9420d81af00f607ac04981f30112020c0d883f905ca0b9c1dc839d081910ee1a5824f03820bb418e8349036606d421d81c307320ddc0e481af047e07ac0ae80fb046e07e40a78201029204340a1811504460474098812b024910ee1a5824f03820bb41a481b3036a08a4115814f028608dc111815d026208fc09581c9024a0e5408e81af022a07ac08680fb040207e2218c31d063e09b400b801b033a0da414982a306c610bc0de838306f20e940e381c3039608a4122814f02ca08dc0af815d0862058c13c824302f60f92217c34b049e0704176831d063e0d2400d81b3036a06040b38161042a04c41118143086a057c0b2824503960e9c1d183a9038606bc0e381eb047603ec0a981f9045a08040a2810d044a0454099811d042e049221ac34b049e0704176831d063e0d240d981b502b2054c2168145044a04cc10b8125023a0454086820103f203ec0f581af07020ddc0e381c3047205441154437869609940e0831f04ce094400d818102ce058421b83a707320d541bc8377038e08d411d815b02a610d41b4828906c2072c1e1824502da0594217815f026610b40a28224886b0d2c132824f03820bb4133834904a2006c0d981b503020724120815f085a051411281330872072c21a824502da08fc1e1815d050208dc0d7814f03d6052407d814303f2088c1008131021a04ac08a8125023910e612782ed069206cc0da836506ce06bc0de81eb042e03ec09281f9023a080408a810c886f0d2c15e824f03820bb418e831f064e0d2400d81b3036a06040b38161038608a40a7815502b610dc0e3841b047608dc03d815302ba024c11681630112020c0a28225026604b4093811f022e043c10181fb087210ec21e81cb06ca0d9c21f81c90482057c11c81510456050c11181310256085409281bd023a0c2408a81af021a07ac10081f901f510fe12782ed069206cc0da8395072e06bc0de81eb042e03ec09281f9023a080408a810c887b0d2c132824f03820bb4133834904a2006c0d981b5048a090c0b2823f02da057c0e483c304720e541408151035e08ac0f5814301f6088c0fc8131040204ac0868125023a045221dc26506720ab4133825107460e941d583f9039208fc0b4816d07860a040d781eb03e606c417282e707720e742064439869609940e0826704a20da41448363078605b40b4824302ca072c0af83a5047206f40a88215045604c40a18222886f0d2c13281c104ce09441cd83a9070610dc1b4828906c6072c1e181bd02da0854121813102c6088c0ae814302ae0544115443784ca099c128843303920d94140823d03960f0c0b68242886b0e9c1cc81cb0392090c11e44338696093c0e082ed0692006c0d981b503020e6c1d48381070607240d7824103d6057c07d815903f2054c100822d021a051408a8225023a04cc092812b042e04c40de822306ce050c0e5822b048a054411f815d02ad10c61a582bd00060ce4127818303820bb418f832706920b3c0d981b5038e106c11c804f02a2017c11580570286088c098812b024a047408a810d040207e407d81f101ea06c40f382e5035a0b4c1fe442f849e0bb418f8349036606d41d3839906aa0de41bb81c7035e08d40f5815b01f607e4100810d022a04740928217037a0d8c1b381c90396090c11e442d863a0c7c0a5822d02a2070c11c8355038d) (q (ReplayFast.packedGroup 4 0x724092817b075604740e58115053a0a9c08683e1040209cc0fc81bf03e20d0c0d882e107e910c6154834b048e0af40018339049e060c0e082ab05da0c74156834904da06ac0d081a5002e006c0d9819d036a02e40c080bb039e02f406080c503ba032c06980db01c603ac21b81a7056a0ac4157843f01da039406e80d5019a077c06381d7018606a405f830705b207440de81af039a07a40d180f9057607dc0ff810b0226046c09182150262088c0a1843307360ea41aa81c903860904115815f02a205640ab815302ba10b411f8145048a05a411281cb02f604cc10e829d054e0f8410b8273024a06fc08e8343022a043410081f903e206c417282e705c20ebc1fa840b00e6024c044443385520d2c15e824f03820aac176831d063e0ab41338349035606840d281b3036a02e405d81cf017a030406281dd0196034c06d80e301d610dc0d382b505620abc21f80ed01ca037406a80cd03be075c0d4830705b206f40d781e901f207dc0ff810b0226046c09182150262088c0a1839306d20a2414982a305160fa40be816902ca057c21981c707520d540e581c3048608ac0b1815102ba055a219c2a906960af412781c105560bb418e82ad069206ac0d081a5036606d405c80bb039e02f406080c503ba032c06980db01c603ac21b81a7056a) (ReplayFast.packedGroup 3 0xa9c11283e1026608741398217037e04941a1811d022a043410081f903e206c417282e705c20ebc1fa840b00e6024c044442f85520d2c12382bd00060ce4127818303820aac176831d063e0ab4193834904da06ac0d081a5002e006c0d9819d036a02e40c080bb02ce073c0b080bd018203140ee80cb01a6036c07180eb086e069c15a82b1055e10fc07680e501ba035406681df018e075c06181a9017e0c1c16c81d1037a06bc0e681e9034603e415d81f703fe042c089811b024608540988223028610cc21881c70476054c0e1841b045608b40278151028a017c11c822500aa057c099821d02ca090410b824502d2))) (q (ReplayFast.packedGroup 2 0x34c06d80e301d610dc0d382b505620abc21f80ed01ca037406a80cd03be031c0eb80c3035202fc18382d903a206f40d781cd03d2068c07c82bb03ee07fc08581130236048c10a81310446050c0a4814f086610c40e3823b046e054c0ae842f074e0e640e48241047e057c1228169085a072c0bd8145053a) (q (ReplayFast.packedGroup 1 0x91c15e80030672093c0c181c105560bb418f82ad069209b40d581a1034a005c00d81b3033a06d405c81810176059c0e78161017a030406281dd0196) (ReplayFast.packedGroup 0 0x2a90696))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_20 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_20).2 = 0x80202080000000000202200180004880a020198000020050020a1140a000228 := by rfl
theorem last_20 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80202080000000000202200180004880a020198000020050020a1140a000228 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_20 ok_20
set_option maxRecDepth 65536 in
private def pr_21 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x11032d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_21 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_21).2 = 0x20000000000000000000000000000000200000000000000000000000000 := by rfl
theorem last_21 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000000000000000000000000000200000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_21 ok_21
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j16.mpr trivial)
  have b18 : plus l z d 18 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 18 = true ↔ (∃ i,(z i).2.val=17 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 17 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
  have b1 : plus l z d 1 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 0 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit_pin (f:=total l z d) (x:=slot 0 0) (portPin (p:=z) (d:=d) (t:=l) hp 0 0 ins (by decide))
  have b13 : plus l z d 13 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 12 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit_pin (f:=total l z d) (x:=slot 12 0) (portPin (p:=z) (d:=d) (t:=l) hp 12 0 ins (by decide))
  have b22 : plus l z d 22 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit_pin (f:=total l z d) (x:=slot 21 0) (portPin (p:=z) (d:=d) (t:=l) hp 21 0 ins (by decide))
  have b26 : plus l z d 26 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 25 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit_pin (f:=total l z d) (x:=slot 25 0) (portPin (p:=z) (d:=d) (t:=l) hp 25 0 ins (by decide))
  have b49 : plus l z d 49 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 48 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit_pin (f:=total l z d) (x:=slot 48 0) (portPin (p:=z) (d:=d) (t:=l) hp 48 0 ins (by decide))
  have b61 : plus l z d 61 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 60 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit_pin (f:=total l z d) (x:=slot 60 0) (portPin (p:=z) (d:=d) (t:=l) hp 60 0 ins (by decide))
  have b65 : plus l z d 65 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 0 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit_pin (f:=total l z d) (x:=slot 0 1) (portPin (p:=z) (d:=d) (t:=l) hp 0 1 ins (by decide))
  have b77 : plus l z d 77 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 12 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit_pin (f:=total l z d) (x:=slot 12 1) (portPin (p:=z) (d:=d) (t:=l) hp 12 1 ins (by decide))
  have b86 : plus l z d 86 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit_pin (f:=total l z d) (x:=slot 21 1) (portPin (p:=z) (d:=d) (t:=l) hp 21 1 ins (by decide))
  have b90 : plus l z d 90 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 25 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit_pin (f:=total l z d) (x:=slot 25 1) (portPin (p:=z) (d:=d) (t:=l) hp 25 1 ins (by decide))
  have b113 : plus l z d 113 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 48 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit_pin (f:=total l z d) (x:=slot 48 1) (portPin (p:=z) (d:=d) (t:=l) hp 48 1 ins (by decide))
  have b125 : plus l z d 125 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 60 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit_pin (f:=total l z d) (x:=slot 60 1) (portPin (p:=z) (d:=d) (t:=l) hp 60 1 ins (by decide))
  by_cases h_116 : (∃ i,(z i).2.val=51 ∧ (z i).1≠(z 0).1)
  ·
    have b116 : plus l z d 116 = true := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 116 = true ↔ (∃ i,(z i).2.val=51 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 51 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact eq.mpr (h_116)
    by_cases h_52 : (∃ i,(z i).2.val=51 ∧ (z i).1=(z 0).1)
    ·
      have b52 : plus l z d 52 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 52 = true ↔ (∃ i,(z i).2.val=51 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 51 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_52)
      exact peel_all [105,233] _ (Reuse27.last_21 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b52,b116]) rfl
    ·
      have b52 : plus l z d 52 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 52 = true ↔ (∃ i,(z i).2.val=51 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 51 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_52) (eq.mp a))
      by_cases h_120 : (∃ i,(z i).2.val=55 ∧ (z i).1≠(z 0).1)
      ·
        have b120 : plus l z d 120 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 120 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 55 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_120)
        by_cases h_56 : (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1)
        ·
          have b56 : plus l z d 56 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 56 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 55 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_56)
          exact peel_all [3,5,9,25,27,34,36,40,45,47,53,64,66,77,99,100,103,104,113,121,123,131,135,138,155,156,169,173,181,227,233,241,251] _ (Reuse27.last_20 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b4,b12,b13,b17,b18,b20,b22,b23,b26,b32,b33,b38,b49,b50,b51,b52,b56,b60,b61,b65,b67,b69,b77,b78,b84,b86,b90,b113,b116,b120,b125]) rfl
        ·
          have b56 : plus l z d 56 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 56 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 55 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_56) (eq.mp a))
          exact peel_all [3,5,9,25,27,34,40,45,53,64,66,77,99,100,103,104,121,123,131,135,138,155,156,169,173,181,227,233,241,251] _ (Reuse27.last_19 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b4,b12,b13,b17,b20,b22,b26,b32,b33,b38,b49,b50,b51,b52,b60,b61,b65,b67,b69,b77,b78,b84,b86,b90,b113,b116,b120,b125]) rfl
      ·
        have b120 : plus l z d 120 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 120 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 55 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_120) (eq.mp a))
        by_cases h_56 : (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1)
        ·
          have b56 : plus l z d 56 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 56 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 55 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_56)
          exact peel_all [3,5,9,25,27,34,36,40,45,47,53,64,66,77,99,100,103,104,113,121,123,131,135,138,155,156,169,173,181,227,233,240,251] _ (Reuse27.last_18 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b4,b12,b13,b17,b18,b20,b22,b23,b26,b32,b33,b38,b49,b50,b51,b52,b56,b60,b61,b65,b67,b69,b77,b78,b84,b86,b90,b113,b116,b120,b125]) rfl
        ·
          have b56 : plus l z d 56 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 56 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 55 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_56) (eq.mp a))
          exact peel_all [3,5,9,25,27,34,40,45,53,64,66,77,99,100,103,104,112,121,123,131,135,138,155,156,169,173,181,227,233,240,251] _ (Reuse27.last_17 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b4,b12,b13,b17,b20,b22,b26,b32,b33,b38,b49,b50,b51,b52,b56,b60,b61,b65,b67,b69,b77,b78,b84,b86,b90,b113,b116,b120,b125]) rfl
  ·
    have b116 : plus l z d 116 = false := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 116 = true ↔ (∃ i,(z i).2.val=51 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 51 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact Bool.eq_false_iff.mpr (fun a => (h_116) (eq.mp a))
    by_cases h_52 : (∃ i,(z i).2.val=51 ∧ (z i).1=(z 0).1)
    ·
      have b52 : plus l z d 52 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 52 = true ↔ (∃ i,(z i).2.val=51 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 51 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_52)
      by_cases h_79 : (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1)
      ·
        have b79 : plus l z d 79 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 79 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 14 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_79)
        by_cases h_15 : (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1)
        ·
          have b15 : plus l z d 15 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 14 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_15)
          exact peel_all [3,5,9,25,27,31,34,40,45,47,53,64,66,77,99,100,103,105,121,123,131,135,138,155,156,159,169,173,181,227,232,251] _ (Reuse27.last_16 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b4,b12,b13,b15,b17,b20,b22,b23,b26,b32,b33,b38,b49,b50,b51,b52,b60,b61,b65,b67,b69,b77,b78,b79,b84,b86,b90,b113,b116,b125]) rfl
        ·
          have b15 : plus l z d 15 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 14 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_15) (eq.mp a))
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
              exact peel_all [3,5,9,25,27,34,40,45,53,64,66,77,99,103,105,121,123,127,131,135,138,155,156,159,169,173,181,227,232,251,255] _ (Reuse27.last_15 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b4,b12,b13,b17,b20,b22,b26,b32,b33,b38,b49,b51,b52,b60,b61,b63,b65,b67,b69,b77,b78,b79,b84,b86,b90,b113,b116,b125,b127]) rfl
            ·
              have b63 : plus l z d 63 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 63 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 62 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_63) (eq.mp a))
              exact peel_all [3,5,9,25,27,34,36,40,45,53,64,66,77,99,100,103,105,121,123,131,135,138,155,156,159,169,173,181,227,232,251,255] _ (Reuse27.last_14 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b4,b12,b13,b17,b18,b20,b22,b26,b32,b33,b38,b49,b50,b51,b52,b60,b61,b65,b67,b69,b77,b78,b79,b84,b86,b90,b113,b116,b125,b127]) rfl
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
              exact peel_all [3,5,9,25,27,34,40,45,53,64,66,77,99,100,103,105,121,123,127,131,135,138,155,156,159,169,173,181,227,232,251,254] _ (Reuse27.last_13 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b4,b12,b13,b17,b20,b22,b26,b32,b33,b38,b49,b50,b51,b52,b60,b61,b63,b65,b67,b69,b77,b78,b79,b84,b86,b90,b113,b116,b125,b127]) rfl
            ·
              have b63 : plus l z d 63 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 63 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 62 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_63) (eq.mp a))
              exact peel_all [3,5,9,25,27,34,36,40,45,53,64,66,77,99,100,103,105,121,123,126,131,135,138,155,156,159,169,173,181,227,232,251,254] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b4,b12,b13,b17,b18,b20,b22,b26,b32,b33,b38,b49,b50,b51,b52,b60,b61,b63,b65,b67,b69,b77,b78,b79,b84,b86,b90,b113,b116,b125,b127]) rfl
      ·
        have b79 : plus l z d 79 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 79 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 14 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_79) (eq.mp a))
        by_cases h_15 : (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1)
        ·
          have b15 : plus l z d 15 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 14 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_15)
          exact peel_all [3,5,9,25,27,31,34,40,45,47,53,64,66,77,99,100,103,105,121,123,131,135,138,155,156,158,169,173,181,227,232,251] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b4,b12,b13,b15,b17,b20,b22,b23,b26,b32,b33,b38,b49,b50,b51,b52,b60,b61,b65,b67,b69,b77,b78,b79,b84,b86,b90,b113,b116,b125]) rfl
        ·
          have b15 : plus l z d 15 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 14 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_15) (eq.mp a))
          exact peel_all [3,5,9,25,27,30,34,36,40,45,47,53,64,66,77,99,100,103,105,121,123,131,135,138,155,156,158,169,173,181,227,232,251] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b4,b12,b13,b15,b17,b18,b20,b22,b23,b26,b32,b33,b38,b49,b50,b51,b52,b60,b61,b65,b67,b69,b77,b78,b79,b84,b86,b90,b113,b116,b125]) rfl
    ·
      have b52 : plus l z d 52 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 52 = true ↔ (∃ i,(z i).2.val=51 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 51 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_52) (eq.mp a))
      by_cases h_112 : (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1)
      ·
        have b112 : plus l z d 112 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 47 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_112)
        by_cases h_48 : (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1)
        ·
          have b48 : plus l z d 48 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 48 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 47 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_48)
          exact peel_all [3,5,9,25,27,34,36,40,45,47,53,64,66,77,97,99,100,103,104,121,123,131,135,138,155,156,169,173,181,225,227,232,251] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b4,b12,b13,b17,b18,b20,b22,b23,b26,b32,b33,b38,b48,b49,b50,b51,b52,b60,b61,b65,b67,b69,b77,b78,b84,b86,b90,b112,b113,b116,b125]) rfl
        ·
          have b48 : plus l z d 48 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 48 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 47 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_48) (eq.mp a))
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
              exact peel_all [123,125,251,253] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl <;> simp [b61,b62,b125,b126]) rfl
            ·
              have b62 : plus l z d 62 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 61 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_62) (eq.mp a))
              exact peel_all [3,5,9,25,27,34,36,40,45,47,53,64,66,77,99,100,103,104,121,123,124,131,135,138,155,156,169,173,181,225,227,232,251,253] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b4,b12,b13,b17,b18,b20,b22,b23,b26,b32,b33,b38,b49,b50,b51,b52,b60,b61,b62,b65,b67,b69,b77,b78,b84,b86,b90,b112,b113,b116,b125,b126]) rfl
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
              exact peel_all [3,5,9,25,27,34,40,45,47,53,64,66,77,99,100,103,104,121,123,125,131,135,138,155,156,169,173,181,225,227,232,251,252] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b4,b12,b13,b17,b20,b22,b23,b26,b32,b33,b38,b49,b50,b51,b52,b60,b61,b62,b65,b67,b69,b77,b78,b84,b86,b90,b112,b113,b116,b125,b126]) rfl
            ·
              have b62 : plus l z d 62 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 61 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_62) (eq.mp a))
              exact peel_all [3,5,9,25,27,34,40,45,47,53,64,66,77,99,100,103,104,121,123,124,131,135,138,155,156,169,173,181,225,227,232,251,252] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b4,b12,b13,b17,b20,b22,b23,b26,b32,b33,b38,b49,b50,b51,b52,b60,b61,b62,b65,b67,b69,b77,b78,b84,b86,b90,b112,b113,b116,b125,b126]) rfl
      ·
        have b112 : plus l z d 112 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 47 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_112) (eq.mp a))
        by_cases h_48 : (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1)
        ·
          have b48 : plus l z d 48 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 48 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 47 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_48)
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
              exact peel_all [3,5,25,27,34,53,66,91,97,99,103,104,121,123,131,135,138,155,156,219,227,251] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b12,b13,b17,b26,b33,b45,b48,b49,b51,b52,b60,b61,b65,b67,b69,b77,b78,b109,b113,b125]) rfl
            ·
              have b45 : plus l z d 45 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 45 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 44 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_45) (eq.mp a))
              exact peel_all [3,5,9,25,27,34,40,45,47,53,64,66,77,97,99,100,103,104,121,123,131,135,138,155,156,169,173,181,219,227,232,251] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b4,b12,b13,b17,b20,b22,b23,b26,b32,b33,b38,b48,b49,b50,b51,b52,b60,b61,b65,b67,b69,b77,b78,b84,b86,b90,b109,b113,b116,b125]) rfl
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
              exact peel_all [3,5,9,25,27,34,40,45,53,64,66,77,91,97,99,100,103,104,121,123,131,135,138,155,156,169,173,181,218,224,227,232,251] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b4,b12,b13,b17,b20,b22,b26,b32,b33,b38,b45,b48,b49,b50,b51,b52,b60,b61,b65,b67,b69,b77,b78,b84,b86,b90,b109,b112,b113,b116,b125]) rfl
            ·
              have b45 : plus l z d 45 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 45 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 44 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_45) (eq.mp a))
              exact peel_all [3,5,9,25,27,34,36,40,45,47,53,64,66,77,90,97,99,100,103,104,121,123,131,135,138,155,156,169,173,181,218,224,227,232,251] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b4,b12,b13,b17,b18,b20,b22,b23,b26,b32,b33,b38,b45,b48,b49,b50,b51,b52,b60,b61,b65,b67,b69,b77,b78,b84,b86,b90,b109,b112,b113,b116,b125]) rfl
        ·
          have b48 : plus l z d 48 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 48 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 47 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_48) (eq.mp a))
          exact peel_all [3,5,9,25,27,34,36,40,45,47,53,64,66,77,96,99,100,103,104,121,123,131,135,138,155,156,169,173,181,224,227,232,251] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b4,b12,b13,b17,b18,b20,b22,b23,b26,b32,b33,b38,b48,b49,b50,b51,b52,b60,b61,b65,b67,b69,b77,b78,b84,b86,b90,b112,b113,b116,b125]) rfl
