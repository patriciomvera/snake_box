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
theorem chooseC (h : Labels f idx p m) (hm : 0<m) (hx : inside x) :
    Valid f (neg x ||| lits pos ((List.range m).map (idx x))) := by
  by_cases e : f x
  · rw [h.phys x hx] at e
    have l := Nat.mod_lt (rank p x) hm
    exact right (anyOk (List.mem_map.mpr ⟨_, List.mem_range.mpr l,rfl⟩)
      (posOk ((h.spec x hx _ l).mpr ⟨e,rfl⟩)))
  exact left (negOk e)
theorem adjacentC (h : Labels f idx p m) (g : Good p) (t : touches x y)
    (hi : i<m) (hj : j<m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : i<m) :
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
namespace Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4211067))) (.fork (.fork (leaf 4522433) (leaf 46734412128261)) (.fork (leaf 4440547) (leaf 4489617)))) (.fork (.fork (.fork (leaf 101716973625397) (leaf 39729766433)) (.fork (leaf 4243765) (leaf 138003676356763))) (.fork (.fork (leaf 83022725570691) (leaf 466329117457)) (.fork (leaf 16084282273381965851) (leaf 128108474212521))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bothC h 15 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(incC true 23 47 9 (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56007327) (.fork (leaf 871577492225609516479488327712) (leaf 44562194537))) (.fork (.fork (leaf 68723570810925) (leaf 442166977231)) (.fork (leaf 56628540203047) (leaf 57842559)))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 141304224768221)) (.fork (leaf 52615184480) (leaf 42548682827))) (.fork (.fork (leaf 130306960629837) (leaf 4309325)) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939))))) :=
  ⟨⟨⟨(monoC true 18 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 51 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 7 14 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 26 52 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 97318524526761) (.fork (leaf 4210995) (leaf 107211444477955))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 139104396091565)) (.fork (leaf 462973264647) (leaf 1188499817268455153417691201632)))) (.fork (.fork (.fork (leaf 54516201) (leaf 132505178595529)) (.fork (leaf 931005867666333557036501762136) (leaf 831958574674898568059919335440))) (.fork (.fork (leaf 72018749857795) (leaf 4391253)) (.fork (leaf 138005018271867) (leaf 130303738617901))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 65427854876711)) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 41206341687)) (.fork (leaf 53328528777241) (leaf 4292977)))) (.fork (.fork (.fork (leaf 105014166282395) (leaf 57236277)) (.fork (leaf 66526963769369) (leaf 141304358904001))) (.fork (.fork (leaf 87421576536091) (leaf 56318661)) (.fork (leaf 4391265) (leaf 689))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(monoC true 25 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 113811198713999) (.fork (leaf 124806583574659) (leaf 4588029))) (.fork (.fork (leaf 135804115935383) (leaf 55794309)) (.fork (leaf 43433863667727) (leaf 4407735)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 440421933773)) (.fork (leaf 4489677) (leaf 66528440279127))) (.fork (.fork (leaf 138005018599635) (leaf 472101184289)) (.fork (leaf 40133852209157) (leaf 1074605100974805312646807699506))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 38118957065)) (.fork (leaf 34636831121435) (leaf 120409073868827))) (.fork (.fork (leaf 56728311) (leaf 46732801187861)) (.fork (leaf 4399639) (leaf 125909316427875)))) (.fork (.fork (.fork (leaf 54860307) (leaf 95119231787051)) (.fork (leaf 123709085524113) (leaf 137997098901563))) (.fork (.fork (leaf 58384713) (leaf 4440491)) (.fork (leaf 139105066770555) (leaf 4407763))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57731273482311) (.fork (leaf 85222285795459) (leaf 452503003883))) (.fork (.fork (leaf 109412615250051) (leaf 53328528793625)) (.fork (leaf 911196409186092210184163819568) (leaf 467537224469)))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 67627146567755)) (.fork (leaf 460020114175) (leaf 4227425))) (.fork (.fork (leaf 673) (leaf 54139323)) (.fork (leaf 1143928535577249675705230409806) (leaf 44535523155985))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel))⟩,⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4522401) (leaf 4506029)) (.fork (leaf 4538837) (leaf 113812943986823))) (.fork (.fork (leaf 455724622579) (leaf 42817151055)) (.fork (leaf 123710025097375) (leaf 4506097)))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 470893077275)) (.fork (leaf 132503030833321) (leaf 67626072629275))) (.fork (.fork (leaf 107213323526147) (leaf 4292893)) (.fork (leaf 69826438094895) (leaf 4243787))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 102815008776219) (.fork (leaf 28039358603267) (leaf 141304358510783))) (.fork (.fork (leaf 129207850852451) (leaf 4563499)) (.fork (leaf 88520417992845) (leaf 54696447)))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 97318390046765)) (.fork (leaf 4489723) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 119311307448517) (leaf 51809779796)) (.fork (leaf 4588005) (leaf 55450203))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 53, 113, 117] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 42145980485)) (.fork (leaf 114912723574861) (leaf 822053845287203943693542834244))) (.fork (.fork (leaf 122606218076303) (leaf 57285435)) (.fork (leaf 4407727) (leaf 141304224686273)))) (.fork (.fork (.fork (leaf 56367819) (leaf 106115691307167)) (.fork (leaf 124801751244899) (leaf 141302345441441))) (.fork (.fork (leaf 54352341) (leaf 62127843418129)) (.fork (leaf 1242968575382764907675556429942) (leaf 100616656707719))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 476933612333) (.fork (leaf 4374809) (leaf 128108608430249))) (.fork (.fork (leaf 106115288719541) (leaf 43756789853)) (.fork (leaf 67624059232283) (leaf 53926305)))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 123708011454609)) (.fork (leaf 52228882915343) (leaf 4440523))) (.fork (.fork (leaf 4538779) (leaf 1109271653573455062324326170688)) (.fork (leaf 48453926946) (leaf 129207851573347))))) :=
  ⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 450892194535)) (.fork (leaf 137996964618299) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 4571561) (leaf 841863304062557166928214507540)) (.fork (leaf 139105067229307) (leaf 95111044505613)))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 49796268086)) (.fork (leaf 4506083) (leaf 4538769))) (.fork (.fork (leaf 55220799) (leaf 134702591025205)) (.fork (leaf 138003407790235) (leaf 109411004637315))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 13 26 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 112706183635021) (.fork (leaf 4407791) (leaf 57056031))) (.fork (.fork (leaf 66526426882073) (leaf 747749031476021552104815771662)) (.fork (leaf 85216110829595) (leaf 15940131898786537499)))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800)) (.fork (leaf 44964896879) (leaf 4489613))) (.fork (.fork (leaf 4440533) (leaf 48930482233353)) (.fork (leaf 55614063) (leaf 42682916941))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(monoC true 24 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)) (by decide +kernel))⟩,⟨(monoC true 16 6 (by decide)),(carry (bothC h 37 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 53565813) (leaf 4424177)) (.fork (leaf 57465681) (leaf 132503030849709))) (.fork (.fork (leaf 67626206978075) (leaf 1267728283084220674326203465856)) (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096)))) (.fork (.fork (.fork (leaf 16480603444543774819) (leaf 130307497500845)) (.fork (leaf 56548065) (leaf 1104319288916514748262704726078))) (.fork (.fork (leaf 54663675) (leaf 4276601)) (.fork (leaf 58384665) (leaf 130303739125805))))) :=
  ⟨⟨⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 4243837) (leaf 51407077454))) (.fork (.fork (leaf 4473317) (leaf 453979579121)) (.fork (leaf 42334217707533) (leaf 623)))) (.fork (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 92918464454791)) (.fork (leaf 4358513) (leaf 822053845287203943693542834188))) (.fork (.fork (leaf 4210971) (leaf 16516610251866202171)) (.fork (leaf 4473321) (leaf 461496689413))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(incC true 15 31 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 42686259806)) (.fork (leaf 113811198697607) (leaf 100617059377319))) (.fork (.fork (leaf 58203051) (leaf 4276505)) (.fork (leaf 457201197817) (leaf 4522423)))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 106113677861009)) (.fork (leaf 57662313) (leaf 68725718556701))) (.fork (.fork (leaf 575) (leaf 4530727)) (.fork (leaf 34636696870935) (leaf 1134023806189555049689116655690))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 4440475) (leaf 464852542219))) (.fork (.fork (leaf 99515801968661) (leaf 141300197695649)) (.fork (leaf 48051224604) (leaf 990414902064898750246514917392)))) (.fork (.fork (.fork (leaf 137997233119323) (leaf 4243795)) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))) (.fork (.fork (leaf 4276565) (leaf 140204578660475)) (.fork (leaf 95115071037453) (leaf 4522451))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 117111747322053) (leaf 50601672770)) (.fork (leaf 134706081079523) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 53332689936415) (leaf 4972718)) (.fork (leaf 911196409186092210184164016208) (leaf 57105189)))) (.fork (.fork (.fork (leaf 131403384741935) (leaf 66526426865689)) (.fork (leaf 85218258542619) (leaf 68727060930605))) (.fork (.fork (leaf 15940171481205268579) (leaf 56187573)) (.fork (leaf 138001260109979) (leaf 4325729))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (dblC h 22 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 45636067449) (.fork (leaf 69823216672815) (leaf 113809185431687))) (.fork (.fork (leaf 443643552467) (leaf 58022805)) (.fork (leaf 4235779) (leaf 96214716899371)))) (.fork (.fork (.fork (leaf 4211071) (leaf 693292364427837485998026178580)) (.fork (leaf 127007083520135) (leaf 53823291506))) (.fork (.fork (leaf 641) (leaf 128106594902153)) (.fork (leaf 69827109511271) (leaf 4588017))))) :=
  ⟨⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 29 10 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57613155) (leaf 132503030833297)) (.fork (leaf 53332555767837) (leaf 4522497))) (.fork (.fork (leaf 4432411) (leaf 4374813)) (.fork (leaf 4456905) (leaf 16228415060087103611)))) (.fork (.fork (.fork (leaf 120406926319643) (leaf 464449839883)) (.fork (leaf 29138736029701) (leaf 129207986053219))) (.fork (.fork (leaf 123709085556881) (leaf 137997098901619)) (.fork (leaf 58384693) (leaf 1158785629363652716749034520660))))) :=
  ⟨⟨⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 48929945346057) (.fork (leaf 52212482138) (leaf 95117218521101))) (.fork (.fork (leaf 437334549187) (leaf 121509793800269)) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072)))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 16516663028424859803)) (.fork (leaf 138004481728715) (leaf 1188499817268455153417153937504))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 100617059360903)) (.fork (leaf 58399683) (leaf 140204578824383))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)) (by decide +kernel)),⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 70926621089897)) (.fork (leaf 132506789388457) (leaf 67623924883483))) (.fork (.fork (leaf 112711552868493) (leaf 53959077)) (.fork (leaf 4211023) (leaf 473577759523)))) (.fork (.fork (.fork (leaf 583) (leaf 4522457)) (.fork (leaf 4210975) (leaf 1223161534422098876556561989742))) (.fork (.fork (leaf 56908557) (leaf 123709085196433)) (.fork (leaf 55073325) (leaf 935920755438411884356153589818))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 23 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 4424105) (leaf 58384761))) (.fork (.fork (leaf 4555177) (leaf 140204713140347)) (.fork (leaf 4243835) (leaf 4555201)))) (.fork (.fork (.fork (leaf 4473315) (leaf 4506001)) (.fork (leaf 101716973494325) (leaf 593))) (.fork (.fork (leaf 4276533) (leaf 138003407855771)) (.fork (leaf 91818818592899) (leaf 1223161534459014884902752075886))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 70926889525345)) (.fork (leaf 16079778123998781467) (leaf 101716973658265))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 665)) (.fork (leaf 4440461) (leaf 141302345244833)))) (.fork (.fork (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172)) (.fork (leaf 31338296188937) (leaf 66527500755017))) (.fork (.fork (leaf 52883652708) (leaf 455456154355)) (.fork (leaf 635) (leaf 121509793341517))))) :=
  ⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 28] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68727329169461) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))) (.fork (.fork (leaf 106114751783085) (leaf 4243763)) (.fork (leaf 123709622493385) (leaf 1129071441495703231432567619656)))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 16516663028425121947)) (.fork (leaf 132507057627309) (leaf 56531679))) (.fork (.fork (leaf 1104319288879598739917588643902) (leaf 54532587)) (.fork (leaf 114912858284177) (leaf 4227449))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(monoC true 10 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 72019286728707) (leaf 138004481663099)) (.fork (leaf 940910596906454227163330347068) (leaf 1119166712108040132263515553860))) (.fork (.fork (leaf 55401045) (leaf 4522421)) (.fork (leaf 69825364418591) (leaf 615)))) (.fork (.fork (.fork (leaf 114912724033613) (leaf 4309361)) (.fork (leaf 822053845287203943693542785036) (leaf 66526426767385))) (.fork (.fork (leaf 141304358772929) (leaf 102814739554331)) (.fork (leaf 68726792233005) (leaf 16516627844052246619))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139100905971885) (.fork (leaf 5014110) (leaf 54303183))) (.fork (.fork (leaf 4407759) (leaf 53331750395977)) (.fork (leaf 99517413531813) (leaf 58186665)))) (.fork (.fork (.fork (leaf 141304358985975) (leaf 4325759)) (.fork (leaf 4227353) (leaf 54494462076))) (.fork (.fork (leaf 4407703) (leaf 457066963705)) (.fork (leaf 645) (leaf 66528440279095))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603)) (.fork (leaf 57645927) (leaf 68725718556749))) (.fork (.fork (leaf 569) (leaf 99509627953173)) (.fork (leaf 4497955) (leaf 4587977)))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410)) (.fork (leaf 464718308107) (leaf 46732801122309))) (.fork (.fork (leaf 114909770817677) (leaf 54876693)) (.fork (leaf 132505178546321) (leaf 137997233119347))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 48934106603603) (.fork (leaf 58384717) (leaf 4489643))) (.fork (.fork (leaf 4227413) (leaf 140204578857083)) (.fork (leaf 4440531) (leaf 70926889607285)))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 134705812644067)) (.fork (leaf 55253571) (leaf 40669405231))) (.fork (.fork (leaf 139103322218701) (leaf 965653078595662189055595044870)) (.fork (leaf 911196408632676376074215096368) (leaf 57088803))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),⟨(endC h 37 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (bothC h 22 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 85216110796811) (leaf 56171187)) (.fork (leaf 138001394393243) (leaf 4260193))) (.fork (.fork (leaf 45501833335) (leaf 87420906365063)) (.fork (leaf 443509318355) (leaf 58006419)))) (.fork (.fork (.fork (leaf 4555181) (leaf 4440573)) (.fork (leaf 1084509830362490931464203714614) (leaf 639))) (.fork (.fork (leaf 140202833862815) (leaf 4530727)) (.fork (leaf 123705863954577) (leaf 106114751766673))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)) (by decide +kernel)),(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53332555767885) (.fork (leaf 4456961) (leaf 4325661))) (.fork (.fork (leaf 16480616639220310139) (leaf 120407194820635)) (.fork (leaf 45631544647683) (leaf 4407743)))) (.fork (.fork (.fork (leaf 46843117578) (leaf 4588001)) (.fork (leaf 114912724066449) (leaf 4260177))) (.fork (.fork (leaf 58384685) (leaf 130304007577645)) (.fork (leaf 4522491) (leaf 1158785629363639204299945443412))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 51944013910) (leaf 454248047345)) (.fork (leaf 629) (leaf 4210999))) (.fork (.fork (leaf 110512261111943) (leaf 122608365592731)) (.fork (leaf 141304224555201) (leaf 16228362279233740827)))) (.fork (.fork (.fork (leaf 138004616012003) (leaf 461765157637)) (.fork (leaf 124802288115811) (leaf 114912858317001))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 4407799)) (.fork (leaf 58383297) (leaf 105015105904687))))) :=
  ⟨⟨⟨⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70927023743073) (.fork (leaf 85214231765019) (leaf 55958169))) (.fork (.fork (leaf 101717107974313) (leaf 653)) (.fork (leaf 67624193450011) (leaf 53942691)))) (.fork (.fork (.fork (leaf 134705544077493) (leaf 99513654485013)) (.fork (leaf 4596271) (leaf 52231030431771))) (.fork (.fork (leaf 56892171) (leaf 30238650343447)) (.fork (leaf 1109271653573455062324326301760) (leaf 42336097181701))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 129207851311203) (.fork (leaf 990414901474535384244131266576) (leaf 55056939))) (.fork (.fork (leaf 137996964552795) (leaf 1049843277800734667185996464168)) (.fork (leaf 1054795642494563965795006758954) (leaf 139105067163771)))) (.fork (.fork (.fork (leaf 95115071070253) (leaf 4596271)) (.fork (leaf 4571537) (leaf 452368769771))) (.fork (.fork (leaf 4358453) (leaf 123709890928845)) (.fork (leaf 911196409186092209084383756336) (leaf 4210991))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85218258313243) (.fork (leaf 15935627749403353115) (leaf 132506789159081))) (.fork (.fork (leaf 56138415) (leaf 871577492225609516479488393296)) (.fork (leaf 671) (leaf 53331750412365)))) (.fork (.fork (.fork (leaf 473980461859) (leaf 4440493)) (.fork (leaf 4473301) (leaf 118211393167559))) (.fork (.fork (leaf 455590388467) (leaf 31339772813337)) (.fork (leaf 53582199) (leaf 4456945))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 470758843163) (leaf 106114751766697)) (.fork (leaf 67626341195803) (leaf 1267728283084220674327277207680))) (.fork (.fork (leaf 4358451) (leaf 136903762026697)) (.fork (leaf 4227357) (leaf 1129071441495734758279361364040)))) (.fork (.fork (.fork (leaf 69826438291503) (leaf 16476099295160590435)) (.fork (leaf 44535523156043) (leaf 139104127393965))) (.fork (.fork (leaf 463241732871) (leaf 4522465)) (.fork (leaf 54680061) (leaf 132505178595473))))) :=
  ⟨⟨⟨⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 21 42 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 58384669) (leaf 4407803))) (.fork (.fork (leaf 4309293) (leaf 119311307415701)) (.fork (leaf 4268551) (leaf 1119161876109595754168954421316)))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 4506085)) (.fork (leaf 4522389) (leaf 55433817))) (.fork (.fork (leaf 24740957888517) (leaf 110510650499207)) (.fork (leaf 435857973953) (leaf 4391281))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),⟨(endC h 13 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57269049) (leaf 1064700371882249584611865968782)) (.fork (leaf 119311441764553) (leaf 4243739))) (.fork (.fork (leaf 16512106102483017787) (leaf 812149115899509319876720771140)) (.fork (leaf 56351433) (leaf 5218911)))) (.fork (.fork (.fork (leaf 54335955) (leaf 62128917192781)) (.fork (leaf 96218610196615) (leaf 476799378221))) (.fork (.fork (leaf 70927023808625) (leaf 4522391)) (.fork (leaf 55827081) (leaf 43488321625))))) :=
  ⟨⟨⟨⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123705863905425) (.fork (leaf 472369652513) (leaf 68725718491165))) (.fork (.fork (leaf 38655893521) (leaf 99513654550581)) (.fork (leaf 132507191861423) (leaf 4489627)))) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 48185458718)) (.fork (leaf 990414902064898750246649135120) (leaf 55024167))) (.fork (.fork (leaf 137997233119291) (leaf 1049843277800734667185996234792)) (.fork (leaf 4571563) (leaf 4325717))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel)),⟨(incC true 27 55 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)) (.fork (leaf 125907840344261) (leaf 130307497681093))) (.fork (.fork (leaf 452771472107) (leaf 69825498701855)) (.fork (leaf 65424633258007) (leaf 53002939)))) (.fork (.fork (.fork (leaf 4227441) (leaf 88521357615255)) (.fork (leaf 467805692693) (leaf 66526963769417))) (.fork (.fork (leaf 26941189365777) (leaf 698225385127853240133640929290)) (.fork (leaf 62129722466349) (leaf 15935667331822084195))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 460288582399) (.fork (leaf 138001260044443) (leaf 4342113))) (.fork (.fork (leaf 681) (leaf 62128917192783)) (.fork (leaf 122610110881943) (leaf 4235779)))) (.fork (.fork (.fork (leaf 55777923) (leaf 43085619283)) (.fork (leaf 53746059) (leaf 4424141))) (.fork (.fork (leaf 138005152948451) (leaf 68725987057741)) (.fork (leaf 4555265) (leaf 99513654485043))))) :=
  ⟨⟨⟨(incC true 19 38 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 75] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 16223910910703919227)) (.fork (leaf 56711925) (leaf 47245819920))) (.fork (.fork (leaf 133606032564323) (leaf 114909770817679)) (.fork (leaf 132505178579089) (leaf 137997098901611)))) (.fork (.fork (.fork (leaf 141303956185305) (leaf 58384695)) (.fork (leaf 141304224768245) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 4440517) (leaf 66528037642343)) (.fork (leaf 42414448713) (leaf 110512261177481))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 130305886822477) (.fork (leaf 4243789) (leaf 757673105447744466510940487698))) (.fork (.fork (leaf 80823165411331) (leaf 62129856897103)) (.fork (leaf 16512158879041675419) (leaf 138004481728683)))) (.fork (.fork (.fork (leaf 56498907) (leaf 124802288148579)) (.fork (leaf 133) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 54483429) (leaf 931005867666333557036501631032)) (.fork (leaf 4522487) (leaf 478410187567))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 131403384971311)) (.fork (leaf 66526963769431) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 70926889590897) (leaf 85216110813211)) (.fork (leaf 16084264681195659291) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 55990941) (leaf 106115288703145)) (.fork (leaf 871577492225609515379708264480) (leaf 44025258081))) (.fork (.fork (leaf 442032743119) (leaf 1030033819615609698666218192928)) (.fork (leaf 57826173) (leaf 134702322573365))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 7 14 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 39192829977) (.fork (leaf 134702322065461) (leaf 91818415939715))) (.fork (.fork (leaf 466194883345) (leaf 4456897)) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081)))) (.fork (.fork (.fork (leaf 451160662759) (leaf 95110776053773)) (.fork (leaf 139105066262651) (leaf 4456873))) (.fork (.fork (leaf 58384765) (leaf 470624609051)) (.fork (leaf 97318524526737) (leaf 1129071441200555326253214793800))))) :=
  ⟨⟨⟨(carry (bothC h 11 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 23 47 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 13 26 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 61 true (by decide)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 62129856700463) (leaf 16512158879041937563)) (.fork (leaf 817101480593356630685620125706) (leaf 139104127590573))) (.fork (.fork (leaf 463107498759) (leaf 4456929)) (.fork (leaf 4260217) (leaf 58384657)))) (.fork (.fork (.fork (leaf 95119232573485) (leaf 138004481400955)) (.fork (leaf 4243757) (leaf 4227453))) (.fork (.fork (leaf 4440549) (leaf 4440469)) (.fork (leaf 55417431) (leaf 69825364353055))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 21 42 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 41743278143) (.fork (leaf 84122371432583) (leaf 53188935))) (.fork (.fork (leaf 4334095) (leaf 822053845287203942044074016780)) (.fork (leaf 57252663) (leaf 120406925860891)))) (.fork (.fork (.fork (leaf 16512123694669062235) (leaf 56335047)) (.fork (leaf 5014111) (leaf 54319569))) (.fork (.fork (leaf 62127843418185) (leaf 125906229502117)) (.fork (leaf 476665144109) (leaf 141304358985967))))) :=
  ⟨⟨⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 54628696190)) (.fork (leaf 55810695) (leaf 440556167885))) (.fork (.fork (leaf 4538829) (leaf 827006209981051255601953849358)) (.fork (leaf 472235418401) (leaf 4440499)))) (.fork (.fork (.fork (leaf 51132995575837) (leaf 38521659407)) (.fork (leaf 99513654517813) (leaf 4407707))) (.fork (.fork (leaf 133606166782051) (leaf 114909770817673)) (.fork (leaf 54893079) (leaf 132506252353681))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997233119339) (.fork (leaf 4211027) (leaf 58384719))) (.fork (.fork (leaf 4506027) (leaf 4243797)) (.fork (leaf 140204578791547) (leaf 124808731320451)))) (.fork (.fork (.fork (leaf 50467438656) (leaf 128108474425541)) (.fork (leaf 116008879808643) (leaf 452637237995))) (.fork (.fork (leaf 134702322327605) (leaf 69825498701903)) (.fork (leaf 4407687) (leaf 911196409186092210184164016176))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 467671458581) (leaf 131404458745903)) (.fork (leaf 119311039013063) (leaf 460154348287))) (.fork (.fork (leaf 138001528610971) (leaf 4292961)) (.fork (leaf 679) (leaf 34638307647519)))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 54155709)) (.fork (leaf 1143923699357457876775989264462) (leaf 4571565))) (.fork (.fork (leaf 4465183) (leaf 945862961526514563876414799934)) (.fork (leaf 118210990497927) (leaf 53689057392))))) :=
  ⟨⟨⟨⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1005271996146404661023355322390) (.fork (leaf 455858856691) (leaf 43433863553039))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249)))) (.fork (.fork (.fork (leaf 123708011454623) (leaf 13745036271621)) (.fork (leaf 132504104607917) (leaf 123709622395033))) (.fork (.fork (leaf 16476112489837125755) (leaf 4489709)) (.fork (leaf 56695539) (leaf 29139004497941))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel)),⟨(incC true 16 32 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 127008962797667) (leaf 54712833)) (.fork (leaf 132506252353741) (leaf 137997233135739))) (.fork (.fork (leaf 58384687) (leaf 96211495690287)) (.fork (leaf 4391293) (leaf 4440541)))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 53332555735117)) (.fork (leaf 16223858129850556443) (leaf 138004750229731))) (.fork (.fork (leaf 140200686117023) (leaf 1188499817268455151218130681952)) (.fork (leaf 931005867666333557035696324664) (leaf 127004935774343))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 22 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 31, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 478275953455) (.fork (leaf 132506789388489) (leaf 55974555))) (.fork (.fork (leaf 67623924949019) (leaf 441898509007)) (.fork (leaf 57809787) (leaf 39058595863)))) (.fork (.fork (.fork (leaf 762606125262424593148619816980) (leaf 78624276406403)) (.fork (leaf 708149458509379421723259224078) (leaf 466060649233))) (.fork (.fork (leaf 47830836387863) (leaf 1109252612881106658073752371264)) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))))) :=
  ⟨⟨⟨(incC true 31 62 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 451026428647) (leaf 137996964552763)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (.fork (leaf 4407723) (leaf 139105067032699)) (.fork (leaf 124807791796355) (leaf 65427989127267)))) (.fork (.fork (.fork (leaf 50064736314) (leaf 4588003)) (.fork (leaf 85222151577731) (leaf 55237185))) (.fork (.fork (leaf 134702859460661) (leaf 4374837)) (.fork (leaf 139103322218709) (leaf 109411541508227))))) :=
  ⟨⟨⟨⟨(incC true 13 26 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (.fork (leaf 57072417) (leaf 131403384938543))) (.fork (.fork (leaf 66526963769429) (leaf 70926621089889)) (.fork (leaf 85216110796819) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 56154801) (leaf 45099130993)) (.fork (leaf 443375084243) (leaf 62127843434573))) (.fork (.fork (leaf 4489633) (leaf 57990033)) (.fork (leaf 4489645) (leaf 1257824460501553204927940493436))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4522453) (leaf 53286355050)) (.fork (leaf 118209782145159) (leaf 55630449))) (.fork (.fork (leaf 5218508) (leaf 66524279136309)) (.fork (leaf 4489713) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 1267728283084220674327277469824)) (.fork (leaf 4374835) (leaf 4243741))) (.fork (.fork (leaf 61029808201775) (leaf 1218209169838954549289179250796)) (.fork (leaf 127008827564131) (leaf 4538849))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩,⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709085556937) (.fork (leaf 141303956299993) (leaf 4440571))) (.fork (.fork (leaf 4292989) (leaf 454113813233)) (.fork (leaf 42334217674757) (leaf 767577834835439091427274276902)))) (.fork (.fork (.fork (leaf 130306155323469) (leaf 67627817787491)) (.fork (leaf 822053844696854088489839919116) (leaf 141304224686305))) (.fork (.fork (leaf 4292891) (leaf 461630923525)) (.fork (leaf 673482905652448238364382052364) (leaf 140200686117047))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1242968575382764907675556167798) (leaf 58219437)) (.fork (leaf 96211495673871) (leaf 70927023808609))) (.fork (.fork (leaf 4342041) (leaf 457335431929)) (.fork (leaf 649) (leaf 139104664461493)))) (.fork (.fork (.fork (leaf 577) (leaf 4563499)) (.fork (leaf 4407755) (leaf 112706183602251))) (.fork (.fork (leaf 4522395) (leaf 56875785)) (.fork (leaf 1109271653573455062323789299776) (leaf 133606435217507))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 58384737)) (.fork (leaf 4342101) (leaf 138005018534011)))) (.fork (.fork (.fork (leaf 97318389293101) (leaf 125908377215173)) (.fork (leaf 65427854876743) (leaf 134705544192197))) (.fork (.fork (leaf 4440501) (leaf 4260209)) (.fork (leaf 88521357615247) (leaf 141304358904033))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 62125695688749) (leaf 1208304440598833875863278780520)) (.fork (leaf 106115557138605) (leaf 4366867))) (.fork (.fork (leaf 46173003905) (leaf 69823216607263)) (.fork (leaf 443777786579) (leaf 124806046703747)))) (.fork (.fork (.fork (leaf 58039191) (leaf 4268551)) (.fork (leaf 66528037642313) (leaf 643))) (.fork (.fork (leaf 66524279119897) (leaf 53762445)) (.fork (leaf 4440525) (leaf 69827109511223))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 29 11 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 57629541) (leaf 53332555702301))) (.fork (.fork (leaf 4588033) (leaf 99509896421429)) (.fork (leaf 1168690358751333829216279134296) (leaf 4465183)))) (.fork (.fork (.fork (leaf 18144022454287) (leaf 4506057)) (.fork (leaf 464584073995) (leaf 29139004465157))) (.fork (.fork (leaf 47380054034) (leaf 125909316690019)) (.fork (leaf 54843921) (leaf 132506252353737))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)) (.fork (leaf 1158785629363652716749034913876) (leaf 70927023824991))) (.fork (.fork (leaf 135805726941411) (leaf 633)) (.fork (leaf 437468783299) (leaf 112713163448397)))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 141303419248833))) (.fork (.fork (leaf 99517815234611) (leaf 89619258433539)) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132507057823917) (.fork (leaf 56515293) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 54499815) (leaf 931005867666333557036501762104)) (.fork (leaf 127005338427527) (leaf 7129)))) (.fork (.fork (.fork (leaf 53332287348761) (leaf 70926889590881)) (.fork (leaf 85218258296859) (leaf 16079760531812474907))) (.fork (.fork (leaf 136904835899561) (leaf 871577492225609516479219892256)) (.fork (leaf 657) (leaf 33538661785629))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),⟨(monoC true 21 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 980510172086854270676569718796) (leaf 1030033818471898054197563752480)) (.fork (leaf 473711993635) (leaf 103916265447477))) (.fork (.fork (leaf 585) (leaf 138003542139035)) (.fork (leaf 109410601984131) (leaf 4292895)))) (.fork (.fork (.fork (leaf 56924943) (leaf 4489665)) (.fork (leaf 4407779) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4473257) (leaf 58384767))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 23 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4211067))) (.fork (.fork (leaf 4522433) (leaf 46734412128261)) (.fork (leaf 4440547) (leaf 4489617)))) (.fork (.fork (.fork (leaf 101716973625397) (leaf 39729766433)) (.fork (leaf 4243765) (leaf 138003676356763))) (.fork (.fork (leaf 83022725570691) (leaf 466329117457)) (.fork (leaf 16084282273381965851) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 56007327) (.fork (leaf 871577492225609516479488327712) (leaf 44562194537))) (.fork (.fork (leaf 68723570810925) (leaf 442166977231)) (.fork (leaf 56628540203047) (leaf 57842559)))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 141304224768221)) (.fork (leaf 52615184480) (leaf 42548682827))) (.fork (.fork (leaf 130306960629837) (leaf 4309325)) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939)))))) (.fork (.fork (.fork (.fork (leaf 97318524526761) (.fork (leaf 4210995) (leaf 107211444477955))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 139104396091565)) (.fork (leaf 462973264647) (leaf 1188499817268455153417691201632)))) (.fork (.fork (.fork (leaf 54516201) (leaf 132505178595529)) (.fork (leaf 931005867666333557036501762136) (leaf 831958574674898568059919335440))) (.fork (.fork (leaf 72018749857795) (leaf 4391253)) (.fork (leaf 138005018271867) (leaf 130303738617901))))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 65427854876711)) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 41206341687)) (.fork (leaf 53328528777241) (leaf 4292977)))) (.fork (.fork (.fork (leaf 105014166282395) (leaf 57236277)) (.fork (leaf 66526963769369) (leaf 141304358904001))) (.fork (.fork (leaf 87421576536091) (leaf 56318661)) (.fork (leaf 4391265) (leaf 689))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113811198713999) (.fork (leaf 124806583574659) (leaf 4588029))) (.fork (.fork (leaf 135804115935383) (leaf 55794309)) (.fork (leaf 43433863667727) (leaf 4407735)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 440421933773)) (.fork (leaf 4489677) (leaf 66528440279127))) (.fork (.fork (leaf 138005018599635) (leaf 472101184289)) (.fork (leaf 40133852209157) (leaf 1074605100974805312646807699506))))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 38118957065)) (.fork (leaf 34636831121435) (leaf 120409073868827))) (.fork (.fork (leaf 56728311) (leaf 46732801187861)) (.fork (leaf 4399639) (leaf 125909316427875)))) (.fork (.fork (.fork (leaf 54860307) (leaf 95119231787051)) (.fork (leaf 123709085524113) (leaf 137997098901563))) (.fork (.fork (leaf 58384713) (leaf 4440491)) (.fork (leaf 139105066770555) (leaf 4407763)))))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (.fork (leaf 85222285795459) (leaf 452503003883))) (.fork (.fork (leaf 109412615250051) (leaf 53328528793625)) (.fork (leaf 911196409186092210184163819568) (leaf 467537224469)))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 67627146567755)) (.fork (leaf 460020114175) (leaf 4227425))) (.fork (.fork (leaf 673) (leaf 54139323)) (.fork (leaf 1143928535577249675705230409806) (leaf 44535523155985))))) (.fork (.fork (.fork (.fork (leaf 4522401) (leaf 4506029)) (.fork (leaf 4538837) (leaf 113812943986823))) (.fork (.fork (leaf 455724622579) (leaf 42817151055)) (.fork (leaf 123710025097375) (leaf 4506097)))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 470893077275)) (.fork (leaf 132503030833321) (leaf 67626072629275))) (.fork (.fork (leaf 107213323526147) (leaf 4292893)) (.fork (leaf 69826438094895) (leaf 4243787)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102815008776219) (.fork (leaf 28039358603267) (leaf 141304358510783))) (.fork (.fork (leaf 129207850852451) (leaf 4563499)) (.fork (leaf 88520417992845) (leaf 54696447)))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 97318390046765)) (.fork (leaf 4489723) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 119311307448517) (leaf 51809779796)) (.fork (leaf 4588005) (leaf 55450203))))) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 42145980485)) (.fork (leaf 114912723574861) (leaf 822053845287203943693542834244))) (.fork (.fork (leaf 122606218076303) (leaf 57285435)) (.fork (leaf 4407727) (leaf 141304224686273)))) (.fork (.fork (.fork (leaf 56367819) (leaf 106115691307167)) (.fork (leaf 124801751244899) (leaf 141302345441441))) (.fork (.fork (leaf 54352341) (leaf 62127843418129)) (.fork (leaf 1242968575382764907675556429942) (leaf 100616656707719)))))) (.fork (.fork (.fork (.fork (leaf 476933612333) (.fork (leaf 4374809) (leaf 128108608430249))) (.fork (.fork (leaf 106115288719541) (leaf 43756789853)) (.fork (leaf 67624059232283) (leaf 53926305)))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 123708011454609)) (.fork (leaf 52228882915343) (leaf 4440523))) (.fork (.fork (leaf 4538779) (leaf 1109271653573455062324326170688)) (.fork (leaf 48453926946) (leaf 129207851573347))))) (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 450892194535)) (.fork (leaf 137996964618299) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 4571561) (leaf 841863304062557166928214507540)) (.fork (leaf 139105067229307) (leaf 95111044505613)))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 49796268086)) (.fork (leaf 4506083) (leaf 4538769))) (.fork (.fork (leaf 55220799) (leaf 134702591025205)) (.fork (leaf 138003407790235) (leaf 109411004637315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183635021) (.fork (leaf 4407791) (leaf 57056031))) (.fork (.fork (leaf 66526426882073) (leaf 747749031476021552104815771662)) (.fork (leaf 85216110829595) (leaf 15940131898786537499)))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800)) (.fork (leaf 44964896879) (leaf 4489613))) (.fork (.fork (leaf 4440533) (leaf 48930482233353)) (.fork (leaf 55614063) (leaf 42682916941))))) (.fork (.fork (.fork (.fork (leaf 53565813) (leaf 4424177)) (.fork (leaf 57465681) (leaf 132503030849709))) (.fork (.fork (leaf 67626206978075) (leaf 1267728283084220674326203465856)) (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096)))) (.fork (.fork (.fork (leaf 16480603444543774819) (leaf 130307497500845)) (.fork (leaf 56548065) (leaf 1104319288916514748262704726078))) (.fork (.fork (leaf 54663675) (leaf 4276601)) (.fork (leaf 58384665) (leaf 130303739125805)))))) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 4243837) (leaf 51407077454))) (.fork (.fork (leaf 4473317) (leaf 453979579121)) (.fork (leaf 42334217707533) (leaf 623)))) (.fork (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 92918464454791)) (.fork (leaf 4358513) (leaf 822053845287203943693542834188))) (.fork (.fork (leaf 4210971) (leaf 16516610251866202171)) (.fork (leaf 4473321) (leaf 461496689413))))) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 42686259806)) (.fork (leaf 113811198697607) (leaf 100617059377319))) (.fork (.fork (leaf 58203051) (leaf 4276505)) (.fork (leaf 457201197817) (leaf 4522423)))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 106113677861009)) (.fork (leaf 57662313) (leaf 68725718556701))) (.fork (.fork (leaf 575) (leaf 4530727)) (.fork (leaf 34636696870935) (leaf 1134023806189555049689116655690))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 4440475) (leaf 464852542219))) (.fork (.fork (leaf 99515801968661) (leaf 141300197695649)) (.fork (leaf 48051224604) (leaf 990414902064898750246514917392)))) (.fork (.fork (.fork (leaf 137997233119323) (leaf 4243795)) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))) (.fork (.fork (leaf 4276565) (leaf 140204578660475)) (.fork (leaf 95115071037453) (leaf 4522451))))) (.fork (.fork (.fork (.fork (leaf 117111747322053) (leaf 50601672770)) (.fork (leaf 134706081079523) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 53332689936415) (leaf 4972718)) (.fork (leaf 911196409186092210184164016208) (leaf 57105189)))) (.fork (.fork (.fork (leaf 131403384741935) (leaf 66526426865689)) (.fork (leaf 85218258542619) (leaf 68727060930605))) (.fork (.fork (leaf 15940171481205268579) (leaf 56187573)) (.fork (leaf 138001260109979) (leaf 4325729)))))) (.fork (.fork (.fork (.fork (leaf 45636067449) (.fork (leaf 69823216672815) (leaf 113809185431687))) (.fork (.fork (leaf 443643552467) (leaf 58022805)) (.fork (leaf 4235779) (leaf 96214716899371)))) (.fork (.fork (.fork (leaf 4211071) (leaf 693292364427837485998026178580)) (.fork (leaf 127007083520135) (leaf 53823291506))) (.fork (.fork (leaf 641) (leaf 128106594902153)) (.fork (leaf 69827109511271) (leaf 4588017))))) (.fork (.fork (.fork (.fork (leaf 57613155) (leaf 132503030833297)) (.fork (leaf 53332555767837) (leaf 4522497))) (.fork (.fork (leaf 4432411) (leaf 4374813)) (.fork (leaf 4456905) (leaf 16228415060087103611)))) (.fork (.fork (.fork (leaf 120406926319643) (leaf 464449839883)) (.fork (leaf 29138736029701) (leaf 129207986053219))) (.fork (.fork (leaf 123709085556881) (leaf 137997098901619)) (.fork (leaf 58384693) (leaf 1158785629363652716749034520660))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48929945346057) (.fork (leaf 52212482138) (leaf 95117218521101))) (.fork (.fork (leaf 437334549187) (leaf 121509793800269)) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072)))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 16516663028424859803)) (.fork (leaf 138004481728715) (leaf 1188499817268455153417153937504))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 100617059360903)) (.fork (leaf 58399683) (leaf 140204578824383))))) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 70926621089897)) (.fork (leaf 132506789388457) (leaf 67623924883483))) (.fork (.fork (leaf 112711552868493) (leaf 53959077)) (.fork (leaf 4211023) (leaf 473577759523)))) (.fork (.fork (.fork (leaf 583) (leaf 4522457)) (.fork (leaf 4210975) (leaf 1223161534422098876556561989742))) (.fork (.fork (leaf 56908557) (leaf 123709085196433)) (.fork (leaf 55073325) (leaf 935920755438411884356153589818)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 4424105) (leaf 58384761))) (.fork (.fork (leaf 4555177) (leaf 140204713140347)) (.fork (leaf 4243835) (leaf 4555201)))) (.fork (.fork (.fork (leaf 4473315) (leaf 4506001)) (.fork (leaf 101716973494325) (leaf 593))) (.fork (.fork (leaf 4276533) (leaf 138003407855771)) (.fork (leaf 91818818592899) (leaf 1223161534459014884902752075886))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 70926889525345)) (.fork (leaf 16079778123998781467) (leaf 101716973658265))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 665)) (.fork (leaf 4440461) (leaf 141302345244833)))) (.fork (.fork (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172)) (.fork (leaf 31338296188937) (leaf 66527500755017))) (.fork (.fork (leaf 52883652708) (leaf 455456154355)) (.fork (leaf 635) (leaf 121509793341517)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329169461) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))) (.fork (.fork (leaf 106114751783085) (leaf 4243763)) (.fork (leaf 123709622493385) (leaf 1129071441495703231432567619656)))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 16516663028425121947)) (.fork (leaf 132507057627309) (leaf 56531679))) (.fork (.fork (leaf 1104319288879598739917588643902) (leaf 54532587)) (.fork (leaf 114912858284177) (leaf 4227449))))) (.fork (.fork (.fork (.fork (leaf 72019286728707) (leaf 138004481663099)) (.fork (leaf 940910596906454227163330347068) (leaf 1119166712108040132263515553860))) (.fork (.fork (leaf 55401045) (leaf 4522421)) (.fork (leaf 69825364418591) (leaf 615)))) (.fork (.fork (.fork (leaf 114912724033613) (leaf 4309361)) (.fork (leaf 822053845287203943693542785036) (leaf 66526426767385))) (.fork (.fork (leaf 141304358772929) (leaf 102814739554331)) (.fork (leaf 68726792233005) (leaf 16516627844052246619)))))) (.fork (.fork (.fork (.fork (leaf 139100905971885) (.fork (leaf 5014110) (leaf 54303183))) (.fork (.fork (leaf 4407759) (leaf 53331750395977)) (.fork (leaf 99517413531813) (leaf 58186665)))) (.fork (.fork (.fork (leaf 141304358985975) (leaf 4325759)) (.fork (leaf 4227353) (leaf 54494462076))) (.fork (.fork (leaf 4407703) (leaf 457066963705)) (.fork (leaf 645) (leaf 66528440279095))))) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603)) (.fork (leaf 57645927) (leaf 68725718556749))) (.fork (.fork (leaf 569) (leaf 99509627953173)) (.fork (leaf 4497955) (leaf 4587977)))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410)) (.fork (leaf 464718308107) (leaf 46732801122309))) (.fork (.fork (leaf 114909770817677) (leaf 54876693)) (.fork (leaf 132505178546321) (leaf 137997233119347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106603603) (.fork (leaf 58384717) (leaf 4489643))) (.fork (.fork (leaf 4227413) (leaf 140204578857083)) (.fork (leaf 4440531) (leaf 70926889607285)))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 134705812644067)) (.fork (leaf 55253571) (leaf 40669405231))) (.fork (.fork (leaf 139103322218701) (leaf 965653078595662189055595044870)) (.fork (leaf 911196408632676376074215096368) (leaf 57088803))))) (.fork (.fork (.fork (.fork (leaf 85216110796811) (leaf 56171187)) (.fork (leaf 138001394393243) (leaf 4260193))) (.fork (.fork (leaf 45501833335) (leaf 87420906365063)) (.fork (leaf 443509318355) (leaf 58006419)))) (.fork (.fork (.fork (leaf 4555181) (leaf 4440573)) (.fork (leaf 1084509830362490931464203714614) (leaf 639))) (.fork (.fork (leaf 140202833862815) (leaf 4530727)) (.fork (leaf 123705863954577) (leaf 106114751766673)))))) (.fork (.fork (.fork (.fork (leaf 53332555767885) (.fork (leaf 4456961) (leaf 4325661))) (.fork (.fork (leaf 16480616639220310139) (leaf 120407194820635)) (.fork (leaf 45631544647683) (leaf 4407743)))) (.fork (.fork (.fork (leaf 46843117578) (leaf 4588001)) (.fork (leaf 114912724066449) (leaf 4260177))) (.fork (.fork (leaf 58384685) (leaf 130304007577645)) (.fork (leaf 4522491) (leaf 1158785629363639204299945443412))))) (.fork (.fork (.fork (.fork (leaf 51944013910) (leaf 454248047345)) (.fork (leaf 629) (leaf 4210999))) (.fork (.fork (leaf 110512261111943) (leaf 122608365592731)) (.fork (leaf 141304224555201) (leaf 16228362279233740827)))) (.fork (.fork (.fork (leaf 138004616012003) (leaf 461765157637)) (.fork (leaf 124802288115811) (leaf 114912858317001))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 4407799)) (.fork (leaf 58383297) (leaf 105015105904687)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023743073) (.fork (leaf 85214231765019) (leaf 55958169))) (.fork (.fork (leaf 101717107974313) (leaf 653)) (.fork (leaf 67624193450011) (leaf 53942691)))) (.fork (.fork (.fork (leaf 134705544077493) (leaf 99513654485013)) (.fork (leaf 4596271) (leaf 52231030431771))) (.fork (.fork (leaf 56892171) (leaf 30238650343447)) (.fork (leaf 1109271653573455062324326301760) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 129207851311203) (.fork (leaf 990414901474535384244131266576) (leaf 55056939))) (.fork (.fork (leaf 137996964552795) (leaf 1049843277800734667185996464168)) (.fork (leaf 1054795642494563965795006758954) (leaf 139105067163771)))) (.fork (.fork (.fork (leaf 95115071070253) (leaf 4596271)) (.fork (leaf 4571537) (leaf 452368769771))) (.fork (.fork (leaf 4358453) (leaf 123709890928845)) (.fork (leaf 911196409186092209084383756336) (leaf 4210991)))))) (.fork (.fork (.fork (.fork (leaf 85218258313243) (.fork (leaf 15935627749403353115) (leaf 132506789159081))) (.fork (.fork (leaf 56138415) (leaf 871577492225609516479488393296)) (.fork (leaf 671) (leaf 53331750412365)))) (.fork (.fork (.fork (leaf 473980461859) (leaf 4440493)) (.fork (leaf 4473301) (leaf 118211393167559))) (.fork (.fork (leaf 455590388467) (leaf 31339772813337)) (.fork (leaf 53582199) (leaf 4456945))))) (.fork (.fork (.fork (.fork (leaf 470758843163) (leaf 106114751766697)) (.fork (leaf 67626341195803) (leaf 1267728283084220674327277207680))) (.fork (.fork (leaf 4358451) (leaf 136903762026697)) (.fork (leaf 4227357) (leaf 1129071441495734758279361364040)))) (.fork (.fork (.fork (leaf 69826438291503) (leaf 16476099295160590435)) (.fork (leaf 44535523156043) (leaf 139104127393965))) (.fork (.fork (leaf 463241732871) (leaf 4522465)) (.fork (leaf 54680061) (leaf 132505178595473))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 58384669) (leaf 4407803))) (.fork (.fork (leaf 4309293) (leaf 119311307415701)) (.fork (leaf 4268551) (leaf 1119161876109595754168954421316)))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 4506085)) (.fork (leaf 4522389) (leaf 55433817))) (.fork (.fork (leaf 24740957888517) (leaf 110510650499207)) (.fork (leaf 435857973953) (leaf 4391281))))) (.fork (.fork (.fork (.fork (leaf 57269049) (leaf 1064700371882249584611865968782)) (.fork (leaf 119311441764553) (leaf 4243739))) (.fork (.fork (leaf 16512106102483017787) (leaf 812149115899509319876720771140)) (.fork (leaf 56351433) (leaf 5218911)))) (.fork (.fork (.fork (leaf 54335955) (leaf 62128917192781)) (.fork (leaf 96218610196615) (leaf 476799378221))) (.fork (.fork (leaf 70927023808625) (leaf 4522391)) (.fork (leaf 55827081) (leaf 43488321625)))))) (.fork (.fork (.fork (.fork (leaf 123705863905425) (.fork (leaf 472369652513) (leaf 68725718491165))) (.fork (.fork (leaf 38655893521) (leaf 99513654550581)) (.fork (leaf 132507191861423) (leaf 4489627)))) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 48185458718)) (.fork (leaf 990414902064898750246649135120) (leaf 55024167))) (.fork (.fork (leaf 137997233119291) (leaf 1049843277800734667185996234792)) (.fork (leaf 4571563) (leaf 4325717))))) (.fork (.fork (.fork (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)) (.fork (leaf 125907840344261) (leaf 130307497681093))) (.fork (.fork (leaf 452771472107) (leaf 69825498701855)) (.fork (leaf 65424633258007) (leaf 53002939)))) (.fork (.fork (.fork (leaf 4227441) (leaf 88521357615255)) (.fork (leaf 467805692693) (leaf 66526963769417))) (.fork (.fork (leaf 26941189365777) (leaf 698225385127853240133640929290)) (.fork (leaf 62129722466349) (leaf 15935667331822084195)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 460288582399) (.fork (leaf 138001260044443) (leaf 4342113))) (.fork (.fork (leaf 681) (leaf 62128917192783)) (.fork (leaf 122610110881943) (leaf 4235779)))) (.fork (.fork (.fork (leaf 55777923) (leaf 43085619283)) (.fork (leaf 53746059) (leaf 4424141))) (.fork (.fork (leaf 138005152948451) (leaf 68725987057741)) (.fork (leaf 4555265) (leaf 99513654485043))))) (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 16223910910703919227)) (.fork (leaf 56711925) (leaf 47245819920))) (.fork (.fork (leaf 133606032564323) (leaf 114909770817679)) (.fork (leaf 132505178579089) (leaf 137997098901611)))) (.fork (.fork (.fork (leaf 141303956185305) (leaf 58384695)) (.fork (leaf 141304224768245) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 4440517) (leaf 66528037642343)) (.fork (leaf 42414448713) (leaf 110512261177481)))))) (.fork (.fork (.fork (.fork (leaf 130305886822477) (.fork (leaf 4243789) (leaf 757673105447744466510940487698))) (.fork (.fork (leaf 80823165411331) (leaf 62129856897103)) (.fork (leaf 16512158879041675419) (leaf 138004481728683)))) (.fork (.fork (.fork (leaf 56498907) (leaf 124802288148579)) (.fork (leaf 133) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 54483429) (leaf 931005867666333557036501631032)) (.fork (leaf 4522487) (leaf 478410187567))))) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 131403384971311)) (.fork (leaf 66526963769431) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 70926889590897) (leaf 85216110813211)) (.fork (leaf 16084264681195659291) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 55990941) (leaf 106115288703145)) (.fork (leaf 871577492225609515379708264480) (leaf 44025258081))) (.fork (.fork (leaf 442032743119) (leaf 1030033819615609698666218192928)) (.fork (leaf 57826173) (leaf 134702322573365))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39192829977) (.fork (leaf 134702322065461) (leaf 91818415939715))) (.fork (.fork (leaf 466194883345) (leaf 4456897)) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081)))) (.fork (.fork (.fork (leaf 451160662759) (leaf 95110776053773)) (.fork (leaf 139105066262651) (leaf 4456873))) (.fork (.fork (leaf 58384765) (leaf 470624609051)) (.fork (leaf 97318524526737) (leaf 1129071441200555326253214793800))))) (.fork (.fork (.fork (.fork (leaf 62129856700463) (leaf 16512158879041937563)) (.fork (leaf 817101480593356630685620125706) (leaf 139104127590573))) (.fork (.fork (leaf 463107498759) (leaf 4456929)) (.fork (leaf 4260217) (leaf 58384657)))) (.fork (.fork (.fork (leaf 95119232573485) (leaf 138004481400955)) (.fork (leaf 4243757) (leaf 4227453))) (.fork (.fork (leaf 4440549) (leaf 4440469)) (.fork (leaf 55417431) (leaf 69825364353055)))))) (.fork (.fork (.fork (.fork (leaf 41743278143) (.fork (leaf 84122371432583) (leaf 53188935))) (.fork (.fork (leaf 4334095) (leaf 822053845287203942044074016780)) (.fork (leaf 57252663) (leaf 120406925860891)))) (.fork (.fork (.fork (leaf 16512123694669062235) (leaf 56335047)) (.fork (leaf 5014111) (leaf 54319569))) (.fork (.fork (leaf 62127843418185) (leaf 125906229502117)) (.fork (leaf 476665144109) (leaf 141304358985967))))) (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 54628696190)) (.fork (leaf 55810695) (leaf 440556167885))) (.fork (.fork (leaf 4538829) (leaf 827006209981051255601953849358)) (.fork (leaf 472235418401) (leaf 4440499)))) (.fork (.fork (.fork (leaf 51132995575837) (leaf 38521659407)) (.fork (leaf 99513654517813) (leaf 4407707))) (.fork (.fork (leaf 133606166782051) (leaf 114909770817673)) (.fork (leaf 54893079) (leaf 132506252353681))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997233119339) (.fork (leaf 4211027) (leaf 58384719))) (.fork (.fork (leaf 4506027) (leaf 4243797)) (.fork (leaf 140204578791547) (leaf 124808731320451)))) (.fork (.fork (.fork (leaf 50467438656) (leaf 128108474425541)) (.fork (leaf 116008879808643) (leaf 452637237995))) (.fork (.fork (leaf 134702322327605) (leaf 69825498701903)) (.fork (leaf 4407687) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (.fork (leaf 467671458581) (leaf 131404458745903)) (.fork (leaf 119311039013063) (leaf 460154348287))) (.fork (.fork (leaf 138001528610971) (leaf 4292961)) (.fork (leaf 679) (leaf 34638307647519)))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 54155709)) (.fork (leaf 1143923699357457876775989264462) (leaf 4571565))) (.fork (.fork (leaf 4465183) (leaf 945862961526514563876414799934)) (.fork (leaf 118210990497927) (leaf 53689057392)))))) (.fork (.fork (.fork (.fork (leaf 1005271996146404661023355322390) (.fork (leaf 455858856691) (leaf 43433863553039))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249)))) (.fork (.fork (.fork (leaf 123708011454623) (leaf 13745036271621)) (.fork (leaf 132504104607917) (leaf 123709622395033))) (.fork (.fork (leaf 16476112489837125755) (leaf 4489709)) (.fork (leaf 56695539) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (leaf 127008962797667) (leaf 54712833)) (.fork (leaf 132506252353741) (leaf 137997233135739))) (.fork (.fork (leaf 58384687) (leaf 96211495690287)) (.fork (leaf 4391293) (leaf 4440541)))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 53332555735117)) (.fork (leaf 16223858129850556443) (leaf 138004750229731))) (.fork (.fork (leaf 140200686117023) (leaf 1188499817268455151218130681952)) (.fork (leaf 931005867666333557035696324664) (leaf 127004935774343))))))) (.fork (.fork (.fork (.fork (.fork (leaf 478275953455) (.fork (leaf 132506789388489) (leaf 55974555))) (.fork (.fork (leaf 67623924949019) (leaf 441898509007)) (.fork (leaf 57809787) (leaf 39058595863)))) (.fork (.fork (.fork (leaf 762606125262424593148619816980) (leaf 78624276406403)) (.fork (leaf 708149458509379421723259224078) (leaf 466060649233))) (.fork (.fork (leaf 47830836387863) (leaf 1109252612881106658073752371264)) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (leaf 451026428647) (leaf 137996964552763)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (.fork (leaf 4407723) (leaf 139105067032699)) (.fork (leaf 124807791796355) (leaf 65427989127267)))) (.fork (.fork (.fork (leaf 50064736314) (leaf 4588003)) (.fork (leaf 85222151577731) (leaf 55237185))) (.fork (.fork (leaf 134702859460661) (leaf 4374837)) (.fork (leaf 139103322218709) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092210183895384112) (.fork (leaf 57072417) (leaf 131403384938543))) (.fork (.fork (leaf 66526963769429) (leaf 70926621089889)) (.fork (leaf 85216110796819) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 56154801) (leaf 45099130993)) (.fork (leaf 443375084243) (leaf 62127843434573))) (.fork (.fork (leaf 4489633) (leaf 57990033)) (.fork (leaf 4489645) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (.fork (leaf 4522453) (leaf 53286355050)) (.fork (leaf 118209782145159) (leaf 55630449))) (.fork (.fork (leaf 5218508) (leaf 66524279136309)) (.fork (leaf 4489713) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 1267728283084220674327277469824)) (.fork (leaf 4374835) (leaf 4243741))) (.fork (.fork (leaf 61029808201775) (leaf 1218209169838954549289179250796)) (.fork (leaf 127008827564131) (leaf 4538849)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709085556937) (.fork (leaf 141303956299993) (leaf 4440571))) (.fork (.fork (leaf 4292989) (leaf 454113813233)) (.fork (leaf 42334217674757) (leaf 767577834835439091427274276902)))) (.fork (.fork (.fork (leaf 130306155323469) (leaf 67627817787491)) (.fork (leaf 822053844696854088489839919116) (leaf 141304224686305))) (.fork (.fork (leaf 4292891) (leaf 461630923525)) (.fork (leaf 673482905652448238364382052364) (leaf 140200686117047))))) (.fork (.fork (.fork (.fork (leaf 1242968575382764907675556167798) (leaf 58219437)) (.fork (leaf 96211495673871) (leaf 70927023808609))) (.fork (.fork (leaf 4342041) (leaf 457335431929)) (.fork (leaf 649) (leaf 139104664461493)))) (.fork (.fork (.fork (leaf 577) (leaf 4563499)) (.fork (leaf 4407755) (leaf 112706183602251))) (.fork (.fork (leaf 4522395) (leaf 56875785)) (.fork (leaf 1109271653573455062323789299776) (leaf 133606435217507)))))) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649167888) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 58384737)) (.fork (leaf 4342101) (leaf 138005018534011)))) (.fork (.fork (.fork (leaf 97318389293101) (leaf 125908377215173)) (.fork (leaf 65427854876743) (leaf 134705544192197))) (.fork (.fork (leaf 4440501) (leaf 4260209)) (.fork (leaf 88521357615247) (leaf 141304358904033))))) (.fork (.fork (.fork (.fork (leaf 62125695688749) (leaf 1208304440598833875863278780520)) (.fork (leaf 106115557138605) (leaf 4366867))) (.fork (.fork (leaf 46173003905) (leaf 69823216607263)) (.fork (leaf 443777786579) (leaf 124806046703747)))) (.fork (.fork (.fork (leaf 58039191) (leaf 4268551)) (.fork (leaf 66528037642313) (leaf 643))) (.fork (.fork (leaf 66524279119897) (leaf 53762445)) (.fork (leaf 4440525) (leaf 69827109511223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 57629541) (leaf 53332555702301))) (.fork (.fork (leaf 4588033) (leaf 99509896421429)) (.fork (leaf 1168690358751333829216279134296) (leaf 4465183)))) (.fork (.fork (.fork (leaf 18144022454287) (leaf 4506057)) (.fork (leaf 464584073995) (leaf 29139004465157))) (.fork (.fork (leaf 47380054034) (leaf 125909316690019)) (.fork (leaf 54843921) (leaf 132506252353737))))) (.fork (.fork (.fork (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)) (.fork (leaf 1158785629363652716749034913876) (leaf 70927023824991))) (.fork (.fork (leaf 135805726941411) (leaf 633)) (.fork (leaf 437468783299) (leaf 112713163448397)))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 141303419248833))) (.fork (.fork (leaf 99517815234611) (leaf 89619258433539)) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)))))) (.fork (.fork (.fork (.fork (leaf 132507057823917) (.fork (leaf 56515293) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 54499815) (leaf 931005867666333557036501762104)) (.fork (leaf 127005338427527) (leaf 7129)))) (.fork (.fork (.fork (leaf 53332287348761) (leaf 70926889590881)) (.fork (leaf 85218258296859) (leaf 16079760531812474907))) (.fork (.fork (leaf 136904835899561) (leaf 871577492225609516479219892256)) (.fork (leaf 657) (leaf 33538661785629))))) (.fork (.fork (.fork (.fork (leaf 980510172086854270676569718796) (leaf 1030033818471898054197563752480)) (.fork (leaf 473711993635) (leaf 103916265447477))) (.fork (.fork (leaf 585) (leaf 138003542139035)) (.fork (leaf 109410601984131) (leaf 4292895)))) (.fork (.fork (.fork (leaf 56924943) (leaf 4489665)) (.fork (leaf 4407779) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4473257) (leaf 58384767)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [118368613908542942973958,984185451737702101558333458,120139825651574157971476,984185451792022408108281878,120139825651606370488344,868114404279976009485094939,15575365796859936,127596536662731886638,3961659608259595000986059673648,127596536630518583351,8451416384296620163173814330,125899884663929966652,2520761214370643857659362973193361171401255171199058,8451416384296690531917992020,4586521565243456971681755225444324577396,126803903128046243966,122368679916897112198,3922040688347417082706274947207,4001278522268382470115626193032,4476666848432160529054060122249,4476647504438383016675815592074,36775956619,38386765964,38923702413,40534511758,41071448207,43219194000,49125494929,51273240722,52884050067,53957922964,54494859413,55568732310,56105668759,56642605208,57179541657,58253414554,59327287451,60401160348,62548906141,64159715486,64696651935,66307461280,66844397729,68992143522,170744811683,64987767122505624289470203400356,65205646987271490447110798676133,1901354979494,1907260625063,69233787912823995723732744212666,127989809984170758332,70363060031578063471875343061190,15624128417435861,15575371702440150,1038482444534174224814297,8507328170868614942659023092,125935917858995441919,38072566459522385006671518928236027660276000,303476245283290184458277157,65422822047841727147274217296169,536111751634637981537409972668829997,1761687081262,120541450544,120540664114,146312696116,125911208245,150605435190,148996395321,145238757690,146312433980,147384996157,32535322501045829548723421497921854,54766539073,265865153430275551564107400766810493250,281811264703101614960239757234191733059,297762730938119461884599637816354279749,129132171591,149533659464,133426352457,34482156471225555627140485267067211,277706899542842960045227449516322745896734059303248,2274974921054969528692450456992674895306503557583376725,114098213206,88065688506734300762017215771376346345883749060959,121467850038112489824,35846829956394706189898895317700298533867875,118260847290719539557,121467608145554379115,284473371815617910927690581047341781358,277703152805284826996348379192379689896417954009458,281815159004974888406578956432414347635,281815159004974887521045105129060307317,64908623165520406446452809338982774,48992479713681746457435693675903552577429738302490300033511788806064439743415685567,577667503016007844110834841784716229924077110835104492708146809290977281082814682903287344162648918737161149574465372224131545,3487149416215745158428337940380174318653372105868196359187481447876173840260563849214857727]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1602590073008040031709886227958148896940548450120854223042503535321045307577070931286656092730132098499416664423632432833379278481992089660406580043757382160983431612138859968408850351928025762552576645671042100513111222291916799762361878058498055978772302751415845081915311320038022255001075651999297151238700082740221250177085957568337248783951024639314657509377514841760458267421272148004121259586519714104121934280528526710986423168946422118873388095952443245997356174989323459496701047487491594398166596617896823446141468641132619253950172748389793707540313260889335417907450364657408940476706541268643562256103282627193197350121201449432854660537476146988008738730748878088816536054758678511227160459665557519640457882996496722893327427309616019555562053270271608141229146512126668387334476288838124448689784484422725337228164280759715185585652007566876220149288956353359301293600319577548994939812231120831936782217172090498005389169401029082280470194387804565145975093430049948942662939399236701645457271839071757446142381989115116046060995848070344193153678442623411367192073072306554670083364603101489373870377033114122789189324497582444979617361318447057684530559338201462754165935846346164978890904637461014013978607782204235534854914201832471234080700877239609875744606506455425670810857306947959574873052697486552288557685087659414004942829930332788560398849356931913376037490481803978254704553686089754851853651126417761140903467015842238068569801177538713054465203294225713965307977771958331600790629556705229759593485749020677894845549815596037207992723626223788134833811470579024372882697701705616521700048167953248012901359573395424072180492940116135100603239653824964233956423994131332228067922157427265618188060718458813757177539990055257246246975841749836036327738575800744280842074690955470014186542154652166080136844154649217703789775277300840871430012942815550335880251843750890554348657052557456220950529582783917389684546098788825534748204106406593417496781614113538070267763254949260876419659894103803873683746650376577424319860826182028680062430841997198230576915125391433900882479256035702300941507315458664689063946073704340989863077675408112436276520866882984316150511955433562921319913883932049413476136291019274023666912046223420736055917163642158981010847557099034316082193982883702908153880493761838758333346548445185635108195309266048195810086906149709408544555142665638634254934743252991571054023437929067091625430603356915447200447368045469331423541130070002651303465061665747150840037137828292595835885163097340678860523857655763609996402946099347460537871276957644872125923350134513880601119166671514962702479391967518953011615001946581546023969997115509836651029944764997017556929781327436650480535015302613848216348253929291867631483034779831137461217185569273344915626845822381787688956131207640628755527509168932480873181574520837854206751370834321741743848576254878222621361394872132860281673625046937560828662609968396661960717976823297342486042586527786446337937195623936243641582809355652848577454960470691882103792613869204513440968748973958501702008324535008127683358781338813927046040422234309132669635397418)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [244597424051107799771622916636940866169,4586566354429101257452281882572462297740,252573684006177816238196290913606439565,8153984033592630577723019920,4482700129461215894136961126892461298322,8560440773122258826367439511,38067121897598018521905897207672277835813550,301819652241778961920213428400104646117879026400,281815158975264327168581929053797487347,265865153430275555696232120871325012724,12163081962519085522770235867082249960479127441717462569718,148461097719,145775432573,150606222206,776155535083539293148083522613785181403404276024844996610392446204551427705554211749102421272964206493323815868165800870672720258641017990637066428954590592209359871]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1087366808540473841973949569262029132498449720682553357367284451251421089684474623685600390004968244725203723673096330271012516956037158991460380734563783714276303401417165930567648290752472094523758207734048973857534602402615517991560378780472131546702754376866238098478755810558404240646854342916774959597151934620967889710790575599385763305055356237875801662786817047894548033387980910439033684539925957402236179911688798589862330015828693408221017273957529264102795443819518509543618638691386537499678815440646894695729734214561525401412639739816985564224313797317604603381120208450355707066402384907248362946459967442935926066798155586635057035263933159050720171787643389557284079080582531928146495032920801853897187933457679313016684351093304928469872341034784521971167187871445612521972279082661111928618369241115727789594907171516472775036089380146812459629187455364527729864439789180518977103322746621241047521740496683605817204173398084235863421663076509146186181745049535592894509052153276377247874639375736542934673701324628870747584485055471788638757192419145541686508582350650469201332130132947848814361735631271457267829482728871619687990000731527112098937890269262004228050574337481551132110123731908530860305394284661482194042266019392929363525756180697967853807289306437063005670658950320437092805048727579029558030349013246687198655681076946866835220553883198954217446525623362732755474738815363186250076069046357602893404718303436484776619069664927656742316197017431250745680313930983761070155444972472068733923728456101807135406828184977487619287851768401301065052747385773395030696379807696034441867111692010886292096752523570148718567303631148030849741567429233629834556377700408077028072500800822066942093618274207324588973227716777729745288326106023407135051654881622374733689390709303634055976477436245614651186727430152097691231658528708121670636212790333974442045755665115670815780436154749717327744926898167814224836647306704552495563399818082707719667079944986342513002454963678823002208766001736817779154221228226428084136737328113996156331042453964376401851361086467983998448720279252104272976719532767477352553015421116818449531881622919508188582917746005587268682176077819206378428758184236076962840038636536490117572503326493915790363497198143345884448734333674373363254339354259938009929226899598438735241716239964354530756705161399672130152079215642362085029233292416067331983354766076744894093066238059347700955854624083363062190071399234556337579142592803210771611889602045779478523901615702849486365548445706126633444070980940906315550273059294212724667027020183864220248298845901033954055875358329796668020831435552789016027245697891162419614498556414469721697673761928272979339386264019614673492227686338503249793)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3644632100508856551023087981605,300617981765639708264612639233494828143406584883,328339924373105307060460657119346496564,15324652449207355,1797660382270,15320253865825344,145237709899,311057201673539447808240220712296158292,8451412842539906549867877464,1846523040857,1852428620890,121503641340619854940,1834710439005,15223485031093350,337644682622688423273093138116352283751,121467801659600868456,15421421283808362,148459787376,123125328636371276913,15131114779874421,119089606531404502136,126764729727234610297,4721985020816235739213540194724495856771,88066000847858773580431274631656733483131696583812,3268289863133344097525284803717,70581075010332554258768285504649,567179788214572678761046820105852053,147386045590,3693336544184603800,4615343940339763719919879951513,148995609754,123954087878666982557,15025548778312862,5070913132336882697309108835497,148458738861,122296565148254540977,127161046494980150451,1051739115552189626389684,8398524109233535368553403574,8345329897430965788102202551,126372767029025150136,8371927150906203168004215993,546821161010975492012520097137661115,38682441475266792854423040603865357403100357,4692738435204877347167925724912043529419,128386126751916299480,8451413137669663190292731099,125911340253,38944454999495923014058473184826595,121503834854666343653,126764681347112178918,123918058929422537960,8451413137669733559036908778,244591987909763624186192053007472301296,121936281575574476017,127161042247548441842,3367337155829698736964179203315,88066000728069408861265608118170708138271052141822,285804384960600707011213509683399038208,69235813985132034476676201387266,8533844405090736984523904262,1870148244743,41945271053836209382297112546186505,15122317612913930,70581075010332608579074835453200,225985960004830868458990729612585735441,15623750214063380,145237972252,69235813991036703948119510979873,303082726124846467286565897874597745954,140939793699,4736615763168766612058005986942802564389,303082563865569638664074849975632401703,4391827956366858866049715620698677941545,133427139882,69235815202176403069772645078316,69235818830280045900932190639407,36854108303537377390136681090593521368372538,297765327136073585753056527721607206205,1640342680438055076663058560496212151691036821623903555,14590089022248260,4021087984585618644093421294917,2439313500914829728055489241521398810154312,43893531317140859200334999466349898,2945645023641776499479373208924783398425931,297767761025218769955777777254577214798,281815078043705989663732045959830705488,121900248380509001041,76006292801014731719675900597689718104484476097876,32534807464790994680689261532157269,148457952602,4479511003385608198017682475027708089697,14827588903343458,127596536656289437031,249914985150582943811691784691282253161,127596536630517536110,2439314162932649477057553701424044519200112,1038482426519775446144371,297762730957926503398663511738679301492,244597423575720690355786573903255999862,534159084437791108390024095136322942,36997412994932236559293698757727617,1798197319042,122296560900822832515,1051739561584473791108484,4646336825053666954309271387596708222359,8451390411280825841390523818,86238410063006605020779118165563396086674875618733,1845984662959,1845986104752,1857798706609,42269611266746657269405941041075638,44136821175417624548523131210405303,730416145139295398599856786899428540779917382645847484,117432079554097223101,305742804907268296669350351100885472703,1031694024579704590013890,133425567171,1393956765705762571727413052665206011336137,30506536735829361033118341839623644,4480888184989329563950211087997578876381,301819652241779611036573086726954787344142669292,478604110534158560509286748265859687015980764083824179775705607668747754810197138394623051900077608091924304101507051561056048621,294727840996886766538938758167613121175635465715,30506011840789485154589468643825142,20179910397114210777793872777441969643737046765008950775,532374232392669761392716737023153656,8451637450077511537241462268,14836409692427773,12163081962518996319789441744609508992564619009877011338751]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1853130869104361110569689861900132887159034796469531070295440542720406302689746547850581256254359555810433041272787725300378354824227721022112664676944257115316587164922155167701764340453337745836067931397447176673380672471516058165748479827192253900570219122663687193194111885328634018745410016809462870368581823338281480184331624043748812983144402622489726518682494122325386797791020026717204367332676080121492839739697483206094203761596525928522486091740973180597690127572074839323018754407895834343488603237718858975481045651356081922355321575146787721179581174267450596075222319159063999053140172546288455552910713073422999403386952967767122273866225251036912987978676244755644727560956051467374772498764356448952702993699681032716905760997230973417264199758773458994159934388349331824803162181424200200410446655090227667024448225200921548394987517683535620502617825044384831224035612365003424315287556454766374603985472143504666599212474246104902168527794541329264718700252888316495295003210201172809923512061400561657504630995147925670351997957687174469731125920761562689124216150099658325672817367557954397659552607249640021220517041031216243359745963702710368669843138181463564155600055738001774066006354277522413039377763650608362397801739710253345228318433735543304102584202608415037990409461472106475287684452993223093654637868586571780123368994157405348334411705936617828955728582526370449172092134562507074985768255861077243226000762823850782827542767161735678044957262358260977327016580859978638190977410610390244612354401740376847577642598969006288390901800060235385263000094770731072053700104088655878051723771508559962147984111672140959777328083767044261422619312222884933079384936772987212939233160592861056684973692382998492885985394505769780199183352137616182542410709215231550963965236863909207514863233420519603279276580049206025399258588145914911364787324436629885263660314839719142058723960967352730583239824475887805401498581363288427202082634096199495214264843783111324254904792853774775780217726481853719370265353878514210615950900249225886915312121498764205018898155355731382591531632479417718265411801711481779762836268751567856202421287269737934044306828330306482989738394141634105355747163132587315211338723941843294178542351607500780344282972364996039026495229881001097062639189990544178590483345501528782947033846733923703976944135714679212759748484325310984671923801750154972527926138524156601384277396867673531450830405733563666842037360162208319608652873980720140579906984084305179331548945113069167581606008990323123513891294148820139020499321685970771001730489996455617926439469644451840203274405719252123118934043175817788743395684100619473187599607215261994501110529819560305961450261204426229651922940285277667036564562214773072193236556430189682432514245727395919838167423931150608523227777428702781241198537617155342303983906053903270760677485221106828324795937316119415662498839792586573540521376871995989912546207861204054406409814010683935725715540391736786427004364064442765123326282062279212421389245758516168902527716865064565109755626498475780765220527922070782224836372954344605411927845631620990766210393874074581352340613026383916322812586549483453807994056515995865562067690662345514713007036212669717206717335138182053352791335346905249866609013209038914559932915083086915056013593394677539998490753143393202915509205)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [67237149145333539506497916461064902861678645089798,67237149145334869059041965596307346540899144570381,4833217762395335503453115127310,25151445798269497118827035401328180,128386078372599273018,557107449792833064240269903010143978245745747076880838618133498371256303677246514109672884071380839016525197727883034978522715,570245937172533543342085039838235915655043082114680788724673652139894503429245780991394426817931518489592635196865592273507938,559173249695296879309640458428687000737917303675029078301655784819048206426037565948822507543066287468395482395446451021911652,4575714142308998702820921644672,1200341535689104328945627739820376253565197076204525192,124314375698778887819,2308597880853466532602515460541891543832205,560908521613376993684243416031332411724759074003925455629020228944084136976855304348167722031409201904398847197026919288772240,4338039321449963725856814864017,3961699507091521129016755230356,4337971620718603565688125331093,123918058931033347735,4912455596463784758257938601624,303472702211391326654404253,303467979844908465599125154,69235813991036703948121926899363,8451637449356935600889206436,38682441475266792854423040459743572257478309,297762730898501753850008625132058187430,29857420400348812579478538015905447,30506536735829361033118351235913384,37970849813664483375029323816408747,29857420399141067405525622757693100,297767842154864438117323086832750040750,297767842154857184562459473043582359215,3961659608259324778411347678896,4912437462133768681051288770225,4516285764802221305012859180722,3307908780684086572792720856756,2693854246634682870958395889335,3644650234838908665829292250808,3248480404358026903089244673721,3486193907448908483640414967482,3486193907448872446047302981307,5070913132336882697309109884604,3644650234838872628229737813693,3644650234838908665822849799870,3307908780684086572791647114943,3723878398533908756916214699712,3723869935610413541557664487105,3367337155829698736967937300162,3486193907448908483642562451139,3486193907448908483642564024004,3486156430305742534773857851077,2773092081736095763897082582726,3486193907448908474844321945287,4120135273887592216790255015624,3723878398533908756920509667018,4516285765982939033117443495627,4516266421989107470946063881932,4516285765982812925730270484173,4753961791930654664802058639054,4753999269073820604872522733263,4753999269073820613670763239120,4635142517454610866996138088145,4635142517454610866992379991762,4635142517454556817199781779155,3723878398533872701730916669140,3327718239459457803827758503637,3961620920271913868842934474455,3961659608259595000986596546264,3961659608259595000986596677337,3961659605898141536976525072090,4674761435005335316865116542683,4120135278462438794664872777436,4575694797429831507103957063389,4753999269073820613668615755486,4753999269073820613670764811999,5070913132336882697304813868768,4912455596463820795857493038817,203386325649000752713786837833012025058,3367337155829644687171580991203,27585315112239720600590357585598180,4753961791930654664802059720421,29856945013239396743135804331038438,36997383284371293782235699459921640,2700746729038265354126518819207201166890734,200237143608161020100471015685572772423209382811375,24442929023264137740714336674593275479185659632,8451637450077511537240413940,1774036621045,1810011363062,1810548299511,1834173503224,1869611308793,1881960847098,1894310385403,44785719597174923942692205560665852,44461201043516497215909049540089597,44947978874004137306083783570953982,44461379309302662587322272380753663,44785977091124784314196519618746112,45434994447018386152554990564087553,44786076203709068153779755927017218,44461557650050641426996599906440963,42512821916204311943080085215844100,4736716620114328340358944851130610751237,342953480047288922475410613373931755270,350928848021998417712833455735613822727,348270392030428585967025841615053133576,348270310920608090402807359425193907977,578212002633638396551788109022762762,578212081861802091551879200240178955,38803245693227757678421519636638503999543052,2809538049798570767119607160935789664573197,2853094192764450890442919110687055995639566,2918428407213271075427887035313955492239119,4736724327786593931330864671223300691728,350936555694264008684753275828303763217,146312173330,146312369939,146312632084,146312959765,44217812128272677170821682524657431,44217990394058842542234905365321497,44218069622222537542325996582737691,44218049870799285927118155486926621,44218168734806821381909232891008799,4331965884616523138721411773764789704482,139865724707,139865790244,139865986853,139866052390,346276550036751212157670131024632616744,2836760639152245844196677129530331121489706,42269433000960491897992718200411948,42269690494910352269497032258492206,42269789607494636109080268566763312,138791065393,138791327538,138792245043,138792113972,41944914447302065171209562179835702,343618012935360884847644034714212702008,343625801717446971383782336996761868090,145236924219,145238234940,145238628157,145238890302,145239807807,145240069952,43893095480028267547037878207059778,43893293574614250444038526504081220,43893650181148394655126076870432582,45516064608692549449367529447626568,142551324489,43080986879056419086454922309932875,144159053644,356910374003030539140900587506875373390,43567764709544059176629656340797264,147387094865,44542568424457712653901311507502931,44867027501375695995801217406474069,44867086978116139380684467528079191,148998494040,140937828185,140940973914,42594209048568778996280188279068508,142013273949,142014453598,42918648374063510722972253082228576,36723439874639479528638573882242536914818913,125503519517135869795,125539552712201344869,126296249811261003623,126332283006326478696,69235813992955435547764557420395,20449310455469747492804307183120487956132072446129969005,124314472455802132334,4571900057289818050750850008240311965552,8615846824533484254498002801,118693294010553800562,123125280256248846196,166441856444660025612660870544801242616807712010005406390135,301819652241782613457116206974009190088104286075,20581011483265365812923854936300720280941525098389673853,4542657041382540230140409335880746473343,4542657041382547483695327023655794907009,20581013675517821809278232241835222910283742357336725379,304763350607989629386302140837575629668492973958,20712714703313440129397779995015455235093195009596430216,124710789224084608905,125539504332078913419,4586521565243464228630873813984763254670,1390408488780130127207148488037570140361815667578433344985208722,125503519518209742739,125539552713275217812,4601143073207005451210001295472451393431,4586521565253371375722615702271308928922,8424816474508384708024342429,127125013299914676127,127989761602974455712,8533633080181671171888519074,121467801658526996388,119053577583770802086,119089610778836277160,120710959421247788969,35977481770104490161776920918995731172399018,7991968198422224904444123052,36483881088327079429238472460357376935794606,300704261058281823996997072618385000658876078000,372203636789060907202314665587238901681,362234426820674038155536112635136317363,364892882812243869901343726755697006517,367551338803813701647151340876257695671,4476666850645913948481252333497,4476665639506340921022762555323,44461062378515766234219331624277949,366884128112706469727761943774568814527,44217673463271946189131964608845762,362231830127459264172598619063587608517,27422946894268903300566948704786375,304413576891686010984105447355374999498,38620203875945421084112486671423436,3961699507091521096030601091022,281815159004980933183323050765439997903,281815159004980933183323050757386934224,2308629782568803804637782431802339120912337,281811264752620426047860531181550573522,40080557174451183692190109838809044,40080557174451331428278888808519637,36186334530543126292360011998664663,36186334530542978556260243550869465,297767842154864438117377160818630596570,297767842154864438560189097180766672859,26773998937976510772478590708946908,40729594281769365617581106337093598,32940752769725387986458703101532127,297767761342142300788023589052633585632,281815078043705991434781679190300432354,165505519041923444823851895927984101355,3723878398533656487157964773356,428481767844603475797272812430360571251321017526283921056751424749604646607454287796206,364228836632633012678396246828040656880,2983763296256173720537629672996855076001778,3049100169323353699370675084865398802061300,362234994638955638869040536237620140023,362234994638955640049776236956856424442,2967432401262328468139465179081774431311869,346278335195879209050946096813149067263]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 98347298901146043952113054988828663717377448075360749248809963669148793913268411817248238647345222231162174962538727948679701113988604878976105588143874322141049574311332254258809268966829424505768263092493347639658954178368543163075624498100764737526823832745529640257889642906258764956335135087406561099352822162666502732252039184238853738179362695025373762898637822972397638990112779318780518846160199556136070717963878988839586602290339843828257147172923177018944715655913429006441183210615976082584492805259094368467428633727426289408112982621095528350211577254139115542103720107423190275949533433836170879741242332778050413200406612423244241338675525433422736668341447948574510908070801311254787870763700946434450448124524038731975653889138797049726029909484892183897804324904902261347807970720174756895495937293012839532192600107249490894182705915834180438031052381993305352627560640564625779512656424637605126346460240180649751061159021970972286250626463250080831384035763979033578825404292161389570975572766907886393714661352830251244397086392919579983875894160262413819351890439169598717765320007658022405930555531208248238634647164194802661557974396961341912393821641237698618111112376587003940885797870582745473307299678698247525986102759820366282627536770846475434982753610207613112269690003346257779610119368332965124346772191585218888568633052571586900558807945955957861282817015109422434187665171645707339508844327572973476415030191447093547411687070460417916004470397523201071408938385466706732909513849131182162065669858544916468669065019750244727733329379709797671565999152063831629965036332639724771914358247839151082849649206091321828861206192277783767441092628965770841975097317084157831721195663068071351510785268805226011119775921329430856668082499688556037353093784580010702151883522772208614564714060373984091861592809640899087008957133502082772108479339622605729326026348281635359360593664669390882905074489435341616893580974714907696232093891987111789384820390889569072603523801567503576408483075407968963274701949647646596283455966167925800206512783438904446616036854930627645567949022786200483367730881724243176579479390052500586279679645376071750609030951321478180721326499176398178828483035350826649566899562690974887543182565487153195325046687589781359036890647395047180652385052794207018331367647322484014604527331562649735265915389771689159680160409761603844653789352842848833595156032021321937003335303451604098754736291416965583688180021068137916617989946792773083807594118025800260487433660455322961373195706794389891988371974679391116105738380546057827632080837008868317842407678782995140439503618136311221496449880087967758351056726280536389894606866029508587312370197092590885818461133084636528841201361189069612987936387968296751520203342481807868715473688341445816313513218965424974659040139729447745860370203646659525810192446830851408574054519942304060800968479280185804635570994432420511816080885031359545853419359087138390068333363039854843875492411659380133482349314414087843134198657413387223014172613061173368423440918313961554160405543544206123233719977800960576581748860994713172457814907898305680977300297215879626322692275224538451712618596905482290600951728625834785155466634628657814032890439352773450369022733607027415336341600196052482454137996578968098671512295753837152489618200911345517814423081702655661806700270861047783374679868862513276237175579494014999747624670221891029351011242173884341016860867125280197191241940863631089614152726456002333433722844920669097980873336063425749983254428231086835933097127629266305745997184179359890573780014791392685349093887321739880193725158087170010194083833821127810976480530210837951133174082860440003572405739679613964945837895223583975036749336307762473247476201215973965211734226546605400983139640503371186407919442676077276386328087732454277389485804)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2836714115766636157919455234969257122535424,2814936044283696096257799260093623957002243,2891159294473986312073595172158340036368390,2923826401698396404566079134471789784668169,4516284557057119418480484128782,10750206116544714448488429659591839153550268431,10750206123858064890678817683408032476820674576,10750244229500660261384961928487635270782687249,89161948669901344293439142774753027651331595311122,9278111914186125189591546844328878103845935123,7991961705168306560635377687,70525929286303105069512822392287519258239967696921,1050913588099670173245190079339332992505885,220668399459952862018772237913366632479,281811994919366157507995793282596870176,9833176905720042021569266969726311991319229376435102062629,20051239430799757416204888411770572072635895756970104871,4331965722297821560844891285104097335336,87876359228822973332572979791968429483563567432095778113634368164567091,1372732979283310111583297524346103807824970318821245264492337214,69691375927705657841269740214336,8207183557138646914501285955,294727497991594917001506678286882409308716374086,1051738321682768973371470,69909257002875334939249959606358,8615847119681389467405228119,4269898477597005912,29856974733472189069246165476153434,571815945098410383764595838694813746874635543236720956620474693031282761230556209615478052643467057655467351690692835032537182,565232676908339335781865885956937850,547040583466300097203948220268255361,528804409460183296001569242201823362,2414407931172433460730649663585242562062835322558597,2414409046231471458744746802032812169356543787112582,1051739150345117590460552,8315993670692772604119521418,8534839054684247048303483022,1051739150345100408494224,7991961705168306560635377809,8151539913357437611696593043,28558900526089675608296515823442069,1017796322570415817121887926671541647163846713623550102,168599625118822403963647984270149745979117014138372531263641,572681550304903623136524536368699554,35977481769942230884947707555599755115600035,2415138681991098910810517937542326241702542296848554,162077288181225239088250290956923725305212200412584431687851,38385009171417363980893626087945564464498780167758539802239829981129552956698924367844934693749236753090252940651464965522597085288629,3383846881462420180825659711738054168527491350783759536802795784083662,40242687687381390667784776989448400,1048517509072986083399889,4586521565253371361702729918281860061398,359576782283967649014792691971842218200,37396758211525594279265749879875762372960798163138930665625691507875412805862900428959911772723535420917279252703764577842562806683867,19784816082871082288658444337165121375508704442215143646,4586521565401924166416975551269754968287,8425041082045989695397927136,565394975812547989158280073147685091,367551338764195991251539216343724333285,69451851452853045021351550753000,1038482426519775445096683,13756431343044607233144216942736403666215912178257931704560,553719537952778080048706518720698724083604753996887079927756378923908040198628542436857747314844702849396704134753986820544757,4645012186074787019535572801782,244587119903628209580067151134613477624,305741993452414526947213056143098517753,1041729107541934894618874,4736716620163874957330856627724289186044,1048517509358860717889789,4393631044447306821712476560126812985599,8507248038050211569595914499,8507248038050141200851736839,4736716620441173526130781809301693176072,29856826167367962137818616701557001,29856974723800044138110248872810762,37402942344762236603158800780400907,92122550822068952294344057140749491279167672292797118047212310624311564,4736716620163874957330856627724289349901,27585225986601521151303505958017294,2880266270074913851650799570588103692654866,28558900489820572620072963615463700,4686203041487239998520209835652846741636489761615285284043901653383044018126948529247730261313645902407919767050766274471028431128,8533844848983537250785597722,297767842154853557047076814216054708507,2439314162932560339329948482020719013665054,570911811031784087508575155484432671,266530984253918915104137694902042499361,578212478032840907416926284342532388,570911811031784087796875900380322085,129130600742,38803245692984348953718776105847593370556713,4736724327756878534389210805982197094701,22068054025910384210657657361930542,1048517509020203082029359,570911811031784087796805531636144434,5199454558735441102699366062387,8533845291507447745933613366,70581019604872646338391249361208,3971621166606895749334604192057,11419293827322253826093745420911149172354455866,37970849810037262942093078085409083,2918428407213271075427886747050593991694652,4209305654149688762115236043069,5546280896577899459006290204990,70581019604872646303198287337793,29856964820279730161315023364266307,11419293827320306645432646288603562035399104841,343615903852027070285589522295644035403,3307929330356966651036255099214,2836760638908837119493196089317221006219601,102675976626564916107985216350159031800208614234453,3010985219048204716938787332697418735458646,13560271913813773459274348523261164090712713570618430626135,38803182552382542878616891758654970504026456,2463369306447898536225682407456088016484200205097306,528804409460183296001569242201823579,1363491687895880803161578777780525509837354505267341335990475111,4391781955663803750406031209049205348713,40242836246230734011486512979810666,35536663516926800410136913878686060,362234994718233369408034506071582579054,165313915770378732311850554071739040832746095541205489260916,359572968685790736892893469039371950454,40242836246226749388602029670439287,366887292782708737477606301156369897849,2967429076082324603288062675563905038326138,1363491687976698190085748742787655595893267029149616412301564285,317867902244478330172398832519661052210325756287,32453885830527166342785341260568967,95047782869120931401598419312052720382707773518410391320717084703139774831111487705696921696259050707624099148614963000952427575333693392812431197457245412628875,340303219753809863117616177675878439309,94017303240874187623720959104145949752459698901946896305789328,9144400007774760997438915583767573245673609619,362234183124696464034819830799212616084,281812643986190080376190481306280532374,578199039156478248738738522048010648,578199039156478248756772711766792609,359574915797112685091926811352596945314,4516256749549478838175248718243,70525527829328071072456206125750720041275318606244,281812644075321763204737861099017476517,9144400001793235046122191244657970749312866729,8615833542823565050775148971,200234333436561031715910377844959463587866887592366,36961719940942547579719393607487611235834287,1390571786524389000556387189699882952668271422316042687491447219,8965950482067695379643322762661866044380158394,249905248999747462386396920533100566971,249905248999731745760193854643511269820,1631436289504751168270377260731622077106806908810009023,2308609180265035884173507778092547077052865,20721134342739961851058189703889667921326156685652105672,1050912258384876745964016805034154018478537,2529435344572749249396751672838094228677509361015259,123125231877737224668,2308597880853466532602515460522100334533085,11463974962307238642503038789211743624110018130356993506751711680995,38802204917687013895478422843031132371425777,4571769440899326836681218498385951529458,1390571767095794217222443282985680003210066607261800909332650488,8533844848983805534307457530,567179817954151237337528235291941375]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 8018525075491450241765062704228328841961848281094327876169749373259779894703018203934990644324447158381030733027650450887899244595790864605677329725908873390415808522811370492185435004758933316355021687213895589454759652007322999861039986948740012413830837053042576243988618452456044190559887278367635093053647896553171989726651999755118153688433060612273872507093628532729771797925516407249114012523421028724466631198161375061991730458514979784108423505241917451626291349840422981555382426242433389353516976789138878055116723230630457097387463470011885815380307613815055140519600503562479624617863068959585448633427589170018225809673079557690281929251907446383652847015413322837126908285585007617867316386721330934550906732399924959267928881303442473252706895764726155916697070582580475318772027583568173047925252877678545592961476109506458066649868600752940288795148466827350200961381797859600035625638178791228727059899497734466655492899117064171606023834495533477297081477978649032262579065972946616298394253070390139022249505104924784597548509960061733956559840661737079030644246315883779415863818626325632829127980877721500409606895797646537574281181732292095408699148371307178188988998826212783525909442714283725895646832307605650414915529113735822641068967559162357215894665635306101677391421059314510008119014639597457002078247912831816322374699703243266855661225249418513729607282292209597099257266555518275506178022762136080317391627180999860174798525379341380098893793506066517450251686540652144987227022321639502481958718383994896136539423108840898967163499179467815640515289642178979674216122803813136694592368527011011226219118569783578268788905893446115694786433259419081219023977052868651425104879612315422173410691506436857595612471637594008746667373383019022599136344050492291387858651454826268433795133992049324120630270352841468392915925653312200305153271022783496906042978615673498366556610225098204614522867122146918138593833744600582398095291783840445871871687856496677593354059265284626498745667232248738461836965150227305175084658762966624881834422243497173935663603624809378977900365399946907998309857771334584798028615911056345427906845031254460866990195017148216016442506241958005701789347443331474224640986994948409981592514188982770743582970267033994840947689310046372454484340041046548243718372316784341281721626559812567369045852257772961491852902306543604694870689879601611732738688180366708342145805020490455114411563852941376526675754768781057101824975042192619858540433286289029312813278297263066430528609521668723232384463016676836228746831491438233909057266398547247765580987005916813421366985445588482270431407096163073804357904022391371117615389280317170827289736587189350563689391954427319289797773226968745932823310029880469769855192747821660166065637264130116830612283549569538886591018716344486555224872440245425444418793633167780768265991587854309209009819361977309978647907650533688416124306049082004929668109063835745608017556218181715618872609032222840545535617500335161791744681857909032556060743090325049553848343173830453451625574899813216953497194336380165288632592187705850732749251616130930207272682308253383963997730104407483758327898682314940730095132866876193699476703487379734211581922117111942044633593888713866619978762967653281123750581901633039687333791939444631924840034291935894650215851596517498666122113183566077246221430600431896048484300451251129510133185604619702366549955171117767781804033119519769532)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [8451637450077722649916709377,40242687687381391082118141999290882,37484279964356260222635596507978243,69909260629505039908664060516869,2308629783298970550369242567064440167209511,69907498015659915682935819311658,69235817621356081910089396624041,70580937397474190655024633322159,8533844848983805534307719856,70580937397621764607614309735094,5405867565875153068375946462181748557331428993962439452650174277917368,38772153333262103642926584889830446797154601075789302327028672237959062657251690587904480705872110124173171408023249459573933249501917,2983762629694529639861717364102877278542558,550772546841834485299061205658114787,171016477228976841759180617838366397257465014098662,1404231819866685801160564770897854772944008928593315232358865642,38802234160702921163622904360303588893793003,111085526832618237363735417769863255645050247288905900257188598,3049090863185741794790090728813299284122359,1676255429109109260498482363024176711849967727086377722,37484091780545179706202213289532175,3486349858879602733210840079120,6261846795815450021737220054090782409411031798240147854009490257553197654711062,51026438009009810189916979884477415901071915601416088450243363,227086119733475515893645975350178295562857484080923640942668733783041560025900,281812643976286560061907439098766039854,32453915510864520979688439368882994,5729401735823637531172971990635397788995275526027191238645576988171066,1882544196037971665673767313475935350422756865733872524423049367084985283800996685,129501055573666649608645171596359412138835074979775122943019100362922911238943672017627379449668247761392343888,15503666220983149981631797968251217651839517640672454001829717497738797238641813365635451260127750670883666,2281729976351487369941110964074440510398348747864753610949786569984797571969805095493877996377,2814918762210033680031198650955681013373787,229802758305416463094942299008292889455902937711654360891485428291819487370134,22717170333585490824875045145942935,699388052475694232569140140425267267357568782932500687983560727453,3510122642116294522833741125459646159383617686809382599796258373283278291618137593528556446,3262538640393436669619511315875415011234382708461753916981920566352799,9833242758427931755746848553231612156151940025467910134751,1458059232633339495187008331960763786789446144265035173167681159961809440760648355907475622882083556021638834992278262682779522543786284607899220461067232,314449995132251789661541251115786091188498293658386667981946112447380392252159883467315438070997860999490426549267977593614392649293339618,2971907123448395735879746927809194540418941366811341561886771676753013416509316075,489453305167487518125883264871729797188588807571526024205153692449366301580273,38633520396077424243626816949015382996180912421294262017215116632986955288454599916320465708607576491991496012295555916208608668392447]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 88217017295601255788859145884473533264131415947464543409666725957044861266745685713691510816229648300983438994220557437822094195376364256450611333826790378287596294014135754722742995117910821988030191372699015926179863730231191714517977685790725767304870547964161516145388438989099092013048643999597318874742965902490035674778527401284940753284134703202231174880990724986619757722759836565329086822799590866216092732260961534877723226891368607924656980190585867198015626876095355008759215279339836539965788692061380061066500978517407938577596139910071323363915789519018208436380058077657197433301985735579464635296065779318523534879856964852153018126677825434529933644351360041378560468192092368952821517909291105919761923594264899365914691130024222210161010819104926234283323831492497477503504517264781519437251558742467375452187065474118411159708183999324007317042383863891211921003651987853837696623544811933598002480574220611255129200621450727630507359876857545345105054292149270439197566459706590809007578824497421831034152767731503601593356486644021940234109381775922110737459943427839466383224602332090515978473545178550090430280635717145904573886354342806841201271452164000371846558550482269928844623751037472424950893179001740710937268764040006667322992102002239937241489528994288528139233669261192138222934008378824747742264762528315198003716045462253218892979688344271663857889744745590156566681028403301787234865659905464585459092150002838105517970705610876492677474175700513693394928158822118894402670677346954709108689923543912913093244873848060732359716558704150609532454837078826376232637198507836123577496289825469123061200753782983116859150673332325167916178208263354535570683877998483124647810261881704590167322805377934764694449032842081199518304133382565906136522207717669783246468665483880408293837149414499771501839068973027463968398637575826042931389127637687989694974432849328634614766967886996682842864984357118148639982905271320237971167243905980358299270630014232719087250387116595866046841210412611215257208296603526448052417416294757852822769044225116251355110191520108293022585047441398801927735704191215661269297095205743711423389845398205219580431684437689141181847895277038857705069336348542180232424231298439638160887779948315457366936168876815693505088097873379662129377241549229119657115229613669076129508925798369347572222877959619158755254871652198778246889710936206943570315867758004962890356165248455061137517743578943958324762676869916864514563655392176119355742926724594925901164333953801286071813630013718993010083561636069382550389726295381095867556573886597815402264911641521675243423663083865277537413898494800643120727996327569113676673250300004050982549529442107659109911579461383615160933081440029382783149546493394987440109222367271650158153756874388169032858548787894445805540328019787622155272863592684150143629158363077763864594086842898450639307603275609975232895322188710110528277256)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4716005907724294951614601653708591185657840515387180813751002734035399410138989737234447154931607786510527791033779740462372985857,11355362823364502300646723137252118942117046034370419462284130426014,2521397051790885893042191183632079512193350588636320,9833215819299001724662858401017272291538630223804027378856,3262538640393608330072540742172069950127566659803740365252330421230761,1458059212713899873995828480426285554362751526034869510121263105567849272910896286211852445020815285983945789174801796146415927601978004928003380451843507,68633069144492316146501416587958604598944979565590335973996780499889244951572572961400120087185464758,172871618438963827256614903271680432844209912467028817629075317697292085692300967271477386414706169106221333220322652291201832496355836799283114384827,10036544168538689116171975840282504817287601598,97848698764943302309621719459683363867837172134989725861486589529683789563707213834082512123936167491067125657290664778560983577731973673205553373420982303301060,53279632127729805591495520416937808298190719250294541823466894847986812954446567383204346110354445623958767475250936434181959901011896902824984350043587117152483614484700671]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 325982490987409601857299546492624833151200136336350092567009770323486858473520174113550469278068812264658392331754525554542005652268091792183919993397268893288221560751531905398704536142144904644452211191422779098037434072184802476902216019778351497763893254556359720308729977789233504634620292360182579104216420275811540714743697632723308944082460753490249173746168765939276222581511138560010591802783346788875820197127818281542094998314247551875997270530023043453007197025503935193911091212838571023489143865717543944681932060666422036111358461595180613253825006568757688345444795409331877902910113038635327102517763504618999110261902363822210395274961314551718387445108701327441760153220834934787576250686074593239870783969417795607604336730738971133176590389065415573371928107628982037779827342971233183162749583194656009027001924914306175717601114520530151000696674979115614210670178466838324685212615441519500036784151893049942813195922263499021782216302871020248625309052892996759734078464784856677122949178500206663326255981666189536835728935023725507539775130178910271654878704742932863266059985989755670441014366951624937221571037332961468445385259307074214317899480558822719487102536701481605275831659744800058728995000318277255543086439941750790868367119409730391175292746121632426607528491012924730325174973941984438375034887210527217505242159972955609080066424976690295384782251519769970074254414608410858955824106062035531354278783636880285986554850141687947602252959544017617260909001917522099447336677686550225582433801034981053596714321141486646584695204738836179590753785226598556680080252616525018865554313065692100084193609801370486704258780402478679748406738880141014876306996005385148499759392007521243224293252808886599888622027610558353747432947081577884515212033436716646014339056429822021042584573696787291125936054839163145056719556351513289252475520367247885819221281160845315169882544173922555396443392960542530601234390274801761799873520403247272087986768036261135182667641124429951193766040909261670445056097881457789470312928391691336419836265062562999606518610962866205603622735607340821014742852556916861998374813832871531311363675256557891871923611102614794959440079005119754853186309696349810616442872326436046114413387818940025570580033880930456391422975176668657603506922938487651750296775196891134523690413511784625427153567862983192932541012595095824136133206488757758878859706754293873399687947209010512172133085527241712026001333436270960005671656482813167348094318042578658249313573691917937055757584646298312033392483013296914810519689204294666138447279094939065714731803405866938185667507927811486858882873555214911495865974804512853725989437285930257064674383354784752614654369317)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [13364714111732348604591701054101844184423554263557134753314,307072032952570814113705351774661451302,1225164083073421865723159202506675373448744,8609122225337593204332505028066133956277575310,124842825506661604134026519710741879304596891714158470879532923738129996494236183730331473,21726775358824430018601245886479102885168061779111555148611845045404364876777315484498113699325330204315863038423279708650166965011176526272634706,22068044119972070678404813124149076,1381168006463547083116715781619960512316121573666067976500125528,51303043007484416097745031392339560854685267095747933828472161621331063268008107871,2220638290360642281013216047535344859054608286069126573471729391186422935739106710407182753657,1676255429421357812214165857122695000002494925193322367,11601157782727895690443998045787954927359531607042452383136176834433812833882578532763383893202876471368817066586488150691945963273314206832126772812433170408,29856974723795912049418941108756458,124842825506661604907035602044155007985786239950402213942744655246905733283177055961489407]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 7095487263690131384132754425576205757802200804923756655679689606971879067066513370721757088164987786054889235319444089700138574262777299076228487128065958125028422755736875236121519391724132717945183866580637043886610687905198062960836437655775046959779740779160929762098880981996893623352165118806013507922330157187805410397148071978060840923816859026470056038767487058719659463002871447822744563570492509778342339700522372800540050404753901257213881192982167211111775857617641509659954567389293936576447220167391117499006179512275734053739893942243876806676710860653885556309187754324916492505316160730726603690243617231844465253169420639758776297890841300811897578409830728634363957014968163328704189578299022360032577950694502693968456955717935031695981670240399280900340525151385562194910878007286946605958654280259436381198976159282109042916726510836261528534990820424070396646250800903193988778771728633732005304746771844920760054576534436871663177568862546961220083269268626437266545079195099993147502578813373735283791849670781552033842943128359306340314249554748795527783587661112084294903396445838916513852990248040734297251464713767724924575090610153574993323207858936065121011234352043502942052220605677495237622154282259244919167092507540898000969937014742426500829375675202346868885632265698240533879596589471325454395973914799205079006069339353235766925285827621913576190699625837959077441045124010607654832035090847224697127811658820323004186712720334738271033033483540225245710198383316806418184893495934099954983768117810476689768079378008566417090141589302696505665051897310487915207740525285436986820123110951047997922381396081629771510803585833546841312171752823078045807729724746679864923602054919108989934303512592272941886290260660258967334382092347394676162778301804540682656947831658902685657395407383116704585491488638995920614343575319921951530724430432445283975292936143386520944222045488809160739301618431457774170004991811977445587224118072549118098897549402733509243263397063956272173023164868538061229410617632990455625972447568295019932592171385903475816518965912342754771698623667872508801093470652302619227519812974714490578685934433785599277442181252999514820970452690770166182439319142613464635407215967626695948590258727362080416579704470618882424583388079634152886811299419988678010145264634739661740752987183898855020336228836636054701606945238564757540094001083382647885831439613492059999578255678267316162903562536047608889507415250088158793872497239010796600910676444901315012649601676717303017559973619873183641402551351342529996478115897403830719172918400234014535950661510092826265502040944293076049685419938288702833922723780926500897118700285440816636674893738321354133544656586260895473066679525458342188487909660432181946294079416)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [15239602722981152942753369390155640623264921868944252149413730939939742425665720557568,149024513021009330184012490262009893361534419689555954118370945655921088320618415211020334863193677989,36961719940942537676199079324445412042842418,18912295182126710757055003363584279732655759667,27720594975985934276699215233085214651872817228120118039789353104332136761,2853031051919156862475776914313937334706491,1050912258384876745963869231070550166872381,362235156987419769615671374736182616462,8507037007568299095548764574,50825570831304956444261155549784739613901966203755843061981605,314450011784517553140393286764414268443621385320064693638208482973707057768455924928460445937621415955332324990910055402457384210531459513,4481370963540687841429441623290903634363,120366430659855710951714104446985900392184712264232274420903458619272832336669958552691137,1017796322570415815792254203466390226587223114773537218,93181925666199792433888415922858827855506254864849,314486733021946489212393543281869059444189697492690970952930040805272717813056502634211987358655859179904646840108028231362687144277680609,398259111376151937208877702868347845508385847481078776231122706920,14693167805157726034649531780190511546918158298781849281045504997559266999323216585195,778631462027721892439395092772962888728529608664013330170704960659207299258952779845200111418886340520076932973308242548447018689396428572441561363208921543186948607]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 12908101349611324015722020734886876978621231905157775205190227163610374999898308948869824919798406190922109059940609579105518721690559319695677315972849060210567443916905301915123740904508373083417509484718186726440992409266571920168733874630217123119373795295935919760291960858865862297970804647464623230125576647075494817381842929319624556970547934293980206178223823035729789077164470265076481470224940242351765448695880661711582158699174281236912813586421945514920323315071563862411295701486312864572371261009914754117052780742677841846359699364190644527298778903058159874197931060400023883021735024247424954132814637596883944314159518089850845618965377542762036598362557365462826727558374075169788625317362267036344002362068632704105754401821644744397713711636656028327455182287865251310330974928506221962153532880982064212385864684838546467820579554714878017126796803282114841577838138030436477006821667375963969877289087292459143597231034295348567406473273472421087851743520536808839301736965126172608618551546881348113361011678064310178635966881903021006625794586765455235767195120521329177298129726329176616956509568991087383712101279601282684962218467033029191170420732428373552144405367402965879884173655126117433376911801381273789228263673032818768113887766055026565160515804980561861082086772838924125721749719861083465016983769344999977563892525646693519943490709407369235576575213830290311310607584049242016443998445543776391826613858227952583352382564581754302239586323496694367714945469468601249977736138310887144264532559579934191741252064804272905192455932325016896543620294820811973000325532903216850516176552610777099885152834808636926212299734685013344432763979726329680953449733518567872953184473760876599006642010556890336789037434769215641370955822689064736289458494467858821324359476209817351595387519469942933710991365817575567317981391744571237007951912360442809011133369654502128093449319023389879615406684692677394955381305935787553897254535338674321583093095626338739734458239794051085825616210614280374136078922123802683659750960315505113313295057854758890362772927297647607063822285644532451650670638029705692546209019385418801641748264337995626483330002314161302309182475766103458920915036937479092656321623734716770107266200955240206228586906958359332688626556663803567404469083932178641554346062720226660675404789819846938736164494754610555834970561819400149075072653610565833792994893041319446447391682427047888363543171303753591903961948308617293119482044114473832751159208204109114778188339400135387958006738494948300355307634711167685934387844836317418584390407612383643331858043084607678240204774653830106836151037963938802012591002653826753774490116533804826591445524204160970826296297127227649364374759771483402397261977747815926278384944613946470312829255644772828760)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [32453885830526723620927572768203278,4446990139331046305493632950800,2967419105087613117273942953059006972076561,265862232723678548598811133839222776344,1431754017124929261055774770654356232113469381581239910659007003,20179921359580829014900934813005015776459404092008145438,4685670064870276301197767141848815234850242474019498925751991033472100780560458283878805159385209987130970803146925749968094470687,578198365717096877491838188718498336,8615837084598515163938791969,554506273035526762797588609878532643,367550121552175152984178522314863157801,306406850997707571493576216103361847850,4731700714089062883372442415546190411500922390391115533760020447946353208415639851019549055571271773151574427373707039156952212012,4762839094442958753377473434215766058560999564577465036313204544798958818806035060653298768139824121929035363824933739426515886639,559878120757253355600389289494291004,544464754389713847982960342824957845101735299479073821172572349124192677571027445984136216514901841292576542518312280841626199,579418088739498242652542864737190613832662197090810190642248154174326883782647408394643096016901786978892927854135390911963747,1363491687976698190085754198604207723688377340734457255311811173,4601143073355558255924246928460346303078,294727497991594917001506669875113068501632393831,89075981407006541631097665012763724728373530215464208650658249468650092,570896480361783624690214555511235183,2497266305552110165917420525927781535243094725599868,29856945022911246220119567628673662,547040583465091171384333591093551745,3644650234838350151290476470917,4823762012526714855341767375222513566986315135870290633881982079339952387330780845746437866885014918670004845814449409602537759406,36659106227053290141240823937652605759567000389762184672038713717222252519718854345863606215356455644416009666181093699269866444399282,765278710789353760948183516326834354515700505228076250945300299326936312938077079640856477548273751418574162651163606518183464721758160467108598,2504645057800341886315318076258040196670201,281815158975263118242762268244865983260,1392033865684907182468528667165872956982948489744491474908778972440988580006521404734275131271458857169920150027306102431634591687455,765278711061934920608956345248817321837518763351634170738098619922664487979668572687113731914136556676391162860383064446870640027173901670916944,6277823169506392729679743815478377209817318090620617892704,6394106314968284855373442599518017766701548384972601327072805528448453378548874935902709063760546034059148858725961929037981819284488755285229413222,765278710789353760948844572295624603114652420536109021985128704009900594157361728436130883339510062764399351861603321803031055933783183825413066,91719442676308072739866355894954965266437750039503,13811380865308738985393133749687234965932512814050822484711559074693773501852275152077184428213882517616562034486672876383855247823536113694537786329,320673551709033749739735046857913613717433639116382711412305096854892845925526497205150738331911537310037423503793862010799233433868542938,11196286375336947703620743047585561302916441054,93417811375642702960903674604935833711446540517268473138812660467602050641243676364136733684242143701511425087514380218485620173460820042736,1388946971393229857689297572552810608406282792124114655970573265715733058904036411704761442642566825077918780964878999717379658205064618174284419523781619,3564397445279358530155508173815606464104453116229873847851377020996798060467141103373807180254054654074284672395246482247839429308386347998687318227631153231722679930900406312477695]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 32536296394319416217658394952850228840095048516647774718390528542306881488454147806688784901765313030033655452353258256794950943451250718669574355126519850125623233657141260001692105224813512729633754219023723749054069249125034555422344114251112504470655047794769539364153492978444859013441892697019562073026346690413692737583605018790844534470927365048220371070273049105678834422605539789297990127444156449441721302396071623970779168857984012456043249739961683974204363968752313829040512059912578644455978045333273661328722257489838413775137108244552596886509760191189165411345001217222066032400529074591121481915855997788477428220906507753923700191469218524997706390887211467527169415656874333975086909080092816008232736513006137067250509288874671775094889938637176439443617880912154377901513131690182573458380058769064256006765426000783413128521882426539833419431137513627542685958733522964658430867602673147805908960535235389756497474583618306365190731993001943854040500405741841634797497032832109092001557820476419284208081088920817429820419420157195321626516207834856340681989576289263667871695316317507863422621196927243907047978675103064481794975861644030825204440706346048982809361878950929689776104814565158704609460030920866315802988056286904624826892322153510581240933157411043099768793042798048186888364378088294391824383081033000192198765816731041487236826660027614980642272997291204208315764828695748566165685491386348055259430820502054398773999568141948746037951309245600907907425646820548126496907668815254326589551475126423135194114748364532107720495483507848452835996959590834959688132834170449879702666818540947466942666246270779716805538260393275246241259098163109747790808738169645684468637473919425447263390548104899150760175561360126399060912745841438677894887093825538455891769301512804289359172614475471582490702814341601501285678729043277278986254760819067196882131859889354920782203255265487247263216341623241534344406109564931111517913041444079968394761315088420163337755588541484829545573452507500089250854017847231837058092589855895975901336227728556088729585957543043091555794159021022881320448736684742819084385417910961417747533325761722784518645964543891536241003822378346523863838212807770022961126267218761306633792421787012613583511921696775502875767767733572741295611481674078917687843415473229892022604923834443183897030215322990814011972347750421912767410870179206736660106010132703562184483009771257573148862750750179857661131915854850658581870202663829749578601136146732469075418409277602929174899249532734019225420329955147875377494498179538644198167611277620615874588320511458299922204360286715489588231182417990451947623355139227050748321693987238723867984053592932414224559296082352302488399791656844718868973309907007180469449718138312798953329208716217185202489517664777154861108261479013604358246422466899474983826433401522251973736388582342203722291959712126295104059957671920933438265445809154389182796)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [32453915510862602248077800548443187,320673551709033749739735046857913613717433639116382711412305101378352629066100670690151517932989716925043890564580256358312310184219878462,29856964829951874786206165306418240,8262800934413441773003252829,3367343201196612512266693289084,11403541427692081750706221696463501039121475282219518400286340555539062882420189233328141282450248699148045389471777150195082802768225571,8533844848983537252933608742,70582540413481177699189735728424,249909548939921379580945111863378224425,249909548930010604531152761171725690154,2439314165528827620513425747496708023002411,169926008994716248199385415602199375792394793283043440568799302313228525933858931770383480078140792194827921215649753526899418416,22124517204281470018728824261785700721086604597,816262669177585920450886199633687722006731311022730676809806292285,6686879733057806371059896534898858318679662121858266956215591246243141,8451413137922018719575451095,11403541427690759638768641199265597208505409740139861590920411993100493584829640421745668659758598320727165958902081967771032756051617249,413071464877004020298538160179920097273438591251620193477252621811,11715158929907662399225114027651243449470530502705988632172468427383848424652021981426063638703986600325470615488668914849974255782149254313828550424435729919]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1118586940666361005766469574435581430798860335823786171760643255452700800244317593737856987239779694587178385041722262363862264428057488295546775205064981640553291398840712558987393673043194114753620738801752661430005320172145804746808135263373307525975305026499744079695822698485163850619607993725550294739671990859851613945006794693303663955201554353286606917547516821626965330783988760348454294632127724860045647635847387205526439387691642818823553959685409410356851585594352011756433236342125180375361919724229010948832469435824979571896872020565149579228626021716340016129571121057632773966997068137293593810176217201428877388863291927955924925662080437837952251559892219440488259399682298329745281483193930158925558069125949399957035192258647212645174331665887729262540992522322957813340385978503699087290146324981299335578206380327491039245047168137542863778255140552962841431233616097256320076909342604470448546020447257835990391890072920955495357502604068477517078682771985073576400443930807048593586477974059521187544239883241027335014883589905648230360029521549741449139551329233556358284819462333987635311170978172386321192674831545938844051059382288290859000653202186453673980609101067304184529460890362157959765401929006722170816443886711134930662478774729998221625098983893448260096941579548763722645910924658166481589635781183118897724957774718930167784396046690525833598011833094273349189002523949384928467368672906887183204931151235596435322962826124801379510370120256064080061001676648664851094573838450263026594442353081758320751658219703661579266771888997046731422002904726695993409157152032411934518405289854416412534683483664210583216931947517437827173652885874879776589861535444701815406106038788299080315276952815119494066503372908206313986742854488269433598591715747058433513491220763702976938736550103100215895195384127579576155494399313208519494878905577107428386547959943855995370079524397934120802540625344878607055436849551160486988923509768545082573495255966782694037908559991148042928982287585588273902900653335071003965256948817683178660656229455934834370035484040314135489111553313769178491377671266841779258951146117996702763098322299264461281019500365655686148329737619501703864347296061873501164009369562681249324356426263515009305917953777451280959055691133288675025569685283420358424633703554569173130377190114860933236620292382296997327308349013986661998824549577145739147284532171572795622332097373614515630015116335430943325887807851195041816218409574547210266329613983508586128984705154269322899240356334067887368445251407101365977503006662460142703270387758131595787085585945611136593779002925250586626773365893171253015068771498818532478141507434321600333570501948843225665835145810182732309072313208686014273308526880846142743647765873020406651874348904)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [38644596311984993277871838430864369319711233195366063256597035962003713955120125105480708944793266127400975509768549173860910749558498,24759336080182067568970331796075789240310623229469209043043139378633410588308491469189475942142632330059846449463722680778581875540207331,25168182862598346444904326438012791790884546494855825451951477615672520187872277801060458408169124335687775367867247405866195088956303076,1661572035295557980846387144065741081449545811363309664084321408725238972372959502228393259860911602268704907831986895210542248029688785983874789,1649377705020886136192552779886861525567715349868524620526277826851702364018194792774798314145819836756361833882293900589856904374691566119397094,1670717783001561864336762917199900748360918657484398446752854095130391428639033034318589469147230426402962213294256641176056255770936700882233063,1682912113276233708990597281378780304242749118979183490310897677003928036993797743772184414862322191915305287243949635796741599425933920746710760,24895618340987493860948330010054790090501930984598081179345918790979780454829753579813136764151462998602489422264897589141119613345572585,24577626399108165846333000844103788106722212889297379527972766828838250766280141988357928179464191438669655819062156136295198225133053675,25077328022061395583585660962026791224090341324769910694416291340774940276858103060644684526829903889992680052666464133624503263752726252,4823762012526668064256881933325579068622577367638435414155709640784278139784590135745899889244834787865461561545195813943535314669,39017177862751398064828487973867365197160712953324004302361635726586427989615752284027103815150691255405310973848096541670576532596462,38268557044347194099556943245720859635183718383229926802611042448321688819784251836448426046680482158718045486445490761603177395627759,38268557044264531842717403339891835191376825092955973916000747578448076609112960579065819548409679285359627220639523522088933011859187,319665597566037973105141294148444928778129996658911218239100149343048912123282976838872390210933577329411866708305632930442463011097650932,199140125148875836401451665679867146009565224937208,3644646609242095474844290688763,313496024868200792482148133228289159752380251398332795656584172105741735821361231895156709767444924276104447329537874636207244815414437641,1038482426398829167847179,294727508881296651702998417913996267769861089036,4534716612285082991256192522135548417007764620668332876603883706629848796233276642816932003109070695861381678276008157017314273037,66777414970224129181101864101646,34400878286054996355003299541559055,34400957528725801118401359754045200,36348613544293647046421249882334993,69691383182590831029883487758098,281811264752619217122040870372619069203,4912455596463226243725028271892,2693853041988778158984962549525,4736716620163884628737413544757686576918,30506536734620435123429530490545943,297767842471780715394705284837880637208,1312281020978767686850441611744144589465369,29856974733472189069246165207656218,29856964820279730161315023095768859,32453885830527166577005508574848796,20771574463036098655009667813746461,3383861691404532992760403876538314652855305918734834895247946810238750,126764632968600561439,69017936546041208619382311560992,37159860451945015056376261521811233,26773998929514030035176186486007586,2891159294473837759268880926525352141465380,2836714115766487605114740989336269227632421,2967429076082324593615475382893373967214375,3010985219048204716938787332644640298280744,2923826401698247851761364888838801889765161,42513475595700098015007032667318059,1200338977749028567086497827390742859816265721188886317,1017796328190263517450811250754072688138334700111505199,36150237397955795542864182014951662362775572032647163426668018112774975683930168753669847131571848324296005267807860941270669125068593,27585225975720745908779091045033779,28558900521253972311823613499909941,24621389435347596529836554104179475899935205175,8533844848983805534306936633,313496019311353741935817766460905849783978366264126273507145224086117563757748438992152298530606799918109621454984629113400566112921429820,4736716620163874957330856621126145681213,330331980821413756529570886754030069566,4823762012526668064256881933325579068622577367638435414155709640761238866393227571959626738577805401095627882783288315857390905151,323717199973947152622127718433542591802895739905873351277398607897176913955484165311001862588766275835455159209929185761721130040235763522,39143768241303865516562272096782306836598337747597083222373427410329955813747584364452529620692977376151280825735508678405342797866824,4823762012607420014533532367269064110871434292846545209842712930477577479296027145364907028519844189526572874275731585383683696461,4823762012526668064256881933325579068622577367638435417774543726768192563866869831219533603851513602755827464528247994812156979025,532374113550425989996183958428165970,766335836433808616187101139817072593343417685661460307,69691375926674459633988532283224,162077401921128885741340152958872471186845817359661470426969,316585083893671599092899680036390436707534687315754088281946928959167045501597903460918769439767152305812841671922667675856433747652093788,323717205519965445807712898973250490224570872501541257977939948375247743739595187679221025609587265747640833817813578571196264021064001374,319628721047598008170831660942791670146158789206195979854095954002613496764183002092853404545112533291345188135141075041019897936068323167,21038361724870503410903033591707306528771634043867217908589687780009059863863802510175451930684833537542731121942013674260322503915957699857196898,126767874299082418024,19784814621280236525132778929081684659329011010047682410,39027224729773675872048832299803309951787850911337195350873476473337797677099589791342472051942679301565452837160990710647254050514795,1392034543267517262389492175279487147848681951870520291482092564225186912492944595029343072368338620489935384384630403413441930962796,19778852790949167343218195428159949867211202716862883693,265862476112590163722935971660000831345,4777731363459225819195251507288530237685560173901079272754158345993993397021068647146930454834160299940819171828330636256871556983,2643704190796109361901211214617792829568943524305301672338451072286155893664839278399703068814777600516543136375287673165222179726499529205636,367548417790136228000077211771447191429,421294367103650769888226739350914496042999186381899227487840675724,2439314167963033696482015632252418683578254,69691375927707477293315879184275,1041729053478947349440407,1392044698161444090632884880955515937067903566183010533906479437803085954761170771512106124367505258476098769634641162960045982459803,4824311515542867526061842933722361300048479896384865880658069764340565538893782805547176791715375037437111048935471334298570827676,97837516970443432802922987564925896803524958529405007763786030196782339082890204948446237705665102287463857613945004349571346089412677096246644019051394249107363,323717222155305862900614631022511015296087016255236039877268852564954860480580628224491557857471387958652239726997792833895673769196890024,2618398482860744320677272606233597326110039165464979463086121873080387496046185973809440526778881619200120051529295392539936438474166602147753,39516258407114720791488591402900196746842000648479246278152806954452917474374475458366933317047729993947478342055236715663649472096173,298652440036238041375908704329982379394913642414,265862232723677339672991519210048071599,372202663164052316589805480618272892849,21724391798527669249941582299745541264684669206239057349229282061991245730787285712999662716183769313755480460691954007997120695934944104599889853,2047259024915835941527102356404585546688446,265865153628345961982145173031391307712,440670685697042706155643306192588341225575334326591636818562746475870633004815893878668039523049400395771978890630000787073482949069121817393577643895106338913983174208921905107,362235156947802058039395571892200024021,2967424424514961720572660952206643135915990,2308629783948007657686096020698923003029463,323717188876499659274465230681223339529322036559133478912684016487323421154386731922284078315625626307517031892742800923614749266110687195,323717222155304706032495420914908876087611090374642809900872838566342803651199371791383084765609622044489865902748232741181636447282767838,2439314165528827616885910400875477365434336,2967432401262328468137103725624361966479329,20317608696923310507233300328097838978033204786551171042,8207183557138646914501289955,1392042666322888541161583847907693547471390802997302841287487247850552788941211206613705680983657438619756358420940242677005572745188,20254773994821084484846604725540966086344038615076677605,4716808445234299718107965179003421978936059686441685330039536952163577475739913526686635014368727409031757628071453528838291695590,2945645023641746788918429657106891371816935,8262797686615782008771684328,38640094783276721033900910840567008407637307661056333337073591842250435864358914412553176118827633988824677642908351600714015549007849,1392034543267517262389492175279487147848681951870520291482092564225186912492944595029343072368338620489935384384630403413441930962922,39516258406618525313724997474249124150855393216565129659547044754979958807728889305865113888407050373922254666220768129938631824615403,111085526832618237363680970596908233906051584955876459606550508,2480459036679228698538302750818754354655478979602413,13731884477819763197658446701549087215841624126560560850926,37212286064125713933346910029256391810721775,167588704870347987479289358815761069067389697677319089530864,14693167805157725953766399765091500684553916947023994979193297294158342993417116690417,166441832488456026511602297483721668396611962104393322571762,659895943099985282075585363685380271445130847971345923118039410675,1392044697087197880607972076698618531211853716166450622841620776430682327365897984771614947274610974516710643385647107772225484335092,2651903295025525951794164333250411064124138736391353611200846705740661101079913612543823144901677205423354114665130386467206857026070739265529,1458051371180302571952731349045237939672580651045797860883157198367379707441823194701444110355683291339004425735911223537708394838758468714880281327282173,23060337194347115229809767436738910703575869439]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 74500176622225491324916826640335623969813479743196522448265517928787164593674774063523347005748187001577106409965410011060923853262909661951300639473404738859462925866653333691858503788916437905593249164785362747898042636221559532475546383284868768100188136038900226472384330469887368055806983869610098128686192554096504318293329092118273638464006801281200370142363929856759322447077782203406064780359581414290373111637954677373218668051441124562356418433035563022586175815191099269218729538285714152733874947516506438123192495236557728368216357289618488840393267746053787663667891877597383766101843775181278927732744373528127572345752406878284850002935321678834361299149741832368889212278083325868661190624128693418449905135250363873403058962532091823925419468618226917533641573097975593956102151155412537934989763076012384413229970540806644645268331774042057174903082419553604883539251175853738955736638743704605036868916673011471739753458788234267495356198865794330209021257158014577595549278688472392741263070184945846515010045896241579083444432626954805945839501568203809106038679307214684694068493100895079220129337790504524503787938042395325889695739115123206818047903451386657614179701685133671191351758029055891860499514463851800569721144444114936964035330242333888188314385117587697883544970957060204468481889989305021346055130863837990475354770743719301343436739877665217127701846944068574847642149352932743873861414022920363383376532749582584613181808672633701812017116665845334812877831685928056962721634879099626155190067442195121666746458782216331553878459766297280348075589818072577077207845651646205544948502656364744342747506045405812822082412454180515729072166237154640558416890857270591990310778422639960081921343225082678073789668081314715181005524784741958043047396632182486995162895188874880255978339852206330173105968858704731449856856264798098061830319014715808879388938281862869210726879552482378276400095029299532940375305876680445396583313260602083893477659378366763907388488061369422785433312984055360910701316689525511305664333395300927164054150699554034656734141401015479848774960591186805060034625195700243846847296777117547944947357520574646853435737972815827638063385012566890152836310319043476650435843203842184935690720557574368181422799367946485136895190858490633761549971631808107441217849803268445343260829852457489097122573708899919722645738834708030549000105547120639525869282247770070485400633010191589536363280295647870156313210538104779270127691939074546629714316052456301413240591384416726269154702533419809214867844187731797045209877189259281453794193685690509071791729255547086834565729603330366555752519691735145199637863265164546871845059336438928424045324821128236323192286330881273118071073241343897210961708702474810091421937459738404938601012999147596090013641020848321654886622876506110466850846141022668736732098688016054282935844409648482998035139002988289485747466336754651051686069117827869387549964117725651484647217050958474204654321292062070002919707445715430537137432651124405883183278994422232184032876092396200276283020768409525035907805364973282940823090417783373806029446517890468378848923337973348132108619035587927960138143378268790210396443740105461377903788009632478863217247207664726937899926886003190457825535164169456142243402801911522039644)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2967432401262328458466435182585465026750658,3451289536471875285780543323816403439672045647092521657792463134533843,29856964829951874786206165037918420,40242836246231324685605836648917206,227081039171862331912960275644229955882896310198193090121633050926643210168536,93546855033423904722524207499789850928455645145317,730416145139295392617681729139864373028977356697643238,124242715843538027032569732757770131539221073209577,177985335229797670660173892559313165926892645617747778545567535444924488557025665361189731731768471521231960350983294223647971574213319981673977326009,4823762012526668064256881933325579068622577367638435423202297909767389224346759753501779284473544133957728903877822245183084931532,21724294663936753469139739940731131697487513964252827634006489229719956850398005950105603350742580594592559565706294117258213984567546010314844624,39516259762444720833247286051360416450240105131773657879480181245653194986686168993798561423764816656534440791992805900572760828127742,177986091277530417510776521942592693356870286709229342969622809535751503013654218798781644912966430037137991484803134425272510034858871386244735150591]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 21676796144824822614428257655160969486251060097181104724590190549668110215195972558027442982847098891064579813003155757431188768210234727386469234269447287639063322217171006319154699936046986817882639341197584874364087183384562325005815265690791108495963105369747296638079260397504361483417246359509311931848120494389985926922673819535265950226230294435799104448326249674889398612945343350696027164796475550332451427051144042859930509877727623383340284219617284908979464008666235440167413798613061429982297609949238979605364967057293642123612240147080888207218411014724307107280661264220619879385709439664130602244093067320254950648055351766339017744641605699091915148471955237275161997616839654465515831428940911240731481063436073267539975144982715113994574073356995874222720594821940679290586797674049067949016405784144689544268436480554539729031966599701309081123648513409732157086710840428349436978227430412514777734907554190883462048676054885940942950413237957942559459487922731164502787108536405680921415467203952771937061565661410227644122675438870427567338780591706167724046880907931993566450295211049598154932333894721221220409436962870460228598799423599916205340192446606416985455547756583217817712394960798655287522557029954964386635355578115263854779072168586158905109436242379052472478630783934944280177908499136702886660854705787559544923301661923549687757475504645072008795058421109578926079479496950780055824986808997098953236811998643671963408287881868390373981604303640591076273059172187271120971686110886324874203668212446286273814037313331389744839136913599819154456756627949696933184246642756606886905981206926386425136585363562049864573793788512387448880037983425497410575823600670120604923733920838750204819416789522895161456209264013461674555543561370757332016147255229548745934767147922038549925667552676321025270251992495277145711651183177612560729355163724612352917437109630433701600545519677072323753965556234451099984224691395405356100872402727298372965521521008299181430579072546130542032082099614628553983580837622128205615042928583326730546903780451912481518757980450554071233072308949121666006346790684803281309506818594130552750186503989913983641004383188434634872086665949766489201194605476079587640324665916793100279585787916111276225563738079900288595822432471330100118564045872979831841405916787203979279764555662969564714489129440133819543305247370188834796703432501716785507035043271313542806948531638294652519653473822089943457794785292427139277530765186983442891951920577138090657212576239794247412794031039303097215999004039231956043433599101440604195527153933302788613462435520567398486757198354353208067887638406797700579324454117021352402676392353607277337900906986417524311363596146672524391261791973479094509234622553808783910947251454865103705613462656621486049137396444)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4823762178032802829476113892101386067314382492093322562964844221191692507681265430818796059481499634035402700638278539887819991863,329669314529127012267150834990901013304,2513354866221074238361215952336069256807773183945534,45434895405768105052433501834586946,4823784323407757302804178781264205165144216743650201866385690256926334200275271847248881203320049364497445094943881378170323184492,39516258407775837313774487698342696475457085590265141780223895765916823655935538561981534621929901958474252462227246164824651183795055,21726725868466547580744644751231384475630710959321473388955115734660356014590863638937196574796779476857874300551302710764459342492598265020787587,177985338276891219318846913931910786044391020427501650401713725199197519352205927532312932777267499558486754193428950645430270752004351420919986629518,16256121848007549227041176350526787545379480891803797608654135603198658802667367218774382631573687271319214182832356474772578088188439230982334283000572238889793001148355600946993439555084684995489,21726725863878322670757680195685471307052616961411795485498181071123212404338475458155197396740896267975072400694448934055121648751623306993576883,323753444312188700357806176362959649950538262344939118022972273273468767665607454796189452175947669359248917953506947720179191395085560820,323753444312188700357806176362959649950538262344939118022972273273468767680416995812080306555342392002265072498351570510881410165223042042,97848775841633786057055291070896376851186275794633452281258142519855348978090725791255244710369112822172277022759382382426828903423970776934443398336598291622911]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 17157024624934298504951212607783324798170658134994995552294104064267217584587787314399992015592050521764820547767012474000430635850435780629672374371814044719718250734325073217989471440734734261198731317954012819798217914390464470602015348757511520162504694151500365657943062148552976354153152508829037047032144475549218027197177751133827633587662980704404450263792258169990744893854922809725969369113527451092090049587539118112577940572262094074381785627639867873362789823043562471089810036533305667800706425985054111519706142059449140716069983977722036841570852177090051070510287179716395416138327587403847102568706286426026090291651240476559981800513130874130260039223434702447405628621055229865746480349182590960664174605634813949163149477092817168880343393811170390306570203178106350948830077771274120219610087984865163932772274613938777012792641711030675775444411038161757890387593543145378017488100329316172751071789443544692426522992345663539128341849092363833453840474314290927256547165048843974957903607349535645719647553012499479678072948152758956665531526009243906814187061384641103236265356717368805956051333441741748426175428675731401562922333875887552580250094811353974370532846014523098883223765113442680397341342122773760401624246309026740675609443855338960170050280790790001218904565058886525142787225993124321360452749048516356448350509756862525652081792125994732817599195587352001288969498505458158167959849119063236386963902900992786461204510211035271264274501186719630447483975909388838307313313467331024267323986979550912564172763885738292804235232800697110541124585506499520437044219563335261671131937680986743999634232860590554633145889069725462686535206738638010704758396514227838673597809470792437610340119949332720446025871423181953262359088280015628203850964770717859871448089207629869493951725026742158037925647869743603939539560642305946900622356008460777476964753805981560657920726465973666219376235577651014626045937438918217579113165960227991783423494205751399588040317667276800516102548742424852934111172578043357922331186810612608857399028619341652155060339248816715153163862753851714069868673834862570760279041697057803807134695829687870481065118392688710816945169361429594801888030245988621530373809279868503273987475623723749319128459406825846507711386846791737455947138625720430603788436911982705497011048511700710684040868572430974323817355802904972481259208833544385841555909642633633656230417603572168317723742310194444836955741256627769418316212200363691002660404155309374522000106388763741658190727861383642710696323276403812893524661587004418788203812307610565095950934679432447614551071030164583491847762505645990306102525626768461922585042963085677137509853994163736862897050739948308227463998897796300663241461412002167440582302539657)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [588838136294759285187607657876657601150216963823051198017054399506987166307764845072652042265667729787971102625491973767801950,329669314529127012267150881179784621151,4671454717327538342231072173549909623435512497952871924146855767617391043214772677872260433018879422768934090196840726271753301097,38268559077094540272139042105081228815945164900741680634183530578375981149635912436797851673820426180429292495451528651849555974925426,162028362063821177297879331993982585872334482673469189368948,3061197268318041453074421504153661038096932899678493035158859322684800156506671844996659342800284452083115512794414608840038973287542,4736716620441197704647174095287043140730,319628721052337201043085051929752819978859228887105791576852256598817554558604626510950425122251542889638811976624062388928793519671323772,2463369128041936947980697275164881599051490129980543,110687939018941136912914197367161537043109588823739414246685702455589624197949119176305457491449470375281347536026325348164489328392677724555224618740870,21038405265826218272061145006110736258862064298844219351651734755768987312181882112070797401907498520574333625688139151537654523579395856868158603,227086119733472224482796821873346416739000515849633143685695296516295081864341,5977787921909330649431671372065696716365812004858410204232539643996066885512343,35977469805429905613830970187654329582857375,11419370043260716583817042263760384773702298786,28558900526089675536214732529708197,578212478047348017252301833633574054,8589247504806682855256206503,69691377136633296910143003405481,69691375925493147428529279970474,38313243082525698025324901408893797280099499,38313243082525698008399644209923057177963692,1392033863040491630088370928805556054360213988753225041843705801706621831004133571582572897620429572445776669437619102167579523919021,11676239052341430263333606091901235579078895385824405137283843261259642853694077305840624293515554383549027446913028403816521375112342702,1458097347985041065036649215681001080373178562217640712712067767731123312094378861107099540868731990627063417714749596252108661991353723041408940666629297,1408686809526929307808035130470736817851485426976880071240963956554646446726269000748261691142403635124464838530683159484519348808883,40242836246230733957379544970734773,93417811164901527266133569105688296073426323934968543882180189633579722710392966320232102862816108619129320946929361150751943348237688220855,11419293827322253826058686129186246988870692026,24309206231140994810961018652428933074285669563,319628721042859227994550887789448952146367800142294584453525432513354412197165269835383763166228408792112794723365471261258168138199051454,1392039281716267803756136537655335998984427462186411300056860277972796695308404335626674626696387546791966565142784071284047543905473,1682912857513526867767209344003454942395990662895240086506459587364885666615332027727173673715129083566060669307593828338262582253412032868101317,37451906006933304677713932621655103338884297,20743082420330705247412013288520863703560616597315999281074565109939797568821594227842732367620116867765172419513401076723109,169926670131380347138200260944254882688528742760529701829343552731831547278013224727603046703788916338016054944699823348712058279,170880134158404274163000056371296169616690684919009590554028,2308629783948007657686391240668293463551405,10873574467198349063817520832937343647518797700730157952124533714354,19982861622743777738224992282155772763061628340,22561067029812579110423207133085109157209802278773798547342125255049305389959638455149334872746623905403280624556339460418997,23222122998602827709375122441117880197038206961738079766626774050323711181195949800974524083186339190250871836581362818723254,25701082881566259955444804846240771596394724522854134338944207032602732898332117347818983622335271508429338881675200412364215,27188458811344319303086614289314506436008635059523767082334666821970145928613817875925659345824630899336419108731502968548792,27518986795739443602562571943330891955922837401005907691976991219607348824231973548838253951044488541760214714744014647700921,28180042764529692201514487251363662995751242083970188911261640014881754615468284894663443161484203826607805926769038006005179,29171626717715065099942360213412819555493849108416610740188613207793363302322751913401226977143776753879192744806573043461564,30493738655295562297846190829478361635150658474345173178757910798342174884795374605051605398023207323574375168856619760070077,31154794624085810896798106137511132674979063157309454398042559593616580676031685950876794608462922608421966380881643118374334,20179910397114243446895264422722476863667993955310611905,316585083893672177980880247575670432747587285855303425152311986243498098429167213754514225944753660383439466774383510870588234443616529860,4676909069105394925903251599885962685894,20837155274656818092667143120417747858560494952602155765500256900696105500152588829684893725867250499276052404976599308207925773748566939775643081,4671454717398146737335011080298313663294969853891574816919529848046354384995181011286783434434533787897687859025166203630383115722,3683341862126763544448428873036130573405936893256687110974472591337749874208779737,11182356648803677844466656958793915851810596293162768281051,11403541401965518465104195447471715829275841190607144491614749027918855236322099375793428952552792929335453934036644363284165703235644894,35992595756868471630725904132329974140087776,1676260545212398917925984742118541848033850508368588260,166441742691237176516717749563242079139144829272962101259749,96602264008806806080234845298221327360191203142337798061818405250819877541062536311242251798720534189292715430014015086779014715204275878039182114939363540446696,316585100537136972930199357951199125572251664044832899059633324131312329633462423225097202417484397166577718113717679744668547292919344620,751352519462141477669113933920116937741398487602572784,298427344866676396993473720727169674739,50303957191915239085694352253601458246324072401068214628040904769501912251441982964,1984879736993432292348264145760753412320857288435357131666951467364059869047928920574681615114189222186409993135874625693479559848033097109010730066844158331181350104420697141904479920641388031]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1942207989725161337813749066991232480091333949788993197896323293827820296112163462806175408204435601900746166159729115025007969891762865638958374000387927153865978046227179167160150915075133657868555182516815318170309779465138403662805563415437782665128742076562507834630486551300842689153530106403268429438921616505578549260064915323798579162669269802188018752907813974732404507469359795207690119139138696224356087904434947467306514282580282392058721428016192040939203422076166991845941497411563900588600469887413053006520508651374196313851613738246662947661772386849058205732240938319008543983463182687895857729745650507921737946256215486695230593717818212148660726135768681303096897887716212747156342633070997921699658830080796637309037699209023482579762452527880576275847692972671158811497554871805779314839469687771243365087380074708618372744989629987436602357917894719709417041542920697363609987600215441046901195587756719875801694291377557377154233401438617413224637389247611777727755816789601653595455647680276594990006890044787114441728907482315645697019851658515174813984995107300557745036097181676166235564933562842501861468957851590251891562812869869783646653786998891134694306452050289009816707066899502816296834531676370701219292164370526941954119911758835166958819493913227179824003522076968440790281336242482999209291662383631439793045959158268314628275676021956098768123652202712013425569188056173262173107366446556971258532123349214209955737471886060789184081347870176197707960937335690553611546857570077990659167353203000725881275081648900216043968997788858557078971817368238370951327196718155085592824322552543823855031934362543373862670775300279648508317483701202269059812645993556029397532874615612093054694902122142946751320505087725673636288498827175107869809086782647041230071038736295895091117901620484961317462305909203859951460778104658254711279698311314538074088950924577481031839570709392054424233114399588288992219917572173322464715923681926490089464519830819696373938724427920494338363230777902419480111230636506311818044629822571658178917688205963902164066288085337788986560449664572635976376367483243182883014245856229683372061487529354281806917429928323360054745941980080408637271693507836463663164893503383195674877296227904455436195628228127740491460079773316464141794736416756552000644922876646822239385653026815502755618161966859277838419009704039272329202928744369287327313124045269087499404600544016564524933475251841787933526698417610590794546286352958502017216519074863741867079662055608895541609512617164798619549646168657944717644362366285000697583568513348724535774830658697016685274093251895518528473647401235589482023249605292579747031532761224043315598976984495186546663827978746278298280443422513515775835499236692411174316993139105348202438368996099448927860757397902367058089258144501207509899451146993125049519353994856277445969311828338398553677769810154024951430906916604795756732517238239420858985160139978871970928994154907460330325731462458238394114693690150927411122276820)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [38645640123739208873644980473192191980900230385223644881288791462784068734369798450539747244732736551940260551579268463045493995449890,316585083884867820883843110862702308944094106054805163956886904947679040132882171881070023243513072713103258110050734598671427510162533925,281811183622980802515359174583613926950,560908521613371281881889236112273024717466865967810316502277987906643521628030690711537798124589759003160373917434736879447683,1365033770605917705623371210790272931129220980217753275,20742920980460817070132060778223813390138953734354273366523204858794647023038065960896554750517704040544563124556867792121644,200601448402031864162254885551198313145697414950702,85173503734397377146255995999774000505710277172334298557329203,201340051876880280657349790617375376884383045476885164132556817504203544405099061940196926576653185041515241933198084174814632487858645086006,13611588961438151638122643398297600628594025886397890928282081574659530315892948380012133805631916472778891218770340591986739258808281961847964413753,310497809568895666684207698212795088052496130835179559935871602422734080697607144516522195829594879068407349811894737011226453042928922429,39017177861677151854803575169610467791304663103307444391296777065214024362220479497286612638057796971445922847599102486482756034473790,1309263757254379242198284178064981502967052522898784967253405503,38268558400090455018035487825637467168803804821764857287603481530324175762551520670243665584595694730125618893374521985767791891951424,765278710107748342962966510538193518242210229443296849687915223433949739386646555048475596538710304747598062168256025279166842218437983405715266,765278709062873311364166198113798521433519644946052916748250428609183748983835056895626989601216583746003797628358532240831232919222629083230019,765278709062873311364166198113798521433508445675362431799564922999925322258519632026300322442877312575562284329898203975172685371046370132209477,765278709062873311364166198113798521433508445675362431799564922999925322258452217350091429952536265643122092237059566269493543237624840969105222,765278710107748342962966510538193518242210229443296849687915223433949739055322290482527808782150022835670311004592338898354476711915165247975240,93417811292449748896846497868431825957301053398839944984871024123482778674765886165532273736384538322641094228544560279805670982275708333897,93417811164901527266133569105688296073427691033453726680722281853006012084697815065421105321374632571504313122672259578961457536135449390922,765278709062873311364166198113798521433512925711826342590920340077799126997208298238331593265718288225418784048901287307304898341460222352142155,765278709062873311364166198113798521433512925711826383336613342024525748901160231070843922129946317230109126102272204870708820782913810476412748,11403541401965518465104195447471715829275841190607144370197943263810666984094321901591892118808901702528949930262142937613228259273715533,37391211518294728553571068560331508672018827642871541658130395505571146087950982179020843543073717374819399771654323681941185460547406,93417811164901527266133569105688296073426323934948173024911475723687211278418439362007436489149504275863646500079994267265053161392011587407,1392033862544618953259789483333949686190898582837786089074354086811795037765637953711380428342560944653894503437433379184582391344976,1392033862544618953259789483333949686190898582837786155775120947289083921970698173967722289635877806735979969389736883777655598591825,4809430484629430239850836368223235591170902678566656946130753035310143390127262200841305957399166606659906923161576033479783722834,2510026011430153151957152758263916398155169539127104548185572094038053147818933502663825867669060259665898050038352334047255783213572263358291,536331471158091329864704599747833684,7989550346296547512709918549,3022379892600299600621289342810098274384032459752657381446897424648852014442468861114512803054242688240704531571831906397242767028054,37897019305252100565607825191536381732693967242492396085009825574941358213961405679287229032501533155269885486891174418409828884000599,38141014238334792794732243301661043159201967525716272546104347212961528504135863254411298877137105435519155025998444716405480591830872,3066742607706232639606458128847878208651537600186424836301385060464355893855115604225441447969263027730371998787728389261418119147354,765278709062873311364166198113798521433519646039745061332178137201802246012037892133089408703943197134124759144085073814434264755673987645812571,3072287947094474268093700798124673781045888327109422079799966057099915197982970122329232342364117200646457573369137170690164301868892,24759352733128636709309186931689072453380368317058908382418883307311215744113919432249235772132567214035947356912746695509781561953333086,24895634993934063001287185145668073303571676072187780518721662719657585610635181542872896594141397882578590329713921603872319299758698336,25077344675007964723924516097640074437160086412359610033792035269452745432663531023704444356819838773968780960115488148355702950165852002,1222575027938127264377782585120603636418481754221366719503900368156215003899791258687716897577487395307449180834103656723757844597378777146830691,3039015910765024489778759827914956776604651082204912280897920302132539742289302614852752649490867525709288878837600327828216611975012,4391782117923080579619394605025262153573,37402303550913835895438512870590631857947662959745835635279014518854337295165265133478639690685636913668692704364971523476339164295014,38141014238334853316213760963581113219807561346307077148583866647887620345741876103076192826667699911935152425644062796865253794754407,93417811164901527266133569105688296073426323934927801173117661355726568004254298458366520267953536621387212584725695294352654519228942102376,1392033862544618953259789483333949686190886360621928074744428777133396246872028787891695676986333157131424967378383062645508252217194,4763516015754999967942800179812704447136775878451802680954983888155110620203115101146502294695171508895757810084175787074974232427,319674181751411549571973419347330384552957165226512976780758143071283019887117800569393865859647575335831912466817822134781194175628029804,1392033862544618953259789483333949686190878211482283490495646141184428180554490517058450525638026272601397072937384133313379994546029,11403541401965518465104195447471715829275674308462866354140344044091201653495707275522671270518072469211707225305931142619233538606739310,14011172775878598593826694487172014388369163190471319144604355180923064758544358095862420957289491785359751755236407771144187237672279927680187608944,169926008611403680817845395914788780052598432693106454436575778491578834777303462810599681544449595142920913437781471724312833905,319674181751410392703814807233531850865268960305819603190557049333400497611068595842881147046014312211058124376313377126426350225723600754,4534716612285082990504512102773965134923340348879376563282198507683182922551726350079320834227216909013812724391360065638351613811,93417811164901527266133569105688296073427417627113127312504859672395912171070032942571380584572123955331643003333691223225313645643945848692,1392033862544618953259789483333949686190878211482283490495645478616778888660366923321887747043582837294915935120614040776680363110261,205805612622411434492930979025367028703338904229656210648316485089768984258221231396086243138318897853820477952147249093384490939675039608695,227087114043276773594670928335682415001418027528684719849243737805620118663032,13811380868658375091018272264465251744801252909340760990949369135507040967259893096174721366693428299205522831644637747278878567228805477420585037690,93417811164901527266133569105688296073426323934927801173117698416433344257104179776815259208078296632706718108592277573305797092173802483579,1392033862544618953259789483333949686190898582837786155770597487505913728715181391479362422010976767959829493749807966263364972294012,319674181751411549571934017341133990073744886186412833166953063332012554440449852275989620137876078125220498200562937219140387547637723005,310488127422570156042478706093653124485849544441960444847271608413287174111451400520471678141600582532779898331381018553538200182848597886,6269184541840816550179417400442336080770619704504322268227439961981717860617505666091960238494280373275305343643871502766871265074607194790990819201,169926008611403680817845395914788780052598432693106463483164047464816891995545844313549261677814838205291840576606423783770795906,1392033862544618953259789483333949686190894508765833486798424950614551719499875179396954484861118511833475629609999141808722742980483,6269184541840816511357980154878680759280860558848597074848615188348153264419506655289095980034165753806913695676975798693290711208275445671931260806,729710439686197589041952069593066218651449127526449360936704976650976210823,1222575028165264374520136794951824761655797267378609193182572000347735256152833121296650630627427991021457350653033716911805210218978043825860489,169926008611403680817845395914788780052597437925083433898394466116648517085385137355506702457347813165512697585483647870052708234,169926008611403680817845395914788780052598432693106463483164047464816891995545844313549261677814838205291840576606423783770795915,93417811164901527266133569105688296073427691033453720215277345268761842662890579185081183594907094865143893519604936579458090269142472044428,4391781955663803750406031209049205354381,11403541401965518465104195447471715829275841206904427130896079345211566577304621640260792778181642440094477232887266593194362937783988110,2568159390231886632518005730444463419200178668112955993260979428534777493265622173899182883217775587356080095668638409086186831242449263898511,1439689295847404939783123983270018596759066998740332939513168932868558482208377472540544901530475478174048136069777447634823153906919082713470313460510610,19784839101655674714924449805125863190295765884216651667,2568159390159761339179077506491828549001962539120520567608443891232271756320479516259390086198335299835226295770895513770550950291432326410132,11403541401965518465104195447471715829275807815809707923889754282935011096887536007600678417242813870404320418874981374828581075734867861,169926008611403680817845395914788780052597437925083433898394466103482271037931848697702158548207170772816284783562162698996264854,373681307167723511798753313157727227290665524305684621409120458706062250647514793430893778657964125309606464099808782897809305495,19778852790949167343217627490975636659512220902114832280,13511711306023088002064721358245641645798314020158300450686091682103263128149712031919884098695446972137350330025012584602322441097019916043858063257,1392033862544618953259789483333949686190886360621928074744428777403013814495669967344432591212131083410827932343147258966057282547610,93417811164901527266133569105688296073426323934968546866180338728169487082398140153087848482959910484124092981887066138710713724649156489115,205433698426944197725489415717956400654585160962867302764350398671642813193321037781081033168133434438117345782899576593664276244355017191324,312451188640439118366423129813656479496663542548947576001199035579495439792210783337679760970091971717834115964974468354507721780395880350,4626100989410656807325173973576218473229244048155810068970925973503583766205585091956637864981056003557707454770609496347329539999,184965692758226525436059981021999384511910042041238457367122492144688372253403751733588290839513191700740519725679754275185394695268489867168,1439483535156959117183945327968024315743060795602107467086502077064367918762279865866684775364256094781665591207139303517163310031789116403994043338567585,2414410741256889922755646930455642403451930994126754,38268557044760354104678305020035809080295603964560128819326091143176337885861943927998944834300867183803652297122605108340611101077411,202828753866498488747590810254755615429284320100424645727752246035317506966158192533132032317133133693488884652246013827703010715523981881253,38268557045421470626964201315478308808910688906346024321397179954640244067423007031613546139183039148330426417294614557501612812775334,93418447442726185885472508141516993115458237362960735402312884876403312120170666997656694628883600648841440792149087222282480348971090948020,313496019316092191241162777697139680197734642074484981532215338128812535112331324499740321592651128220023891834724833754000331614439190454,313496052594898891002264764974085951531738934620570629654560396638977120491485969927716996206809087817954016766909674706705343433794498491,313496019316092687376115364632798275764973954924468068689975560561345681165292073625509516664963326166818808932654682796424418930708295612,362233777743949010906398364196523880381,11403541401965518465104195447471715829275674308462866354140339522177679326984204011797640591979856939391912487291548747524235878251737023,11403541401965518465104195447471715829275674308467839829367698929880337241627797692986655829541405351386147097887802297435238637768912832,89076322035288875617601944218880310524733844933539832755237059473551300,21245665338858186249670187124222011923415194965613177079026311525306953342286420483712173931277968783342826666750023407124839306416875294026739659,1392033863536283609144284230721438043409753654895197302115935564834335383391551993425114655405714279147167399342841121516745062985680,204621648536490607484744452788962642296280669663187,13364127456572158653202465386655035466870094898277497876436,2593465007184837188680442764187257314870018916700827280154639774252439487174887982800585092520641893383230323062369633024760799400493748170716,11449101950322131787908814250332486208324390650188566713990048494191630179381193628609599374044338726336559437927034192416227305409589216,39021679390385424098774502759907828703378588637617174310820221184967302452981690190214145464023429110022220714459300059629651235024865,307069923255141355973253656020085092325,169926008611403680817845395914788780052597437925157543549493894872940221583047173265537339890074877078251403645689439769585627110,10397135257817314651131191148710911420659818907240066461672,35977469805429905613830970187654329582858219,20834106692088249947612755551067733585257977237735922376159132715952989938945546362397833158985972634927906390467847816264086981964308246859722741,765278710334996356508809651874462481380433305479615955043139992454964796907851324283482315028708611608137334265498867551826821726710401048096767]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 687123619217984231730987165360060405593208339252550162120418545817626758503336110629989460082901671336181016814399832882921191042711767336781440953157651746388107805961192635226270115641168069468596682283540431008741208459987874115042872836386004322865569122384527139030254160151758550330044073372599319345766315985160551985753286598298820096936872883469268193672234694585055649345254382782211260418638310963309423513367544243350272395468548499444813405072969292143579833378348294727343497561535004159404845864133142144348644535189803688451239389928957350632551130086849892147294758262675847907202891868858403476902620521065405377596716418894122251703696031415198200813295448680722405396309831127974103503078420419271191642369676483512636791496098269457090065015826440674282356934697280664269231242970221886412575840412453669314716346842158069138802535241861670128683354573669518012029175390642926466527757467624282200991432556556136972608068675149945432871251627845056078979954048049662547084046172273556081297036447072967430183221340470230992122211279099460091745483547565494055907006486588634230184390301952439717912042627550880752911420899970716600997952365904045923133553499726884116544070763559714332886024624444633005246674142327943231209010125872650097674818011255359830381415987813510559561155636771647082068925840195601313740237826767230047562761918450329331515440885932698461412774051598017354775146460480844018375961035742060218845981818254570148088878780210775959257878578496388989063233682818273057241006318344945631512377220561372319958167594262757348755437120602565976792909030699451741440254777318756245883819645683592731209114696883628354787361939291478957081607667058023915163628362289756388998709405913930405805164909186462380993237707339358094452656002699722461570640040754384153667269265860963108335257843383195982202581468441046582793938810168793680698157998419456062052038616193605814702535330171056163137269427057894446413939562543497207778262331265926972133359602982826332007936263069803083815272724080766539071787925094348069860971196132487072600648374942681647016267524747940511671410404392619269252808002614076314323211053950814804618923998582066986904129230790042851939257885290524825862094132438282725560352869052205361422258113347021445913827065909374502829651611994511869624290884821326960554457070286461203613619375173422744125877416669061336835709596493218326103396244932094359182126960633955874925797828508378341101358107540183010470896178411419648587342901762715587539609227741031419714905243366930695447734010351249935966279312847952000559472709593589562260160086628323782062032237031997085298672240215059809972224479036075521281939927088774206314866758730442009657749728981061123826671521361568276063724147600866757786391892078334676931356030179563890271325342165305768204576193213522480074945741953909668097818252497943646187054638591433177416804354002102023074400547875217975885861162008878142243929880212673834682363378157838978569548534059733708062098944173122139131710301009125966256151718673496068753261376948593904805241339314252007871950032812533807694516712707792175076766381748855625225557803959228456744668931525538016819684985640825118482568843164365939645441399915415123443637699012885873769)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1392033862544618953259789483333949686190878211482890604170861685776408354690893273069660090829683326735635139056353857821835761135667,4331965722297821560845017370500500926656,2593465007184837188680442764187257314870018916700827280154579043616571452875376309929805663819779296953577118122108863835691784976656677056908,316585083884867820883843110862702308944094106042581455521975567129725352838234368432578773955444167369398522029171928766556857315144872338,4473116772889332465059776826710239398347970286902032982144377794344332693301161913629946402841602479910574784890020289018127823284,316585083884867820883843110862702308944094106042581455521953332334604120374947093479095538468371361376216597452734280279027223035572761018,313531271045352456512651957616783206144677417141680353938554936362448872897920980214417234030565411509900529998616591934515236631532909048,313531271049415967784804628238911323145053848833151155609045877841892159023352304177345649663928425666480659563337118407902480821955703295]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 434766381016111724342752033550616791215844735286460615536078631928444142039109353508717849912544070605642529081529258797897604436138730716293535428503071889706659591202617682290298397931717674898242208276323343819850942174874300662237962461083120805639035269767630425057544967429896053920336179358957278257711088610496423519204965947183941687135652801286998607138381209227993489686431621941900743313854598175903330651658658092004743586337154811522830528982309762385140804219047406769784582941915494903796104368865842021226966616373218912402543450803590348003328446035269153515868647554562940460058972837361966462194020928146034173414511814760560095984952080597121663055344194332726297429987437667767026769862638027784870307118016549877937565554921225261950400633769917445326124724131080324808311378876947103231912695005561381395326331064591726944363535949513069826025460953952216583872609331234601101891503432232680591209310797216832826342694274636494204492740471474303925338795809984753896429949896343129598412844310349482904330056623058329978900887281317867357997236306771122023589551359370888863861511489676811276020035088587042502647683213762583539506269002774162860557401216792511549483802212311738578624889553681755395674404387529324250348755239816963905099788651264256672604953401342915483936346513355745570882703288727503889696996752561115739063475935417877718886651025884831463100447293741416423377322929626877664252780331158245607333850167075943078702530241787019567746472766420933840598123815989321878237675730539956851887221407578184110482048479657885191185062097430402316947724779408004273695857802631960667138876741949443709204736632848089284024928655193542654096001297640689436818257339866173731744605252104423525239607539176181334117314338455004812438305793454455802087254752884099602561711288127412062662116355262701321382551135914832456326648192069660749854960741278517365215890636950504241800886425445743558505271074978617171264158429544317234117322471545241459654116335368443752923061761695440324291559918730961148947093397731254826611923585723151609888197506254412562906213822188258262949276874114358801605357847625433456802994857698522247149409849698753257349257318526473064337983570333541465470182591454838248937554916361942700728553173520910022940200517020705856004494693200933126061935309442362502569945920629333597431914638841171302980274119237600357148181562597057677023623781444353227336548858478984274814614263901266724671607181164587664861945815671838533068613189483140170310546997224953483858256440594635685803864371525901616173153033608261864891942004395338107148398714252115284608336023143804147855084766673076768666778209246920055020159610523095169180895796912224579532611874620283628617694226901905239493455294856716474375519085202040752324265437569741385204486765152883463746065464999178)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [202828753866493749719962375234158250044073759800405222342862459647285129420831980201092409296086824568354849534010850975444811832665181368857,553306377972283422993942210069896157759440212113721082480504526760987855028813110234548122204533033227413074979146968258949758,11403541401965518465104195447471715829275674308467839768637063059637438444250797502880056794070481867248480078105174599992259253253550720,4671455213351513947401892081088289636123437967340693652182270781084867050583314914896345377990794452264160109183319170646198563616,4717485366536197377500580413083766534091444403567633851093755223242563196147748269514002719593833254181250338808449360589532279587,4671454717317423108452841528339632363609803754596349109831015966230603692267401471486233883482230416603812853259677399742366724970,4671454717317409564013211517737403142689769330229103613670641743733311585041543762019374931316082742949787736569925872463995057093,2568159390187519175161745975250218122044701838671391451391677782144872258222275391185148652821412609706779092041657192252039295003944416293877,38268557044760354080050848620065806702704200283122679729463718210374605835362656704413415722605503316696402418626294704177860434834425,2568452260871351488193044098718728892142493051077411205033996812230535257430504000010243590561965017416049760235443663976423236456760674989053,11566024896625887966195377401715625614584786125184609544370938157283902704286387258797552286243564926420130822796006519602934444789892478355725897381196182527]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 824389891520284546878023262336054029594350828184790833838889071210693441085240449086418042812582513584827679414451302186968102797735547077738524770190337324767766913341982536506053204147050314133648563717638518828645816938550771408150081761351838283281742806872341430392922101821959401026198429524204349233184609313798182279479149742500439690205719856445029111766276503727543548779627539775017575719297121129050816858447233650408965538216588446665342942480732327137924977272734730823565722626134947297337255562601551953836728550454573285747133879593503076560181772751176702727057918994471625920966779280607768604445351372869150110079677384927671710787241737873968824477747720363496123194656964012803583522443322683453247574659795888263443010373558726085556149478752454220830895598763180204094210192688727416330249558153460609944158648117184741282054460035598304313225414035348816607188726713059886748296745117208611763720028103726399492251452454791596022220378029314219765604667631059597104217037357915423248534243821346330425127292702962770177413128215276972785103708123759673255728992112481078848105079826058201166164202670044120208150854285799745024349329680198091854078613314019004396806896401820462073681637895378680292928237437441521016545521398634460163516190969968773008730337613980753376535972948572265878940796984857352872902212744542041252159785454958219978253274090254379306320030460548892911437089409185682306997603328948600684179580818779138148271621640116477474996294231227400504632970247655833207081479735021246445771214557551348330894518263819825489129504896259294205679481698099617124405357284033767298583294594370405034022988687788983227542070015425747219032404650068899243615289019281824234938334807209535198667819492895771654373073556823361196925797533361516775804607291811907356670648684467109876754027738509825038074677301404955339888018673203031471696370851359141093224465211366239311315913168347463171149979574643492363390012010061517807758903740996298799881744083018568756385499018912660640171203300215876326070451170202353852454132691360793106691722070173302351343067744574727267170085153139746587186341472181977128971983697835499638869140710307538894920847267564010485120596789401258837556584033699734015558013504047666131399819009291541202350734255794758201666118721167690645932955328606085410324667311989002445624233257122824721337789648541145240037631899434743112235772714587863188499670061674069095828499409859976707537019414117455995890340222276878259810028809070134215779116024941507887544165191944629794215404410793611998043332219768714944197417170340419071159574098106697321178126790874798263098382659520090542495474597531785360661377297417067945179225311641531237997225800612159215903380157591418464810821381127867639493438849171609298935086447102156079968722278371396449443462435417528654342640395759670294028791975472789260711210102980743985761223070616089857149564277016298)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [2532094845345671189097246466797423065492472617701939253485116310207764020513778864753066491339809979230514202417358288221]
def s19 := Replay.carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 350 s18 13312 (Replay.Compact.unpack 350 13312 2700614690944972654597895490152598944946270968980103990383057585322995792148159320336108148100939946971754648369873352261144332571873124403720876158879414114396671459238471498843753259000206366882742650045852237238392855883945209132997861161754853056990887950112872003835550421465820818241629604700447120126592100719427772568330821058330880172026209251370516848882038923662287088852320703917097858392335925997945431712366473072869687463906338944539774771081026155958842216129683513684952538679569607614875675198873405224050455859495945830735662347754486392713544643109507135516533296479409916718376130966579994010776162849545986598996459118028456686599598407759706578911285992731540113499518150262767757096181664830579173470223196658088652177736501691604472067240938671691167176539400343836731861715266141407326780787867190021329006044941871389900506642589222163730067345399249167463378963243500295351758457593605775304571176237371832736905441161940721219941412064934742736504259191000208979634352129091397373058489823308045193925387296922052669583331701514679614223900440632674762787674394229753627804453630659691493153130200488874400877112190197936463244956496888794000041435397556352477217556578397183030651036143931923224833498392229856892807461038304023815692754687805632622334360816039002597654093543929830984527346853601136495657008459386199569957203965897619179214516046104453117664944147264430610776400365395251835259041082456634493468735983986411337392012964721190529234906812231268147588849251498037362257808300325472541800173349896282609596738956298979690128153186325955143830804076727436244473793434118466468662655572174451423076506701618467771139595418876387980776794460550913172774143833994742984609146346737471844229657346206141604570398669711995269958910515319945742714883280888905636058242007804158169266939338211166864454808486395562337884578112944558614122839131024789254491579315878957407100331797067227131259676021419721286694922997774963782387354684864645082056869690771200020296)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345704444194789350986617095708059217696250670139153807826629952104 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))) 13661
  rw [show get s19 13661 = 3618503004345704444194789350986617095708059217696250670139153807826629952104 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345704444194789350986617095708059217696250670139153807826629952104)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b17 : f 17 = false)
    (b18 : f 18 = false)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b23 : f 23 = true)
    (b26 : f 26 = true)
    (b32 : f 32 = false)
    (b33 : f 33 = false)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b50 : f 50 = false)
    (b51 : f 51 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b67 : f 67 = true)
    (b69 : f 69 = false)
    (b77 : f 77 = true)
    (b78 : f 78 = false)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345704444194789350986617095708059217696250670139153807826629952104 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345704444194789350986617095708059217696250670139153807826629952104 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=25 ∨ z.val=27 ∨ z.val=34 ∨ z.val=36 ∨ z.val=40 ∨ z.val=45 ∨ z.val=47 ∨ z.val=53 ∨ z.val=64 ∨ z.val=66 ∨ z.val=77 ∨ z.val=99 ∨ z.val=100 ∨ z.val=103 ∨ z.val=121 ∨ z.val=123 ∨ z.val=131 ∨ z.val=135 ∨ z.val=138 ∨ z.val=155 ∨ z.val=156 ∨ z.val=169 ∨ z.val=173 ∨ z.val=181 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b17,b18,b20,b22,b23,b26,b32,b33,b38,b49,b50,b51,b60,b61,b65,b67,b69,b77,b78,b84,b86,b90,b113,b125] at ok
set_option maxHeartbeats 2000000 in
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
  have result := Reuse27.last (plus l z d) (Reuse27.link hp orient incl fit)
  have b1 : plus l z d 1 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 0 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 0 0) (portPin (p:=z) (d:=d) (t:=l) hp 0 0 ins (by decide))
  have b2 : plus l z d 2 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j4.mpr trivial)
  have b3 : plus l z d 3 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 3 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j2.mp (eq.mp a))
  have b4 : plus l z d 4 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j1.mpr trivial)
  have b12 : plus l z d 12 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j3.mpr trivial)
  have b13 : plus l z d 13 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 12 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 12 0) (portPin (p:=z) (d:=d) (t:=l) hp 12 0 ins (by decide))
  have b17 : plus l z d 17 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 17 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
  have b18 : plus l z d 18 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 18 = true ↔ (∃ i,(z i).2.val=17 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 17 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j17.mp (eq.mp a))
  have b20 : plus l z d 20 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j5.mp (eq.mp a))
  have b22 : plus l z d 22 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 0) (portPin (p:=z) (d:=d) (t:=l) hp 21 0 ins (by decide))
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j14.mpr trivial)
  have b26 : plus l z d 26 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 25 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 25 0) (portPin (p:=z) (d:=d) (t:=l) hp 25 0 ins (by decide))
  have b32 : plus l z d 32 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j12.mp (eq.mp a))
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j15.mpr trivial)
  have b49 : plus l z d 49 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 48 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 48 0) (portPin (p:=z) (d:=d) (t:=l) hp 48 0 ins (by decide))
  have b50 : plus l z d 50 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b60 : plus l z d 60 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 60 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 59 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
  have b61 : plus l z d 61 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 60 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 60 0) (portPin (p:=z) (d:=d) (t:=l) hp 60 0 ins (by decide))
  have b65 : plus l z d 65 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 0 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 0 1) (portPin (p:=z) (d:=d) (t:=l) hp 0 1 ins (by decide))
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j16.mpr trivial)
  have b69 : plus l z d 69 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 69 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 4 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
  have b77 : plus l z d 77 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 12 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 12 1) (portPin (p:=z) (d:=d) (t:=l) hp 12 1 ins (by decide))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
  have b84 : plus l z d 84 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
  have b86 : plus l z d 86 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 1) (portPin (p:=z) (d:=d) (t:=l) hp 21 1 ins (by decide))
  have b90 : plus l z d 90 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 25 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 25 1) (portPin (p:=z) (d:=d) (t:=l) hp 25 1 ins (by decide))
  have b113 : plus l z d 113 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 48 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 48 1) (portPin (p:=z) (d:=d) (t:=l) hp 48 1 ins (by decide))
  have b125 : plus l z d 125 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 60 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 60 1) (portPin (p:=z) (d:=d) (t:=l) hp 60 1 ins (by decide))
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b17 b18 b20 b22 b23 b26 b32 b33 b38 b49 b50 b51 b60 b61 b65 b67 b69 b77 b78 b84 b86 b90 b113 b125
