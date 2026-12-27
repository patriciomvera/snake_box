import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
namespace Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (leaf 4522433)) (.fork (leaf 4440547) (.fork (leaf 4489617) (leaf 39729766433)))) (.fork (.fork (leaf 138003676356763) (leaf 466329117457)) (.fork (leaf 85214231748627) (.fork (leaf 16084282273381965851) (leaf 128108474212521))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 15 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 23 47 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56007327) (leaf 136902151184565)) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 68723570810925)))) (.fork (.fork (leaf 57842559) (.fork (leaf 130303738880045) (leaf 141304224768221))) (.fork (leaf 52615184480) (.fork (leaf 131407143526599) (leaf 55597677))))) :=
  ⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 28 10 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(monoC true 16 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 97318524526761)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 69826572574799) (leaf 16404059292234702979)))) (.fork (.fork (leaf 140200551768223) (.fork (leaf 54516201) (leaf 132505178595529))) (.fork (leaf 72018749857795) (.fork (leaf 138005018271867) (leaf 130303738617901))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125908377247941) (leaf 51004375112)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 434381398715) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 141304358904001) (.fork (leaf 87421576536091) (leaf 1010224360840220446634527490072))) (.fork (leaf 56318661) (.fork (leaf 113811198713999) (leaf 124806583574659))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 20 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 475457037097) (leaf 54225993848)) (.fork (leaf 55794309) (.fork (leaf 43219853397) (leaf 440421933773)))) (.fork (.fork (leaf 4489677) (.fork (leaf 138005018599635) (leaf 472101184289))) (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 38118957065) (leaf 4473219))))) :=
  ⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538825) (leaf 120409073868827)) (.fork (leaf 56728311) (.fork (leaf 46732801187861) (leaf 125909316427875)))) (.fork (.fork (leaf 54860307) (.fork (leaf 95119231787051) (leaf 58384713))) (.fork (leaf 4440491) (.fork (leaf 139105066770555) (leaf 124807926014083))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 12 4 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(endC h 35 true (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 130307766132963) (leaf 85222285795459)) (.fork (leaf 452503003883) (.fork (leaf 911196409186092210184163819568) (leaf 467537224469)))) (.fork (.fork (leaf 1163737994057491022557568614486) (.fork (leaf 460020114175) (leaf 673))) (.fork (leaf 54139323) (.fork (leaf 1143928535577249675705230409806) (leaf 89618989211651))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 5 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),⟨(incC true 19 38 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(monoC true 8 4 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538837) (leaf 1005271996146404660473263865878)) (.fork (leaf 455724622579) (.fork (leaf 25840603766799) (leaf 42817151055)))) (.fork (.fork (leaf 53598585) (.fork (leaf 1138971334737397541162416439372) (leaf 470893077275))) (.fork (leaf 132503030833321) (.fork (leaf 67626072629275) (leaf 136903762026649))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 5 4 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 107213323526147) (leaf 102815008776219)) (.fork (leaf 141304358510783) (.fork (leaf 4563499) (leaf 54696447)))) (.fork (.fork (leaf 132505178579145) (.fork (leaf 4489723) (leaf 51809779796))) (.fork (leaf 55450203) (.fork (leaf 435992208065) (leaf 57285435))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 15 7 (by decide)),⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407727) (leaf 141304224686273)) (.fork (leaf 62125695672337) (.fork (leaf 56367819) (leaf 106115691307167)))) (.fork (.fork (leaf 124801751244899) (.fork (leaf 54352341) (leaf 62127843418129))) (.fork (leaf 476933612333) (.fork (leaf 15976165094388424707) (leaf 128108608430249))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 30 61 11 (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43756789853) (leaf 4407775)) (.fork (leaf 94018647187587) (.fork (leaf 4571523) (leaf 52228882915343)))) (.fork (.fork (leaf 4538779) (.fork (leaf 48453926946) (leaf 129207851573347))) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 4571561) (leaf 139105067229307))))) :=
  ⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538769) (leaf 55220799)) (.fork (leaf 40132468775) (.fork (leaf 138003407790235) (leaf 136905372803241)))) (.fork (.fork (leaf 136901614280873) (.fork (leaf 871577491081897872010833952800) (leaf 44964896879))) (.fork (leaf 4440533) (.fork (leaf 55614063) (leaf 42682916941))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩,⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 16 6 (by decide)),(carry (bothC h 37 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53565813) (leaf 57465681)) (.fork (leaf 132503030849709) (.fork (leaf 67626206978075) (leaf 107211712913411)))) (.fork (.fork (leaf 703197093815532109814848192524) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (leaf 130307497500845) (.fork (leaf 56548065) (leaf 72022507954179))))) :=
  ⟨⟨⟨(monoC true 5 2 (by decide)),(monoC true 26 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 51407077454)) (.fork (leaf 4473317) (.fork (leaf 453979579121) (leaf 42334217707533)))) (.fork (.fork (leaf 53205321) (.fork (leaf 1064685864255900868649226977326) (leaf 1010214688548219814063071363096))) (.fork (leaf 461496689413) (.fork (leaf 42686259806) (leaf 444985893593))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 3 2 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 20 41 6 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(incC true 9 19 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 100617059377319) (leaf 58203051)) (.fork (leaf 141304358985951) (.fork (leaf 457201197817) (leaf 647)))) (.fork (.fork (leaf 4587981) (.fork (leaf 136905641205941) (leaf 106113677861009))) (.fork (leaf 57662313) (.fork (leaf 575) (leaf 4530727))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),⟨(incC true 17 35 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 27 10 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140203907735727) (leaf 4440475)) (.fork (leaf 464852542219) (.fork (leaf 48051224604) (leaf 127008828317795)))) (.fork (.fork (leaf 990414902064898750246514917392) (.fork (leaf 137997233119323) (leaf 1049843277800734667185862017064))) (.fork (leaf 140204578660475) (.fork (leaf 95115071037453) (leaf 117111747322053))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 61029808365639) (leaf 50601672770)) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 53332689936415) (leaf 4972718)))) (.fork (.fork (leaf 53008689) (leaf 911196409186092210184164016208)) (.fork (leaf 57105189) (.fork (leaf 4407767) (leaf 68727060930605))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (dblC h 22 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15940171481205268579) (leaf 56187573)) (.fork (leaf 138001260109979) (.fork (leaf 443643552467) (leaf 1143928535577249675705230868558)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 58022805) (leaf 53823291506))) (.fork (leaf 641) (.fork (leaf 128106594902153) (leaf 57613155))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),⟨(monoC true 29 10 (by decide)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132503030833297) (leaf 4432411)) (.fork (leaf 120406926319643) (.fork (leaf 464449839883) (leaf 129207986053219)))) (.fork (.fork (leaf 448207512287) (.fork (leaf 137997098901619) (leaf 1158785629363652716749034520660))) (.fork (leaf 52212482138) (.fork (leaf 95117218521101) (leaf 437334549187))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 11 22 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 121509793800269) (leaf 141303956250817)) (.fork (leaf 69826572574823) (.fork (leaf 16516663028424859803) (leaf 4538777)))) (.fork (.fork (leaf 124801482776611) (.fork (leaf 58399683) (leaf 132506789388457))) (.fork (leaf 655) (.fork (leaf 112711552868493) (leaf 53959077))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1030033819615609698666218127392) (leaf 473577759523)) (.fork (leaf 583) (.fork (leaf 101716972740661) (leaf 56908557)))) (.fork (.fork (leaf 4424129) (.fork (leaf 48856629288) (leaf 133605897822307))) (.fork (leaf 55073325) (.fork (leaf 4497955) (leaf 4424105))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 13 6 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555177) (leaf 140204713140347)) (.fork (leaf 4555201) (.fork (leaf 4506001) (leaf 101716973494325)))) (.fork (.fork (leaf 593) (.fork (leaf 138003407855771) (leaf 4432411))) (.fork (leaf 16079778123998781467) (.fork (leaf 101716973658265) (leaf 665))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172)) (.fork (leaf 52883652708) (.fork (leaf 455456154355) (leaf 437603017411)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 57449295) (leaf 106114751783085))) (.fork (leaf 80823433846787) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767))))) :=
  ⟨⟨⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),⟨(incC true 16 32 5 (by decide +kernel)),(incC true 4 8 4 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132507057627309) (leaf 56531679)) (.fork (leaf 54532587) (.fork (leaf 114912858284177) (leaf 1044890913106887354177939357734)))) (.fork (.fork (leaf 72019286728707) (.fork (leaf 103915460059181) (leaf 138004481663099))) (.fork (leaf 134705007239381) (.fork (leaf 940910596906454227163330347068) (leaf 55401045))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩,⟨(monoC true 10 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 24740152582149) (leaf 4522421)) (.fork (leaf 68726792233005) (.fork (leaf 16516627844052246619) (leaf 139100905971885)))) (.fork (.fork (leaf 124801482793059) (.fork (leaf 5014110) (leaf 54303183))) (.fork (leaf 4407759) (.fork (leaf 53331750395977) (leaf 99517413531813))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58186665) (leaf 141304358985975)) (.fork (leaf 54494462076) (.fork (leaf 4407703) (leaf 457066963705)))) (.fork (.fork (leaf 645) (.fork (leaf 4506061) (leaf 138005018599603))) (.fork (leaf 57645927) (.fork (leaf 68725718556749) (leaf 569))))) :=
  ⟨⟨⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 27 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 52229017165851) (leaf 4587977)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 464718308107) (leaf 54876693)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 137997233119347) (leaf 128104447402121))) (.fork (leaf 58384717) (.fork (leaf 140204578857083) (leaf 124808194449539))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),⟨(incC true 22 44 8 (by decide +kernel)),(monoC true 12 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 37 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134705812644067) (leaf 98416693764227)) (.fork (leaf 55253571) (.fork (leaf 53332690001951) (leaf 40669405231)))) (.fork (.fork (leaf 52822711) (.fork (leaf 911196408632676376074215096368) (leaf 57088803))) (.fork (leaf 105015105675311) (.fork (leaf 16408510665058967587) (leaf 56171187))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (bothC h 22 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 1 2 1 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel)),(monoC true 19 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138001394393243) (leaf 443509318355)) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 4538785) (leaf 58006419)))) (.fork (.fork (leaf 4555181) (.fork (leaf 127008023060679) (leaf 43432789811215))) (.fork (leaf 639) (.fork (leaf 1138976170883411369896697167948) (leaf 4530727))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106114751766673) (leaf 53332555767885)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 16480616639220310139) (leaf 120407194820635)))) (.fork (.fork (leaf 46843117578) (.fork (leaf 448073278175) (leaf 114912724066449))) (.fork (leaf 4407719) (.fork (leaf 4522491) (leaf 51944013910))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),⟨(incC true 11 22 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 454248047345) (leaf 822024830477183337389646970892)) (.fork (leaf 4456879) (.fork (leaf 138004616012003) (leaf 4473241)))) (.fork (.fork (leaf 461765157637) (.fork (leaf 140200686117039) (leaf 124802288115811))) (.fork (leaf 985462536780692576485103419406) (.fork (leaf 445254361817) (leaf 114912858317001))))) :=
  ⟨⟨⟨(incC true 15 31 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 20 41 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel)),⟨(incC true 9 19 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62128917192777) (leaf 58383297)) (.fork (leaf 96214716899343) (.fork (leaf 85214231765019) (leaf 15971660945005240323)))) (.fork (.fork (leaf 55958169) (.fork (leaf 653) (leaf 111610833232003))) (.fork (leaf 53942691) (.fork (leaf 134705544077493) (leaf 4596271))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 18 5 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 7 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4571547) (leaf 56892171)) (.fork (leaf 42336097181701) (.fork (leaf 129207851311203) (leaf 55056939)))) (.fork (.fork (leaf 137996964552795) (leaf 4456953)) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1054795642494563965795006758954) (leaf 139105067163771))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 95115071070253) (leaf 4596271)) (.fork (leaf 61029942616163) (.fork (leaf 4571537) (leaf 103915996749877)))) (.fork (.fork (leaf 599) (.fork (leaf 911196409186092209084383756336) (leaf 96218475782191))) (.fork (leaf 53332287332425) (.fork (leaf 85218258313243) (leaf 132506789159081))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56138415) (leaf 136901614280857)) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 671) (leaf 54122937)))) (.fork (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (leaf 4473301) (.fork (leaf 455590388467) (leaf 5218380))))) :=
  ⟨⟨⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel)),⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),⟨(incC true 16 32 6 (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53582199) (leaf 1138976170883411369896696709196)) (.fork (leaf 106113677910169) (.fork (leaf 470758843163) (leaf 106114751766697)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 89620063739907) (leaf 69826438291503))) (.fork (leaf 16476099295160590435) (.fork (leaf 139104127393965) (leaf 87421577486363))))) :=
  ⟨⟨⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel)),⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125909315919971) (leaf 54680061)) (.fork (leaf 141303956300009) (.fork (leaf 58384669) (leaf 4407803)))) (.fork (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 1178595087991454503742496538716))) (.fork (leaf 435857973953) (.fork (leaf 122606218076311) (leaf 57269049))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel)),⟨(endC h 13 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 15 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 3 7 2 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1064700371882249584611865968782) (leaf 141304224751809)) (.fork (leaf 119311441764553) (.fork (leaf 812149115899509319876720771140) (leaf 56351433)))) (.fork (.fork (leaf 5218911) (.fork (leaf 113811198828687) (leaf 54335955))) (.fork (leaf 4506063) (.fork (leaf 62128917192781) (leaf 476799378221))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358985919) (leaf 55827081)) (.fork (leaf 43488321625) (.fork (leaf 85221614641283) (leaf 440690401997)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 472369652513) (leaf 38655893521))) (.fork (leaf 4538755) (.fork (leaf 132507191861423) (leaf 4489627))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),⟨(incC true 27 55 10 (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578398331) (leaf 125907840344261)) (.fork (leaf 117110136316053) (.fork (leaf 452771472107) (leaf 69825498701855)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 467805692693) (leaf 1064700371882245078263190896686))) (.fork (leaf 141304358969537) (.fork (leaf 26941189365777) (leaf 62129722466349))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel)),⟨(incC true 24 49 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208)) (.fork (leaf 460288582399) (.fork (leaf 138001260044443) (leaf 96217938927759)))) (.fork (.fork (leaf 62128917192783) (.fork (leaf 124805778268291) (leaf 475322802985))) (.fork (leaf 55777923) (.fork (leaf 4424141) (leaf 138005152948451))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 19 38 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨(monoC true 17 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 40133315338245) (leaf 68725987057741)) (.fork (leaf 4555265) (.fork (leaf 136903761928345) (leaf 4440451)))) (.fork (.fork (leaf 4473289) (.fork (leaf 102814740209691) (leaf 56711925))) (.fork (leaf 47245819920) (.fork (leaf 133606032564323) (leaf 132505178579089))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997098901611) (leaf 141303956185305)) (.fork (leaf 141304224768245) (.fork (leaf 1158778375661147563935220793428) (leaf 42414448713)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 53401953) (leaf 130305886822477))) (.fork (leaf 62129856897103) (.fork (leaf 16512158879041675419) (leaf 138004481728683))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel)),⟨(monoC true 4 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56498907) (leaf 140200551833775)) (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 131405532487823)))) (.fork (.fork (leaf 54483429) (.fork (leaf 114912858316945) (leaf 62128917192721))) (.fork (leaf 478410187567) (.fork (leaf 57730333745223) (leaf 136904835899593))))) :=
  ⟨⟨⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 10 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 31 62 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55990941) (leaf 106115288703145)) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 57826173) (leaf 134702322065461)))) (.fork (.fork (leaf 466194883345) (.fork (leaf 4456897) (leaf 1193447346517305449837751713954))) (.fork (leaf 4424081) (.fork (leaf 139105066262651) (leaf 4522489))))) :=
  ⟨⟨⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(monoC true 28 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 23 47 8 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456873) (leaf 58384765)) (.fork (leaf 470624609051) (.fork (leaf 97318524526737) (leaf 89619526868995)))) (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 62129856700463) (leaf 463107498759))) (.fork (leaf 58384657) (.fork (leaf 72020360470531) (leaf 138004481400955))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(incC true 26 52 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨(endC h 7 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440549) (leaf 55417431)) (.fork (leaf 24740957921293) (.fork (leaf 4555189) (leaf 53188935)))) (.fork (.fork (leaf 57252663) (.fork (leaf 1064700371882249584611865968686) (leaf 141304224751857))) (.fork (leaf 120406925860891) (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨(monoC true 25 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56335047) (leaf 5014111)) (.fork (leaf 54319569) (.fork (leaf 4456911) (leaf 62127843418185)))) (.fork (.fork (leaf 125906229502117) (.fork (leaf 476665144109) (leaf 54628696190))) (.fork (leaf 55810695) (.fork (leaf 43354087511) (leaf 1183547452611514839356069363806))))) :=
  ⟨⟨⟨(monoC true 20 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 9 4 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),⟨(incC true 30 61 9 (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 17 7 (by decide)),⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 440556167885) (leaf 4538829)) (.fork (leaf 472235418401) (.fork (leaf 4440499) (leaf 38521659407)))) (.fork (.fork (leaf 4505987) (leaf 4407707)) (.fork (leaf 141300197744801) (.fork (leaf 54893079) (leaf 137997233119339))))) :=
  ⟨⟨⟨(incC true 6 13 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 9 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel)),⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 58384719)) (.fork (leaf 140204578791547) (.fork (leaf 124808731320451) (leaf 50467438656)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 452637237995) (leaf 134702322327605))) (.fork (leaf 4972590) (.fork (leaf 53328528793617) (leaf 911196409186092210184164016176))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel)),⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 467671458581) (leaf 141304358969585)) (.fork (leaf 62129722662957) (.fork (leaf 16404006515675783203) (leaf 460154348287)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 54155709) (leaf 62127843434569))) (.fork (leaf 4465183) (.fork (leaf 53689057392) (leaf 455858856691))))) :=
  ⟨⟨⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),⟨(monoC true 8 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43433863553039) (leaf 42951385169)) (.fork (leaf 1138976170883411369896697168012) (.fork (leaf 68725987057749) (leaf 4407683)))) (.fork (.fork (leaf 16476112489837125755) (.fork (leaf 102814740275227) (leaf 56695539))) (.fork (leaf 54712833) (.fork (leaf 137997233135739) (leaf 4555259))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨(monoC true 11 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 100615985504407)) (.fork (leaf 4440541) (.fork (leaf 92919001391241) (leaf 53385567)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 4522393) (leaf 124801482776643))) (.fork (leaf 53331750363153) (.fork (leaf 478275953455) (leaf 55974555))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel)),⟨(incC true 31 62 10 (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43891023967) (leaf 57809787)) (.fork (leaf 39058595863) (.fork (leaf 140203773255855) (leaf 466060649233)))) (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 58384753) (leaf 4407723))))) :=
  ⟨⟨⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),⟨(endC h 55 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105067032699) (leaf 124807791796355)) (.fork (leaf 50064736314) (.fork (leaf 85222151577731) (leaf 55237185)))) (.fork (.fork (leaf 911196409186092210183895384112) (.fork (leaf 57072417) (leaf 136904835670185))) (.fork (leaf 56154801) (.fork (leaf 45099130993) (leaf 57990033))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 19 6 (by decide)),⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522453) (leaf 127007486189767)) (.fork (leaf 53286355050) (.fork (leaf 127008828350631) (leaf 55630449)))) (.fork (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 4489713) (leaf 97318390276241))) (.fork (leaf 1267728283084220674327277469824) (.fork (leaf 119311307448473) (leaf 107212249784323))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 87421577420827) (leaf 46574649350)) (.fork (leaf 447939044063) (.fork (leaf 4440571) (leaf 114912724066501)))) (.fork (.fork (leaf 4555237) (.fork (leaf 454113813233) (leaf 42334217674757))) (.fork (leaf 130306155323469) (.fork (leaf 461630923525) (leaf 673482905652448238364382052364))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 4 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),⟨(incC true 15 31 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel)),⟨(incC true 20 41 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 445120127705)) (.fork (leaf 53331750395921) (.fork (leaf 58219437) (leaf 105015105904783)))) (.fork (.fork (leaf 53332287348821) (.fork (leaf 4538775) (leaf 457335431929))) (.fork (leaf 649) (.fork (leaf 85221748859011) (leaf 827006209981051255601953849414))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel)),⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139104664461493) (leaf 577)) (.fork (leaf 4563499) (.fork (leaf 112706183602251) (leaf 4522395)))) (.fork (.fork (leaf 56875785) (.fork (leaf 46734412161093) (leaf 133606435217507))) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 55040553) (leaf 137996964618331))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 23 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 58384737)) (.fork (leaf 97318390292525) (.fork (leaf 138005018534011) (leaf 97318389293101)))) (.fork (.fork (leaf 4440501) (.fork (leaf 1064700371882249584611597336622) (leaf 62125695688749))) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 106115557138605) (leaf 443777786579))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53331750412305) (leaf 124806046703747)) (.fork (leaf 58039191) (.fork (leaf 4440525) (leaf 138005287166179)))) (.fork (.fork (leaf 57629541) (.fork (leaf 4465183) (leaf 4506057))) (.fork (leaf 120406926254107) (.fork (leaf 464584073995) (leaf 47380054034))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 27 8 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel)),⟨(incC true 22 44 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125909316690019) (leaf 137997098901595)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 62129454243913) (leaf 633)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 437468783299) (leaf 112713163448397))) (.fork (leaf 57432909) (.fork (leaf 99517815234611) (leaf 119311441666201))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel)),⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 26 7 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51129505521691) (leaf 1129071441495734758279226654792)) (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 56515293)))) (.fork (.fork (leaf 4407695) (.fork (leaf 54499815) (leaf 7129))) (.fork (leaf 105015105872015) (.fork (leaf 136904835899561) (leaf 106115288703129))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel)),⟨(monoC true 10 4 (by decide)),(limitC h true)⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 33538661785629)) (.fork (leaf 53975463) (.fork (leaf 473711993635) (leaf 103916265447477)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 56924943) (leaf 4489665))) (.fork (leaf 49259331630) (.fork (leaf 4456849) (leaf 4473257))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 5 (by decide)),⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),⟨(monoC true 23 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4522433)) (.fork (leaf 4440547) (.fork (leaf 4489617) (leaf 39729766433)))) (.fork (.fork (leaf 138003676356763) (leaf 466329117457)) (.fork (leaf 85214231748627) (.fork (leaf 16084282273381965851) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 56007327) (leaf 136902151184565)) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 68723570810925)))) (.fork (.fork (leaf 57842559) (.fork (leaf 130303738880045) (leaf 141304224768221))) (.fork (leaf 52615184480) (.fork (leaf 131407143526599) (leaf 55597677)))))) (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 97318524526761)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 69826572574799) (leaf 16404059292234702979)))) (.fork (.fork (leaf 140200551768223) (.fork (leaf 54516201) (leaf 132505178595529))) (.fork (leaf 72018749857795) (.fork (leaf 138005018271867) (leaf 130303738617901))))) (.fork (.fork (.fork (leaf 125908377247941) (leaf 51004375112)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 434381398715) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 141304358904001) (.fork (leaf 87421576536091) (leaf 1010224360840220446634527490072))) (.fork (leaf 56318661) (.fork (leaf 113811198713999) (leaf 124806583574659))))))) (.fork (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 54225993848)) (.fork (leaf 55794309) (.fork (leaf 43219853397) (leaf 440421933773)))) (.fork (.fork (leaf 4489677) (.fork (leaf 138005018599635) (leaf 472101184289))) (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 38118957065) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4538825) (leaf 120409073868827)) (.fork (leaf 56728311) (.fork (leaf 46732801187861) (leaf 125909316427875)))) (.fork (.fork (leaf 54860307) (.fork (leaf 95119231787051) (leaf 58384713))) (.fork (leaf 4440491) (.fork (leaf 139105066770555) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 85222285795459)) (.fork (leaf 452503003883) (.fork (leaf 911196409186092210184163819568) (leaf 467537224469)))) (.fork (.fork (leaf 1163737994057491022557568614486) (.fork (leaf 460020114175) (leaf 673))) (.fork (leaf 54139323) (.fork (leaf 1143928535577249675705230409806) (leaf 89618989211651))))) (.fork (.fork (.fork (leaf 4538837) (leaf 1005271996146404660473263865878)) (.fork (leaf 455724622579) (.fork (leaf 25840603766799) (leaf 42817151055)))) (.fork (.fork (leaf 53598585) (.fork (leaf 1138971334737397541162416439372) (leaf 470893077275))) (.fork (leaf 132503030833321) (.fork (leaf 67626072629275) (leaf 136903762026649)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 107213323526147) (leaf 102815008776219)) (.fork (leaf 141304358510783) (.fork (leaf 4563499) (leaf 54696447)))) (.fork (.fork (leaf 132505178579145) (.fork (leaf 4489723) (leaf 51809779796))) (.fork (leaf 55450203) (.fork (leaf 435992208065) (leaf 57285435))))) (.fork (.fork (.fork (leaf 4407727) (leaf 141304224686273)) (.fork (leaf 62125695672337) (.fork (leaf 56367819) (leaf 106115691307167)))) (.fork (.fork (leaf 124801751244899) (.fork (leaf 54352341) (leaf 62127843418129))) (.fork (leaf 476933612333) (.fork (leaf 15976165094388424707) (leaf 128108608430249)))))) (.fork (.fork (.fork (.fork (leaf 43756789853) (leaf 4407775)) (.fork (leaf 94018647187587) (.fork (leaf 4571523) (leaf 52228882915343)))) (.fork (.fork (leaf 4538779) (.fork (leaf 48453926946) (leaf 129207851573347))) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 4571561) (leaf 139105067229307))))) (.fork (.fork (.fork (leaf 4538769) (leaf 55220799)) (.fork (leaf 40132468775) (.fork (leaf 138003407790235) (leaf 136905372803241)))) (.fork (.fork (leaf 136901614280873) (.fork (leaf 871577491081897872010833952800) (leaf 44964896879))) (.fork (leaf 4440533) (.fork (leaf 55614063) (leaf 42682916941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53565813) (leaf 57465681)) (.fork (leaf 132503030849709) (.fork (leaf 67626206978075) (leaf 107211712913411)))) (.fork (.fork (leaf 703197093815532109814848192524) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (leaf 130307497500845) (.fork (leaf 56548065) (leaf 72022507954179))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 51407077454)) (.fork (leaf 4473317) (.fork (leaf 453979579121) (leaf 42334217707533)))) (.fork (.fork (leaf 53205321) (.fork (leaf 1064685864255900868649226977326) (leaf 1010214688548219814063071363096))) (.fork (leaf 461496689413) (.fork (leaf 42686259806) (leaf 444985893593)))))) (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 58203051)) (.fork (leaf 141304358985951) (.fork (leaf 457201197817) (leaf 647)))) (.fork (.fork (leaf 4587981) (.fork (leaf 136905641205941) (leaf 106113677861009))) (.fork (leaf 57662313) (.fork (leaf 575) (leaf 4530727))))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 4440475)) (.fork (leaf 464852542219) (.fork (leaf 48051224604) (leaf 127008828317795)))) (.fork (.fork (leaf 990414902064898750246514917392) (.fork (leaf 137997233119323) (leaf 1049843277800734667185862017064))) (.fork (leaf 140204578660475) (.fork (leaf 95115071037453) (leaf 117111747322053))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 50601672770)) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 53332689936415) (leaf 4972718)))) (.fork (.fork (leaf 53008689) (leaf 911196409186092210184164016208)) (.fork (leaf 57105189) (.fork (leaf 4407767) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 15940171481205268579) (leaf 56187573)) (.fork (leaf 138001260109979) (.fork (leaf 443643552467) (leaf 1143928535577249675705230868558)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 58022805) (leaf 53823291506))) (.fork (leaf 641) (.fork (leaf 128106594902153) (leaf 57613155)))))) (.fork (.fork (.fork (.fork (leaf 132503030833297) (leaf 4432411)) (.fork (leaf 120406926319643) (.fork (leaf 464449839883) (leaf 129207986053219)))) (.fork (.fork (leaf 448207512287) (.fork (leaf 137997098901619) (leaf 1158785629363652716749034520660))) (.fork (leaf 52212482138) (.fork (leaf 95117218521101) (leaf 437334549187))))) (.fork (.fork (.fork (leaf 121509793800269) (leaf 141303956250817)) (.fork (leaf 69826572574823) (.fork (leaf 16516663028424859803) (leaf 4538777)))) (.fork (.fork (leaf 124801482776611) (.fork (leaf 58399683) (leaf 132506789388457))) (.fork (leaf 655) (.fork (leaf 112711552868493) (leaf 53959077))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1030033819615609698666218127392) (leaf 473577759523)) (.fork (leaf 583) (.fork (leaf 101716972740661) (leaf 56908557)))) (.fork (.fork (leaf 4424129) (.fork (leaf 48856629288) (leaf 133605897822307))) (.fork (leaf 55073325) (.fork (leaf 4497955) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4555177) (leaf 140204713140347)) (.fork (leaf 4555201) (.fork (leaf 4506001) (leaf 101716973494325)))) (.fork (.fork (leaf 593) (.fork (leaf 138003407855771) (leaf 4432411))) (.fork (leaf 16079778123998781467) (.fork (leaf 101716973658265) (leaf 665)))))) (.fork (.fork (.fork (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172)) (.fork (leaf 52883652708) (.fork (leaf 455456154355) (leaf 437603017411)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 57449295) (leaf 106114751783085))) (.fork (leaf 80823433846787) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 56531679)) (.fork (leaf 54532587) (.fork (leaf 114912858284177) (leaf 1044890913106887354177939357734)))) (.fork (.fork (leaf 72019286728707) (.fork (leaf 103915460059181) (leaf 138004481663099))) (.fork (leaf 134705007239381) (.fork (leaf 940910596906454227163330347068) (leaf 55401045)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 4522421)) (.fork (leaf 68726792233005) (.fork (leaf 16516627844052246619) (leaf 139100905971885)))) (.fork (.fork (leaf 124801482793059) (.fork (leaf 5014110) (leaf 54303183))) (.fork (leaf 4407759) (.fork (leaf 53331750395977) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 58186665) (leaf 141304358985975)) (.fork (leaf 54494462076) (.fork (leaf 4407703) (leaf 457066963705)))) (.fork (.fork (leaf 645) (.fork (leaf 4506061) (leaf 138005018599603))) (.fork (leaf 57645927) (.fork (leaf 68725718556749) (leaf 569)))))) (.fork (.fork (.fork (.fork (leaf 52229017165851) (leaf 4587977)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 464718308107) (leaf 54876693)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 137997233119347) (leaf 128104447402121))) (.fork (leaf 58384717) (.fork (leaf 140204578857083) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 134705812644067) (leaf 98416693764227)) (.fork (leaf 55253571) (.fork (leaf 53332690001951) (leaf 40669405231)))) (.fork (.fork (leaf 52822711) (.fork (leaf 911196408632676376074215096368) (leaf 57088803))) (.fork (leaf 105015105675311) (.fork (leaf 16408510665058967587) (leaf 56171187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 443509318355)) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 4538785) (leaf 58006419)))) (.fork (.fork (leaf 4555181) (.fork (leaf 127008023060679) (leaf 43432789811215))) (.fork (leaf 639) (.fork (leaf 1138976170883411369896697167948) (leaf 4530727))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 53332555767885)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 16480616639220310139) (leaf 120407194820635)))) (.fork (.fork (leaf 46843117578) (.fork (leaf 448073278175) (leaf 114912724066449))) (.fork (leaf 4407719) (.fork (leaf 4522491) (leaf 51944013910)))))) (.fork (.fork (.fork (.fork (leaf 454248047345) (leaf 822024830477183337389646970892)) (.fork (leaf 4456879) (.fork (leaf 138004616012003) (leaf 4473241)))) (.fork (.fork (leaf 461765157637) (.fork (leaf 140200686117039) (leaf 124802288115811))) (.fork (leaf 985462536780692576485103419406) (.fork (leaf 445254361817) (leaf 114912858317001))))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 58383297)) (.fork (leaf 96214716899343) (.fork (leaf 85214231765019) (leaf 15971660945005240323)))) (.fork (.fork (leaf 55958169) (.fork (leaf 653) (leaf 111610833232003))) (.fork (leaf 53942691) (.fork (leaf 134705544077493) (leaf 4596271)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571547) (leaf 56892171)) (.fork (leaf 42336097181701) (.fork (leaf 129207851311203) (leaf 55056939)))) (.fork (.fork (leaf 137996964552795) (leaf 4456953)) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1054795642494563965795006758954) (leaf 139105067163771))))) (.fork (.fork (.fork (leaf 95115071070253) (leaf 4596271)) (.fork (leaf 61029942616163) (.fork (leaf 4571537) (leaf 103915996749877)))) (.fork (.fork (leaf 599) (.fork (leaf 911196409186092209084383756336) (leaf 96218475782191))) (.fork (leaf 53332287332425) (.fork (leaf 85218258313243) (leaf 132506789159081)))))) (.fork (.fork (.fork (.fork (leaf 56138415) (leaf 136901614280857)) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 671) (leaf 54122937)))) (.fork (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (leaf 4473301) (.fork (leaf 455590388467) (leaf 5218380))))) (.fork (.fork (.fork (leaf 53582199) (leaf 1138976170883411369896696709196)) (.fork (leaf 106113677910169) (.fork (leaf 470758843163) (leaf 106114751766697)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 89620063739907) (leaf 69826438291503))) (.fork (leaf 16476099295160590435) (.fork (leaf 139104127393965) (leaf 87421577486363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125909315919971) (leaf 54680061)) (.fork (leaf 141303956300009) (.fork (leaf 58384669) (leaf 4407803)))) (.fork (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 1178595087991454503742496538716))) (.fork (leaf 435857973953) (.fork (leaf 122606218076311) (leaf 57269049))))) (.fork (.fork (.fork (leaf 1064700371882249584611865968782) (leaf 141304224751809)) (.fork (leaf 119311441764553) (.fork (leaf 812149115899509319876720771140) (leaf 56351433)))) (.fork (.fork (leaf 5218911) (.fork (leaf 113811198828687) (leaf 54335955))) (.fork (leaf 4506063) (.fork (leaf 62128917192781) (leaf 476799378221)))))) (.fork (.fork (.fork (.fork (leaf 141304358985919) (leaf 55827081)) (.fork (leaf 43488321625) (.fork (leaf 85221614641283) (leaf 440690401997)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 472369652513) (leaf 38655893521))) (.fork (leaf 4538755) (.fork (leaf 132507191861423) (leaf 4489627))))) (.fork (.fork (.fork (leaf 140204578398331) (leaf 125907840344261)) (.fork (leaf 117110136316053) (.fork (leaf 452771472107) (leaf 69825498701855)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 467805692693) (leaf 1064700371882245078263190896686))) (.fork (leaf 141304358969537) (.fork (leaf 26941189365777) (leaf 62129722466349)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208)) (.fork (leaf 460288582399) (.fork (leaf 138001260044443) (leaf 96217938927759)))) (.fork (.fork (leaf 62128917192783) (.fork (leaf 124805778268291) (leaf 475322802985))) (.fork (leaf 55777923) (.fork (leaf 4424141) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 68725987057741)) (.fork (leaf 4555265) (.fork (leaf 136903761928345) (leaf 4440451)))) (.fork (.fork (leaf 4473289) (.fork (leaf 102814740209691) (leaf 56711925))) (.fork (leaf 47245819920) (.fork (leaf 133606032564323) (leaf 132505178579089)))))) (.fork (.fork (.fork (.fork (leaf 137997098901611) (leaf 141303956185305)) (.fork (leaf 141304224768245) (.fork (leaf 1158778375661147563935220793428) (leaf 42414448713)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 53401953) (leaf 130305886822477))) (.fork (leaf 62129856897103) (.fork (leaf 16512158879041675419) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 56498907) (leaf 140200551833775)) (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 131405532487823)))) (.fork (.fork (leaf 54483429) (.fork (leaf 114912858316945) (leaf 62128917192721))) (.fork (leaf 478410187567) (.fork (leaf 57730333745223) (leaf 136904835899593))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55990941) (leaf 106115288703145)) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 57826173) (leaf 134702322065461)))) (.fork (.fork (leaf 466194883345) (.fork (leaf 4456897) (leaf 1193447346517305449837751713954))) (.fork (leaf 4424081) (.fork (leaf 139105066262651) (leaf 4522489))))) (.fork (.fork (.fork (leaf 4456873) (leaf 58384765)) (.fork (leaf 470624609051) (.fork (leaf 97318524526737) (leaf 89619526868995)))) (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 62129856700463) (leaf 463107498759))) (.fork (leaf 58384657) (.fork (leaf 72020360470531) (leaf 138004481400955)))))) (.fork (.fork (.fork (.fork (leaf 4440549) (leaf 55417431)) (.fork (leaf 24740957921293) (.fork (leaf 4555189) (leaf 53188935)))) (.fork (.fork (leaf 57252663) (.fork (leaf 1064700371882249584611865968686) (leaf 141304224751857))) (.fork (leaf 120406925860891) (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (leaf 56335047) (leaf 5014111)) (.fork (leaf 54319569) (.fork (leaf 4456911) (leaf 62127843418185)))) (.fork (.fork (leaf 125906229502117) (.fork (leaf 476665144109) (leaf 54628696190))) (.fork (leaf 55810695) (.fork (leaf 43354087511) (leaf 1183547452611514839356069363806))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 440556167885) (leaf 4538829)) (.fork (leaf 472235418401) (.fork (leaf 4440499) (leaf 38521659407)))) (.fork (.fork (leaf 4505987) (leaf 4407707)) (.fork (leaf 141300197744801) (.fork (leaf 54893079) (leaf 137997233119339))))) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 58384719)) (.fork (leaf 140204578791547) (.fork (leaf 124808731320451) (leaf 50467438656)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 452637237995) (leaf 134702322327605))) (.fork (leaf 4972590) (.fork (leaf 53328528793617) (leaf 911196409186092210184164016176)))))) (.fork (.fork (.fork (.fork (leaf 467671458581) (leaf 141304358969585)) (.fork (leaf 62129722662957) (.fork (leaf 16404006515675783203) (leaf 460154348287)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 54155709) (leaf 62127843434569))) (.fork (leaf 4465183) (.fork (leaf 53689057392) (leaf 455858856691))))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 42951385169)) (.fork (leaf 1138976170883411369896697168012) (.fork (leaf 68725987057749) (leaf 4407683)))) (.fork (.fork (leaf 16476112489837125755) (.fork (leaf 102814740275227) (leaf 56695539))) (.fork (leaf 54712833) (.fork (leaf 137997233135739) (leaf 4555259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 100615985504407)) (.fork (leaf 4440541) (.fork (leaf 92919001391241) (leaf 53385567)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 4522393) (leaf 124801482776643))) (.fork (leaf 53331750363153) (.fork (leaf 478275953455) (leaf 55974555))))) (.fork (.fork (.fork (leaf 43891023967) (leaf 57809787)) (.fork (leaf 39058595863) (.fork (leaf 140203773255855) (leaf 466060649233)))) (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 58384753) (leaf 4407723)))))) (.fork (.fork (.fork (.fork (leaf 139105067032699) (leaf 124807791796355)) (.fork (leaf 50064736314) (.fork (leaf 85222151577731) (leaf 55237185)))) (.fork (.fork (leaf 911196409186092210183895384112) (.fork (leaf 57072417) (leaf 136904835670185))) (.fork (leaf 56154801) (.fork (leaf 45099130993) (leaf 57990033))))) (.fork (.fork (.fork (leaf 4522453) (leaf 127007486189767)) (.fork (leaf 53286355050) (.fork (leaf 127008828350631) (leaf 55630449)))) (.fork (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 4489713) (leaf 97318390276241))) (.fork (leaf 1267728283084220674327277469824) (.fork (leaf 119311307448473) (leaf 107212249784323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421577420827) (leaf 46574649350)) (.fork (leaf 447939044063) (.fork (leaf 4440571) (leaf 114912724066501)))) (.fork (.fork (leaf 4555237) (.fork (leaf 454113813233) (leaf 42334217674757))) (.fork (leaf 130306155323469) (.fork (leaf 461630923525) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 445120127705)) (.fork (leaf 53331750395921) (.fork (leaf 58219437) (leaf 105015105904783)))) (.fork (.fork (leaf 53332287348821) (.fork (leaf 4538775) (leaf 457335431929))) (.fork (leaf 649) (.fork (leaf 85221748859011) (leaf 827006209981051255601953849414)))))) (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 577)) (.fork (leaf 4563499) (.fork (leaf 112706183602251) (leaf 4522395)))) (.fork (.fork (leaf 56875785) (.fork (leaf 46734412161093) (leaf 133606435217507))) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 55040553) (leaf 137996964618331))))) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 58384737)) (.fork (leaf 97318390292525) (.fork (leaf 138005018534011) (leaf 97318389293101)))) (.fork (.fork (leaf 4440501) (.fork (leaf 1064700371882249584611597336622) (leaf 62125695688749))) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 106115557138605) (leaf 443777786579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53331750412305) (leaf 124806046703747)) (.fork (leaf 58039191) (.fork (leaf 4440525) (leaf 138005287166179)))) (.fork (.fork (leaf 57629541) (.fork (leaf 4465183) (leaf 4506057))) (.fork (leaf 120406926254107) (.fork (leaf 464584073995) (leaf 47380054034))))) (.fork (.fork (.fork (leaf 125909316690019) (leaf 137997098901595)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 62129454243913) (leaf 633)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 437468783299) (leaf 112713163448397))) (.fork (leaf 57432909) (.fork (leaf 99517815234611) (leaf 119311441666201)))))) (.fork (.fork (.fork (.fork (leaf 51129505521691) (leaf 1129071441495734758279226654792)) (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 56515293)))) (.fork (.fork (leaf 4407695) (.fork (leaf 54499815) (leaf 7129))) (.fork (leaf 105015105872015) (.fork (leaf 136904835899561) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 33538661785629)) (.fork (leaf 53975463) (.fork (leaf 473711993635) (leaf 103916265447477)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 56924943) (leaf 4489665))) (.fork (leaf 49259331630) (.fork (leaf 4456849) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281878,8151543455024211173045014564,64095750325580225478420028559423,3961659608259595000986059673665,64313627772494452406802274422850,14383355602767939,127596536630518583370,8451416384296620163979120718,8448998237509485726276882513,8451416384296690532723298387,559878120757257931113495510918467699,147384471681,78929162243978103665840319288393709218534827495558,8212023098997335974059544719,3822993396831870252159535779984,36775956625,38386765970,38923702419,40534511764,43219194005,44830003350,53957922967,55568732312,56105668761,57179541658,57716478107,58253414556,59327287453,59864223902,62548906143,64159715488,64696651937,170744811682,64987767121915256146639552876707,1901354979493,1907260625062,127989809984170758312,15624128417435827,15575371702440116,1038482444534174224814263,8451416384314775299976958163,303476245283290184458277080,64095780548725715844149396213977,2414432684983263628590909325426887180690417430663394,146312696036,170726461669,305741993610885359085577106872766697702,150605435111,4565774347430860575136832295145,123761889515,148996395244,145238757613,146312433902,86238722273439383881367815941645631050595296612599,147384996088,64095819234351943512282986811642,34482156471225555627140485267067134,114098213119,35846809353279433902883828381193537086132482,118260847290719539460,121467608145554379018,117432083801528930580,1344012992422486294958008871585589908982561201649193248,244597424051107799771622916636940865826,252573684006177816238196290913606439203,2463393257448241757790378160817389586702225442443569,89161234958923429303961611988374793111188594626872,8560440773122258826367439165,150606221630,1840079802687,959924146214113622600290625,3644632100508856551023087980868,15324652449206600,1797660381515,1803565961548,15320253865824589,1031704150026294503215440,145237709140,1798198038870,1798735696220,311057201673539447808240220712296157534,126769088193474859368,567164715057864448183450861143331179,1846523040108,1852427899246,121503641340619854191,1834710438256,306806014093868873628156406454549713856738529654,15223485031092607,14682453367886209,1786386157954,14682447462109572,145239019909,281811021314183953288591506789509632390,121467801659600867719,15421421283807625,148459786639,123125328636371276176,15131114779873681,69235813989854400959545846600083,126764729727234609556,38682501290526603175637321275183071092642202,4721985020816235739213540194724495856030,70581075010332554258768285503906,1051739546661867618931110,567179788214572678761046820105851310,147386044847,3693336544184603057,148995609010,122688934323,123954087878666981814,15025548778312119,148458738110,147386438079,69927305056287634861903425376705,311059716959742275538589418610991174083,14928779943711172,122296565148254540229,135573836231,84776730019711454914702035512877163176652828840392,127161046494980149706,1051739115552189626388939,8398524109233535368553402829,8345329897430965788102201806,295711850489736188775409259190474259060337250767,126372767029025149392,8371927150906203168004215249,297674348734314108021956894882429628322611827154,305740289611161949215212099532488085972,4692738435204877347167925724912043528666,1051738754028333201691108,128386126751916298727,70580990671228353688033663226345,8451413137669663191098036714,45110495644783211040979675639321067,15527370857255405,1041729071504341245628912,121503834854666342898,126764681347112178163,123918058929422537205,124314230557874655734,8451413137669733559842214391,721436678008978766194454930590187429531594770173137404,121936281575574475261,127161042247548441086,68800059097355968159131966214655]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1228320720276122980265561958755597198443133822071340382580381701093019346891475464256711772652491693635975647861398470735300082367052211084665591993727861531892315267772967252078717613352750143425406992009873677528305244163046768306023209758877441003721550452980211190077951669410945529776308454272152251799640155345869583536514182530244635176920880782086833727065501722144388166831149826574631612885568221455177197810104834906759198558732978480849159114374779561760940313307679971020073728143448544212080244999291758658732020274984980461425482310871739658592484726533281689184972616479097616676939340527129192439911416529312510908757816413496525146750299117176479030332157300092012794172381374990041908440684808384731628762130033231044492948008616025288707167626143780444211049532853463037377541126590075462670887483132659504070290510281897783868411201291804496798894421878330168421611176480887873664759736909667574785146081584034674994742701439840049881470211361239282825933381087330915495297695971689020559637674630660937493750536896008658655995601287420901133128712709607433921196005397634494409633523328255351912102459539809906458110167413303085517989302240961122796374647224406664029975349991610440416969969177224747268629437540210531803501796880581123834702411266988485451314219031768613928184725122817320601708536774755880639412163289205760954943891816745244287955609609509323639885346089298696047696602228694401529113472618562951395874271627961112152930327612919121951562176568656480336168931632254878694873473298130979786740097826760556608602874224897099623290209924130766375522565013396917095137015577553784247731467855373653422204234908295276465157617329272490809903309830556810359152011861553417548371243420733424200777563827523187685489965373133039058792721990691111901332576300569133545744658619841039251979156821758691911733412644036629760710110566615369300150450715698820754989273931314367477555353362319464969032516644962764849750002242566171963658370412611159720642134804450816041235344417218663709277645685821380625286425043072673263979947935553324460078098464842953136212420299368377029635282267844320889164527355923281232627711500958391198812513923508006000538621739005279619067592024919793391571094763530909665926782111629878155020797419092052417106966021980721236064800055338373191382540228569111455282033546807743341332022511765609969927438176905397816104448832247696806326864830807150607134974533656278384008677272495696854862308353459382637423257521793902439583308559547225674990490505715917197006288897662429293123866629692167107451976410165447240347395684505289203348731830954575415618583175235318989719671304433288659032511462222153812231527400231412186857298202236663541484412172327277550813546906875293502869495137124188429488544464242833559482572263520764937905753490828264208119790858192346511552889660964300390764954222925670641406178223632819320009588606021424939855320106208910606063911495328661990567465363862512610950830062919710825095946958798424608493866249529931248285987569488337984823170668593794969859457478713991031765259510119736556275442499059228055604384239511510044510547672091886870010121369380587898833380579446119647847081430547757651166565363926054286647188898353249023860625598081097437156609600437699922152946994944003391103853109811292180671962425807863935906506834999244897364645716423485072248794018832228893491189302540602598366195353806038397904292144523221091484683863498)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [88066000728069408861265608118170708138271052141065,20402606611,8533844405090736984523903508,1870148243989,15122317612913174,70581075010332608579074835452444,20589403074207529472151292857833917951619998830137348637,15623750214062624,120674974606304743977,69235813991036703948119510979118,4736615763168766612058005986942802563633,14730843690865203,69235815202176403069772645077559,2439314832576714665409562650273912344023626,15623756119839307,121900248380509000268,4179563652427549416711757435469,76006292801014731719675900597689718104484476097104,46710264402,148457951835,1038482426519775446143617,297762730957926503398663511738679300738,1798197318275,1785849221764,122296560900822831749,37484250259842012524943799266415301,1845984662215,1038482372476579113145032,1845986104009,1857798705866,117432079554097222350,14808364562631199524194012085828302203164725970,271180036934751020713509114522490376917,244597423456874819511891398246761239254,1031694024579704590013145,11169720492843011442752615704951481882287906757872555518785742803688,2308641085631612934034811810755975228691180,36843219267795362675362925625846748806222588,294727840996886766499319826449681087925468631807,294727497991594592443221663943957535976337806081,285803329829581245551024742556783186691,532374232387833465962916436630409988,8451637450077511537241461512,14836409692427017,6099033274804232426413989097672820246152851457188593737523787642438270339617548,67237149145333539506497916461064902861678645089039,41182471253289955527952821772271854039102819906045539167507230,4575714142308980677426222142244,2504638410930206115896554092240310257160998,64551381168808963453445864526635,95142064855619948178544925005492386080550140771654288623186581980812089,2463369707861312109452340699098893670032475127124794,2480175237227036855928376740146708434010930350756675,128386078372599272263,2480175237227042172840359879810200049239171472134993,8183255918123063861530694501,8156659550091542019687158630,302666563282271494281637393868691103772659782505,304629028859742189118092537076684159585186059115,305610261648477536536320108680680687491449197420,307572727225948231372775251888673743303975474030,15276268031677298,36696154141114096307688411401343230541927292,8318655609919902329097786245,8292059241888380487254250374,8238866505825336803567178632,14735224557114251,14227716433974156,283144549279841255679351079270186554253,4575714142308998702820921643918,9833197860365142662722582444608522269206364668666198791063,559878120757249813249022404493906847,2480178047126387022481593868389608011879870638429102,3961699507091521129016755229617,274454940333379726998606776,37971137029051781328765050830295993,266528063735506930964549791254217921466,148459983803,123918058931033347005,303467979844908465599124418,69235813991036703948121926898627,8451637449356935600889205700,36347989608005851935649620457165765,34400759434139228051697736707478470,29857420400348812579478538015904711,37970849813664483375029323816408009,37971156855437289494456716139041738,36997363477330665144080504037938123,36997413008230420575052420924675020,38782482959815263049639250856088527,3961659608259324778411347678160,4516285764802221305012859179985,321692972949234104031969997296585806802,3307908780684086572792722691027,2693854246634682870958395888596,3644650234838908665829292250069,3248480404358026903089244672982,3644650234838872628229737812951,3644650234838908665822849799128,4120135278462438794664872514521,288462110706147077643479683010251002842,4516285765982939033117443494875,4516266421989107470946063881180,4516285765982939033116906623965,4516285765982812925730270483422,4654951976229964090230274462687,4635142516864261006841076126688,3961620920271913868842934473697,3961659608259595000986596676578,4575714140242945341170752361443,4575714142308998702820923479012,10527187777519456040206032219439163946605876197,10883939814321707678706251463424657362205643750,296693083278471536193636830794470786966600389607,14735242274247656,1774036620265,1810011362282,1810548298731,1834173502444,1881960846317,1894310384622,5486784809631421341623958737903,44785719597174923942692205560665072,44461201043516497215909049540088817,44947978874004137306083783570953202,44785977091124784314196519618745331,44786076203709068153779755927016436,44461557650050641426996599906440181,4736716620114328340358944851130610750454,38803245693227757678421519636638503999542263,146312958968,5397653126802873961831221793786,44217812128272677170821682524656636,44217990394058842542234905365320702,43974680706978717497238629567304703]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 36981272655301796246349705203763181550390925652403458757222172889770561411750446184450036309578390429059335312586651832626557196444737881248212765426604126808895151686670225859915964501702840453815904942617198275371526258151928890101488353461458118098687207194973624189441872151527089785574687938978477077409719118664190681492895545743096850170961836589328860417113444789222327613623343933070171948334954493282857375882416319735836939658807611113084992526856417676614129687965559939180840747310056449654551390050180757646317858477174815604733062365223981217909652670652871636948784425773600310777565385234769684279286346054985250441242354372169699892278744612832337413994781212802080474720238047218553653975415320960936721323262149741759171212953226614369745821705751773652001938193842333313046237669893281958999824044086426074291745776787927951618214154645913334470519736388374921567663966089397305480498209756250986825129196636852638755658295870821489663552146711642413440633686410754149360788556300457766927021298434316128737739430831587889247443316813118998938945886504516884856036974083243545149384791925879084614531144017158452393944318118949486347231793496554399684194519943206596262814324643288426827583230190039044412391961073645745108953881586107862975382790016617983455652826765471080426487097723076433774355814377587827344024187891430556381853280416293763073500532967777785081283731530665214454329754972273552603605028968536487232257460017168017189930020517929169451780214513413585435884423270619245603852110725780421964069608922338686527800548217964822408661870706833466008824892587051253671424212283386578210604610467511748564490375655552686790425598814617754531237195941427785148465530092819054792043606152957947580350636232974165290134909370948703061078036099569066239693216210087298141843222087057676083936364927928807220824187196796472572770698190548540484937800988209519516172588727259159209822361332919634264082454443170086856185784540696610872653600229058610021664908335315903051616550397040570020696334033876082217513417196984498168480860110182701442305635419064746182849118701472525757286534223776099538474882252504668168238238261852880954444260123085018088411517965933640372957301963234291548067645652937225139369184694464956270235493694321581973313971172035999510267815176067696428770755821604776721673697922933299309235992181094254375761424521556864858131734333838326734164930445918717633581584980931832196306154739011212924938934646117734087928899647428430268811591590077437438063569269520210291465391339138248994195746865687474671055081689452984087706760683447116349821644625329024243217617006174295661208128980418158121495171871610277533528589621413118460173063625638599140771111428152084761059375712423379009544862317258992873005108207641204628321568679841786245337950179829398915003733571300653114534458152197279036515414918743044609082798508421138146675556104656965989416009595420071024062072238613573105250348400967254022206741440190767158393385505077067144271803617218273340112666779425354418707606575563219872297279047734314354454514681543993613369254659016904652009358372791722657558797463941241443446221163124366271438193742947585435515623103265512360546905361058629027480490544911536656537164768138442675585359976161362139729878317207921000068227220936451117098257711062191390439545829949847812978359506003408404152725396056576712665181297769873518968070108741837101517441098559111370982685143856072324201844384)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [44218069622222537542325996582736896,44218049870799285927118155486925826,44218168734806821381909232891008004,7883151592712914041070687242,145236661259,145236923404,145239282702,43893293574614250444038526504080400,5556109451831402637018309694484,45515886342906384077954306606961686,5437267208060006130627993768984,148459918361,5476881289317138299424765744155,148998493212,45029286778204909359192795416761374,45029366006368604359283886634177567,45029465118952888198867122942448673,547221897164575450549104420306555938,125539552712201344036,126332283006326477861,69235813992955435547764557419560,124314472455802131499,127989809983096886316,8615846824533484254498001965,123125280256248845359,166441856444660025612658211763647387883485074058094554747954,36843219267795729181776880734129774940722230,20581011483265365810265073901266469769799111073356420152,554523564621892117937061686239761466,554523564621893003380777224298435644,37202557447264359055945085551459665806038081,124710789224084608068,125539504332078912582,4586521565243464228630873813984763253833,125539552713275216971,4601143073207005451210001295472451392590,4586521565253371375722615702271308928081,127125013299914675286,127989761602974454871,118296880485785015387,119053577583770801245,120710959421247788128,2446561234791766005239348658833204939231585435227235,120711007801370219622,2446561502400708387606826364515379128699698555229288,120674974607915553898,120711007802981028972,543652193074331871110774166021543022,2967424424514961720574726897470906058249329,2989202495997901782236382872346539223782516,3021869603222311874728866834659988972082298,2308641085631612934034369088898206199452795,281815159004980933183323050765439997052,281815159004980933183323050757386933373,281815159004980932740529128797249999998,281811264752620426047860531181550572671,32291636405231357677767748917236865,32291636424574613711617968346076291,38620203875945421084130078857467014,32940752769725387986456499514872968,165505519041923444823851895927984100497,220661827365028850651958753277446886547,2967429076082324593615180072895991424291990,362234994638955640049776236956856423577,29856826167367814509814035403674779,10750244229500660261384961928487635270782686364,9278111914186125189591546844328878103845934237,78929162227644550053635273042151728061809953346718,84776730019711454914702050021020106358311085151392,281811994919366157507995793282596869284,9833179898875216803956658095132899612981051190829436900523,2447661063330048512720323292452462393105861654451373,19721992341941682805469672339437155862404489917459698867,4331965722258202627208587964369940354232,69909253375505328485190044751036,8533844406189608695457748158,1051738321682768973370566,2528407556556816421721069184797808806231793400386761,8478009210553279853588747468,567164715056655078543100153860986063,64551342483182735785312273929424,4601143073197098295116248308012542858450,8615847119681389467405227221,68344497162750221343874805241048,547040583443329621169287440901182684,2496254565137026954581834401549487125096085896402141,2528404791258953328915313917759957864324391495636192,565232676908339335781865885956936956,36711272116292281423747020987856075683370241,7965365632176601307259180291,2414407931161543758671389886831272523331041799279877,1051739150345117590459655,8534839054684247048303482123,536331471165347983835383557687186701,70580908382810644895949970019601,169727544830055051395308170897972666396919911024935240307992,559878120758468183801602772959040798,366887455121130308600791643515655132448,359576782283967649014792691971842217250,36472992052585668895694808339989382037312803,559878120776602071095822210579633444,2414777276490107186611075852251546888162509640176933,8425041082045989695397926182,44217574414771062262949809348252968,3010980567156293577258751758876491555902764,8424816769656296485252338989,8478009210553350222332925232,308643162995477701283568966365760864656262534449,94225387176225045088460890468886163880890822180500649556428189446804788,22068053987224314990913578076607798,8369199393371902084001928505,169727598727312477600173257928571228719590225034542638535994,772094465794574496959011806410387358098483168715273276081733441980580664645,4601143073197098299838614790882188072262,529029348126754341461529853155185991,4333299087964585534618404165182371763529,124710547331526497611,10750086337153180950152999049765979870052226380,303747420935432045086235867252012619085,2504638410930206119524807686988434405168464,29856974723799453842295492120581457,1041729107541934894617938,298865979671036180889779108848812411876906636629,1048517509358860717888854,69909257002875335211928843457880,35992595757355259388912373816960181220775257,169747532535443707141347871707131304290206410843286199702880,294816913309251991351515999386922427572499354978,576495772315336434556851234006439267,8507248038050211569595913576,8507248038050141200851735921,38803245693227757678420338630653635521320307,29856826167367962137818616701556084,1860289493077123300647679554346998926565180816807203535018213556395140193628296573,1051739150345126180394367,6447142319150858909399628435975628982694904637130390430278960163819709790262670,1406931369418625690387893446154504492252734043795330447,52147985132575203757697957737734970909602902480644718066618721092377432278612612504,4595639530368831706997882101820084697864254256783519885052148972484645532714343897153683126307232285216604341867622480717014996474,7965365632176601307259180540,567244099596145945448374876422084093,122296468389083551231]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2327790590042998917803562243848949123028363504950654190124249085120660298060461256856281879150127464192246985133680289084175380219014689618202497750037906491720237219724667498703377473063538069177592971457293785008693087201698561834993422969568366685828293042014363761053667858431673131600799286463717630650910882241462307468341519632260717170184505117773033515255449397559772766727812931771426316195312609087163852134136303750330248686451580018124694366994553249387518762060390916558317500327340280951482843321167963494371615867856364575832236226386760536771387070728442560472172739455434083474292714183444651686071640805819871883695496440400252093276154604180744672798649088606870099483753746340877520380706422243993494692290782607851652334013059407981152270034223628700290535188100322678925178987203274770603974377541682915537786172980073857733158674863623376857395378554458350173270918322974852425781877402211407735392607582521164592033069733366562075902052121675543901065860535178237175660830351823562752941102698325912218892305058211521911358062194472248091238318068122197394433947384749956629838655863935358850190460273856965937716269937636676532607020038877312649756410606366577548631649450080345807164877461241509372100987100299609062323676829168764995195928714054688678412994868253012640432741615241360302047914596860571479801795075812584386703055665860740140579418578838787561568945661600752809266453637479401970029051793559559103406066002370197574515832842335009871748701862912732210647938149795168173073122571182525284709021077203082776738163271414974448804004201931186059365609924717837527376820618060615939237237325005811658507337036303736094931588855155603722880980688186621194969625829744272663837905612493268973444209326994916219947779060420249029090943023971585410544085364426116870847085811419452800219438900132240697751863098162663410283057621925345262174418960068149706397339729308042816022024137813185310293438854314609947693211502928067929116412891497591685602010690136440200556173911872433432032903778458474451641794000417309315733734615625457096821466301308648724114361599668922612391725321807469061299261787634620818312933359525962047317688358866253302723624816203597653371188359057609790298100300851906684780459112419668584864287539979719029433580519203631801225369699118915878885111901231345699222619424921221990280944582461005924932680309557612358005253146102890191174624360288095811324686563046402914490684148625159156790743922503653798650638606903772726335463579303284020759644144744443731988899136805020721073828603399940109363067100061415736364910177835450844911903348819990620700471091369489625820131457095287363783129452555105794118930416998807859209487688508191019304800812504211286453846739973348568449839690146392840158975804059824653841776724417021439969982444515580563187871867805639919022718545176424381397685042968743069995669261321262052123063219432107184300885656064440813222703333329842574144539388657206052655846039073891620511170015115987779480661001736455638838588074882510242034212356738646858384442866219739936653984600348486015931438468717342665170609311476341598061053024212925146647571188782117979861718857303962001090358369158117245864130684936490589347345924039211509613424989896464133934636736825097607904305775820420760095928528063011771822210492129390893593094846646501247252208606787752950498124)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [39149314113650244929855378743219858489392978498642431840245242273569703784305259710046000640941065147023184965116792679600067641972235,124710595710038119984,567245862637950685594807562069448254,2504629105766209310339425597183171434550848,2504629105766209310339425597183171434550850,37403100767231881279788628933219907,6155208559730273670599878962157263625114503860514682443336,19721992341941900602135886924655322919983420502490322604,15505369269379078811221362790498220688646081446559350246668271614294323402472926709343152387156733946074835,4516266421989107470946059720404,1845983221462,694494991450978897979650256016656112422382399378429665,1309861528508219086112880831505665932816460311896257952099702552,38067225435891838160488710591369944214869786,6261846796260343450225083898599233877014106127059640760618924308452147279796000,2967433065957455996594894795497731973257147,4677450348870318467740678905837886707654,10750195224851652970192670477069933422734219210,308768000409546273543840592496211931698878584782,69909260629505039838295317288913,2579200715587405730527114056691923492225539925579734,2592645885283025596789679687326294412214987312583484090864765933374298472376902285788745696781786247117847081190923802585,169747533139772894714092267987145383979807642881851360647131,32453885830527166072562766548572124,4692071856823952525224060317288225380325,20721706229928632769135362788909023146701995238279780335,37484418596715551046588198447159289,38803245693227757678420338756772017273739258,6262751421957509983001830546919614251294209798814841077525482570827209101121531,570911811031785120832488057880516606,570911811031784086931960470747813887]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 20913118118071691764548738636204142014203541296688746785658124586843941694882036540717490200485405606309071563508738006460567848655205492597142814122456402687977700493968030748823275352722589101394732898759105504600566254516376602948254609738644746409281237720228124054601629420797143969438098546943890205936159605764865368537396792668521717915399960492203413064853397007892319969014274640764131141546585562274517823139443197246197682300623863416327746367733464491915278926259525935531061307103077595018511496160088919155743680437615224563717103160451096395732040858124968652238143983233951695156527655715649720764756979870880945471497090719043881472799148369698397911584594393776458001728055835570819766041834164934808693233832346467496152551117137175480727188844398458225174988374636485427477675512695805149381366290390089864690238479235776916461161443124626837689876436980889529271741978317403699348943523849839508995879978262605877951499617403676899863362764597995344639776778496644369367552752041817451707455965608890075115956278144793872050786582288037120507438332573416142134624553548599523435250935026188178681340075818663900992499998033008148528215687699157687333056372266784345232797367873842250904614782296374530890077074529972145781581118984639734947075106145322055842727583012137251910887200416710255914756178972978814993326231296515021120466260047872647900432760066307662105154991032281918554156270348262116641152924500192820349109562482206941567511484819010840684102929728810087234197232486246443373468176657417213199844596198468350272322588966143986264934611076106167147501928070627456358787875652747984778136641329198554998236292232910160310886231680063330488865972090050602796244065758942782974198041974803467134616383291339469601330467174245690136465922734365109109798021613511046993303157184315007935679868531120549604313329038398865846684682559286360829697045353975070791613437566189807052074896417296023024066286545846485498709344726327040060311948400578674974818061320597022942481712793306895670873584384946493069020240971365909465444224580932626157790138629144133426002205949411548636418022200661357955575722674630995878804601838102213103432101104534401167488018522626463569461389252859963900539623404979610193519542584824239738403895313023806706191858567343605977784264548734378760451721633403864463054845235407750131745475480710475142360965972520415282588157531225420294193750778430593783446940707291478546237579910711619679919803811755962731425210846951347610354798352896216996108885613365483118493357525338608079428680005843170498712155054808036071730398226989756392393831255654675144851011954112306589988504889809020027651525879524482918570705628559462557222470913857984737157969313776810388360180110573430924876299688030184953883049197210952665704539832433355720560898151758599551955483841570497616063283316766644579435536782423979959290375835418588223938329605774153967163426894)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [20718694437262579516028829277038634400392074487308326919,5689302968870292904251117708635683248427106491572228986888,266525142801093893509466749988326610953,570977825789833797331625842996746250,134470283181817740531354526329401211419010888308748,29856974740725743986883362989512729,20718696629515035512383206641987005360514857166365104161,1269244028017125414454648172805413959995572137489602756,578212200768125867850180787944462582,2308629782568803804637782431841925297609162,21238955092238545688901055998576983454007967925801593516665741031968635656969213508499005178439617979410394259019206355950028,21238955092238545688901055998576983454007967999911244836990835153927757895991290641154158209747298983612130414830133841074653,528804409455347000355622547974363614,7880733741073656191928867295,8073828112005269128414157296529625817808116192,4391781955624184819130839045767553980900,22068222385755726752126079846455781,362234994718233369408034506071582579175,300704261041001535493537171459701390906553899496,366887292782708737477606301156369897962,2967429076082324603288062675563905038326251,20317609429279788282795191865677190057093968087891417580,20317609427941743570883354477177793405817378622484355574,96613187723219913601331621414378955586120444413505920155856757984208723069439238322659219470998790104157925359333773545215982045155920413414189917413443155106303]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 535260088907641689788123376478304404787628197052278875812150599890937345006962568659476364592006621797969508129268730546722080030963333999226030004550171022164551380071744467651610060932809193594114473888671562504186833821735736484210531873458250532430842761966462271441298487157618621446987015076240553734846427850718224244777251986615953353704550504710498747537653537041651328494122097562731114728508255559617026629971412090350955281126488481226493164456642828999231314131174595057970294881410781630041711005756160421164814691153312355807506856843063391682622960771549363918308934883059218337756678029528694426085350663424136688942551693394427564533959663953872057811305827651515716215522028294149352279983773724483185548036805841088326165263104584129342877459337968351231668362397018424628884325591611874384802725060942562013757688443225550786188626001390299287147768535138645373203748130706988136934102666917135365818437576336993552233082813448416886630057492682502599948048089309737581873876262119798593983578354797214396833960900000739305320873527392883667725742815610543100847687575586454936711892597453779514183459983987886550771677513225265005086142926253781597939588322195320794143323216326383136695225532847102014337422439374988112972853972394633256221716454006256798209648341280167883894233349526515322592121852532580754437668874004692892073541655787799776191665981048081702807897631294335249766767898592806503125453893014818280601500997385833803400682295073151375401745663227874946802036451203698739027542515439118593348300952334265388868875758293261931739620943488515262692967051479429140014018857564381282498875746970834743715148073959834292919953718544533864915370191919853756748001123288419481630037842808006605137188647952069354351345246034438617969565965067781408224089142776031672027998022750815135544640655189612775367496995675057388468690477661263251796182853798835560966990111071909935349862279001804598246900661462247779400768814817792948628965654194076047354939674492004253270017092335745281863485648896803708808356630381685549302079703934493751757474765807747820334593491259549816049525360663982116878775315969393862569884572427058945265232707073100676202578996101220297663121969886309489382171703110408383957072922686763350818483628889112653109786556162639130875621507818937915121930472336763012297545612970240276942066197816423105944084615105917961957669044078381268334006737384871530844659104210715182134312455563384713259305416172423406279448712582646793056470480410125226841006903343569184662672001459460463233513059401289613835733603039989944336697496255477694797746389857073813564677214668498146933853017051192617072177606860535400955253321930514455211390161062049309304660914481834185917118789479507347035276909840703402423412489490542650440811680189946845423770453839821135378102128474283981649572282766760113641259135465451835057412855917968377929709)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3021869602897763608088399082635996689439263,9144400007775491243421273071796042681582361134,8609122225337674333951574607970674652257196592,281812644075321763204737861099017476724,8615833542823565050775149178,302790409756199321472678572911572867195305302656,169747532534712554909268846696812914230919361662951125785225,123125231877737224844,8369199392813455730207988399,8451637450077722649916709560,173086936721102476723399191274286866193139825902307137591999,173086936721102476723399191274286866193139825959482280024789,8523184196511125708978075642267423543435887425812152264847019597516644275042339460412589340526460229028833925217229688,69907498015659915682935819311997,69235817621356081910089396624257,70580937397474190655024633322375,70580937397621764607614309735309,85374812417503805733884641100555489375874628401213484415982482,306806014093868873568729236397474122205207632794,20718692245277737920531828113189788387467595502118345644,80553924677041616943078183348073366783196692958853518541101998,29856974723800339592255804840254384,285804384960600707011213509676953443250,528804429267223776993679060678843315,2967430406040942752696154964602677319801780,5387806432348279205700546337717,6447127103603959190851192259252646939687515913073112310713070912022057976961988,764472514154177387165928031577897214614203189630751710515663050117520399309,20721134342616115339245417462234101585375123070116797390,20179921358733400697356446575370663819080889940622547919,1287202229787242297635383748106835897103699302027828178,51800954415977086386909639386743020292919857672402469057736552919325056665231924180,764470114718924010758986306213554469867073235924898104404712231896208219095,8631829106262572350326595003270679236843475187073389304794,2967419105087613117273942953059006972074971,294727497991594592443221663943957535976337808348,169747263751407935020244062775339014212025499760053079612383,178010720192584928607272639990070610885058975463391435453859444136601583246002335284338697837859753853537873473861168401024107271475417165001297861631]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 24155235517037562351356274733471173771695515870961459710805561104472305021303623206592099184513528812896414109351437956605569871838804883204464012789049145543672853607184287954845326385155523506386457857550412226403725063168008218261441289376993301613947274812643669836809343537485508623701736834067797685986659454760947282079357782702516534086375257116133955518089839826854296361374235294434618562719781419197233044996741441997053320085642587730020936180433040232476973154572634808362581268877826177809676835385803957823904410840090025608888947513117313416029410580812251900268721495277215708043947122406073458208722864940844513026508254619058670451263340921530329292607982010475176554073680091308755951258180897720301426818238813985215205972068162809681481407311784223556473702412111915264314572509348028947986267841395777019983358927100978965169129832022839296415151625281476306183881752303948850680027958182403925546572383635563446350980535831177757979870545529551156637631811088957483440904384068522779704532801226025535299877748497888342311155302043937513429887022437862518670787769575053816075287981688846827551866442530740007048091587237033911184312888762306912927639522331876770931846157849621960331279770046164130660490068700360867596271860685590867884073745398464759637937700449512870938190741738452545719170729463622113883879144297512733953791317616369030115573870141728214583687706452547100231728683332848449036793487474500130487318555020414889023653204566291491947108384202695852681454198278785821234353144147846688766964051782166581660640597574682833541313472115852122534948857714002179668395412563392832650513182035286013790472137411211306545704188742318324490739077708665760615977323749408483775040703569370301498486053428870392156700012106472809669383547626846908368804732781037577908583545120790515820430415041467407715445703458651327177309775689698784410272648728471981073440681394994679382377483642971748984402447749597582246994025811245917379608631734294410978995545578511741065965302101111998672315550421241311365081648560609908777076244459455477794179053754320919074527471360041362033789142174594608356746861914840985932676212460413120448997538760489458985446269614187869200703390516558423481190983910985264648491526613312308936191753582451888710060264810073416359319322970316624550048197991025339352905794001635685693154136544189808862722445000919035564285198115304097304306241782406033196609457693835605618280380310748753336856856506776284890651038020089476740291291501759798206693173923932571234211536431521972742845026942332706720772018151853855895801476016002625844168336181897981053819981313447363497100256875089291274120313147002958404352528508989837518482090201927169031076788360476275097478355915111997226008972380082668647370519346368729778311872902185659572442665130538286962507038625581997666056617210735656998478761916727016675676128352841756456758363913227964479173811235551443348155872848398926404)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [81962471942627599953677514275838189497840244185186400964713573,294727536103886005338456563266032829061151169650,4736724327786591513478630894235364531333,1040427758363174525021737749300222600517076101783709993267458446962480455355199132985204572293481283899494943005851,8615837084598515163938790556,4516285765982884989921915051166,37212286064288032692953225855205247503408289,1057562725047092412252366432819819931523452424494926134191502433250569179543933243412929499748583325913061540338855,8451637450077652281172532398,559878120757253355600389289494289586,4453598765664889211439053914544022592702,308643162995477701283568966365760864656262536383,120895461284069652254504903797173536573682795306102225650090122007213857386247249752428572593291471097417538756,120491805527655399668461399319600369272102599868008608172312306371481758960055676426208249327944088976583924933,119647798036971053352188617230129201277889463951994680718776873678587371341655114016838482500399562723931823302,128656660600580054249795921706875798781338371229447688972818122639699204398930682342937515377016136420718386387,4601143073355558255924246935057416068309,570896480361783624690214555511233752,244591987919657471765626490882205588698,1071090330323869692112354786871082623964301917171991548888297584456983420410524807624062987819502737811338877312224,8139956759090802884105264524930562237070908454457030828486620417059301803589095439419071758483795638297355048515116258,281815158975264327168581900466495167856,244591987919657471617944412317443071373,38893999846846868409058507266370269825828242561914302923121288089131127706484108900818396050248576160857902483442559396180096943496703]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 38023319938374108006205759479616221678078522029922063698131944060268224086972250492729213814753486961556466114365071295646758184575945135965395782128668114385976125156873677678689587974624976607599272378408547273576369296862998026714924205054162277394798104195842546730027816907153695106201746900761363438308490962637452670458630667719433625763372179827928165075617915213467630766062322623375361160398118171941329239698774556150254957091984026779259789837312458311269716488069180440602096308245682214295145634261597448964844987363585540632966355409583980563212934699897656017175604619974915072972493904332083697215233869002590520294481466819451079610653530177380569016916936383922162339484025231314873513147603838191146065230386273631190177190514086940099711963936246748324672634204353674763522480824072920681353675540954198106940365987200272077540737645472554570143627905804252459566842985522851732832029194537989341145960847722906912432033677593483273667772634179122347901314661498975731123333510312081159411961976681202489254760891893020204193857369326731258495353177609941075784746921939275414058623288498530451851529619946783953041344114453303999206514434087761148181567491717641399776729578201960990044394267228788086359139639514118646329642286104002952255796540150191025796021099205045704539498242191110515382016524117360463671079665173736333173427496837844422598112874357033896403184495783227497439273384713421028977542352229287627890337230861092244138493683790880241784256393233984988876248204331507769036603510512777527807225841138508673005354895675328675458921942419773465507905717658810114388902740136989269889241103867489872404891958336601075372512123546968912195693832827959088971848382366098052648264822958938962066887718808423403942444837582814882495595148189988308462238121057483709136740552310428888081891573351531570942257052781427914427502176123872751047582697060571029129324359862518101587939484515465609393573860516599506152743406262399949045369926062960409729451458080615994143059961590200262555390018696494413367802851525144568159377049160670072522542294267983690262943663834052115063343692395468092602576078987790127223595113925667743669008281318391539231756297116982086564388222160484082668912550694590429805553947627607762515405914891152272176921204622686375487101450258632914636613327146805130577051141347856022570100087034209957871843343306879522608640161294179915553943147647128325565322210591157618508604491774631687464046024678091961609455652659240796601638622193859631040729451477530273045478307882968280020170213917580035541973407456717656117801924702192523031847341970045081063501109207152490199193786173495892976845540521387307191999475228430486408139458594522214421666071309330649299985712760105172340173187749186870760374510331549988389044565630222609734534446577251414070904244504410064773324342010383310128404)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [367550365178822037176870511019734179434,24309140885626566414948164072607541318466510443,27720473603564763970092149312283510603960539499882973472715609321257410366,572760915008339202055508137424527172,173989520266925566871724450319305448668396432948969257883263711042968683485396590128007865507779247162632999129140086024163139401,2504616476883245345414067489313903758188362,38389494454510423440807863791437649733977910189607658914345750464283282782571019060142538823650664954193317256882653838944529492844364,8690642723121028803978384271630416308675672889700151211305960291224159756914844560484095542466662080780805908740546381,294861819739838949280120990842162060450134335310,38644596312481027397038645738649423648075137223415722569436679725228620606685862041049851468862281561821117662692729694526848800759631,202828753866489011022680351544943342888681151850055105427484497792484540630929913617205828139391893038651555119407124651262648525790774402896,1661573151810698890867863065774101354933081522329752592587558375067383957862009231773235579718658477932616328165228725272094538717669105189625683,1682913229791374619012073203087140577726284829945626418814134643346073022482847473317026734720069067579216707577191465858293890113914239952461652,203945178147007063206564112913859317853448344980070825968076866738426002577472092827434857593288233875352886352594349500568557673892326514517,294861819739838462502290503202071885714492858198,201340188159131608110835336386388709602324894343367478040028005864562591368873674670233788867530105256383113475157491518854769661655371587415,205433743854364466118409128072413951139804602486758453355533358666347951839528331774406896865150021657621327996843982632976436538027729330008,208783016695918622670060412179161876034106181876805614977310465504172337679154869405093985226839044167725321696405657180894163982332385664857,1071090330323869691645009841056901546568456916988470569842006455602580283171430216693603390244968847510907878743898,8663553843824311621664101287375794439859847177898961176895053292489082094058305994704227608677414528628337431137066843,313496052594897816786353655121123611832110448075040636025149608647546400341252556785224403428376503844840744906259969718381902548646862684,4671455213351513953865668431409156984950140978342777860876289783258061106810477936691270725394802770480176416236916473994563133280,119647798036971053352188617230129201277889463951994680718776873678587371341655114016838482500399562723931823969,5835508788912137774373839737999949967656894700066436083714850040216941941743127106928969978376933857667490135101396929704599505984688720100632107270123036974946,319665597570100905791987303972828066836721868375999743047277583379707911721283021169849425040752257908077365427819670086770961855872606051,783579138595069924432601235657782612798349123874864339951161322434310813241967615284619840346510792520108398002928442767791705951530159637110639,29856974723800044570451415052885872,320710549049130581904360270746052156439383041869149154159638599997881116169811044318765012718051258330252545875259661640981913588855840627,28481961863023590940691387890531012073762985004200785033929316748972514976818704345884128288634,281815159173340778526134768148231233403,11718118688927810854450148700240259661309701646948929971153790404542259623160243603088589915831404660080229394863818527692158004469218766897548770572111028223]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1085184223100591863137260750471030632752470836676976331056893073922402826049555804853854945457362803988272322805802355585615397736148199619761413255799572683590929888697694108262295798556833039406517899563440572372587370867546796255139490150383839887456642731384216286638491803158922073289671211853759535076558708450821647725394214875578985078640534671543565192007706911407020494962757540464439853473261026760189217765793049931608394785610913308429252893591271024353250789933768847990174481779382166505898755914200233141700217514758417298486512470928478045339640097819873604813993184493594040819926396212680045606836743292648175389048515975718509199302296903417909784298615784541164426372578922121623604582410448733833665305368898492758649973994050102809624284695469202247630698916388973323911688631970334845012351758343845574236346443398477134834725589031580149246058018098103151563811443813771243733601350954102944282285894375640388091986747338094529147686715483166502793819952365796972149858500163639343654822687011725328702332815487513540499408184525069102643498978646410074446492068092890127400085666837050338664768450471188829149521685194885694569942852411111112119576143590010434032860498475549725706742094203682753773610017151606798650935746401015875490717721517922570241106273346640121442872200167056502267040996313172218878686142572706125951928270284263478606223730143913262495975886243492442159315052133243779096346121413194296813266690214160388888057718667641419049483727975184283444258828173247761511502984136522582402285934448208250794106660874433514391511748339591721761136281238904314615158617669768879902717199287693729744918177380378000471307027916488654534405563525274163391125591781020832548061826385354532294325918833753255138120622165109992833070415122410600652773737206048809443423402215495196386309076872914751208112355376243050986453568304725641323497348243463584677834506301716801682163858576063164178671705467971066526707946969452069946506166188480347327260788959006059506076057962680006632838639836574146979089810927244861405415016280599948293728904260574170376810791803476944081815841529031292831676573573615748262503158143066290977824027565411967560088424880015857302174150354331631725597307230466992762260779701610777353636853856262645366985276320442159272899161816975519425023533175174249671779768791027094712820748868648133780848853265798680690118783619983954948759656762609606774752792249941239146184592902312657872808103974943830108335735571569341818932683225024689380137493922686926094882246105566680172271248629297377686104653228940424852326497224143388721237371267378231891491519102433631499335501204464240639032440679356351503913877800537196039527602736302046627145808095614236860840079114540782162086079565831259733783296230112545587292305594681573272839657805734478267844934980428453608422936700183090326070647781155444779185565104268644732629336691800162849266278281940569447373456560386893)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [313496052595576638634305141651172359864046599836564429083968555829556534228561870492947252099477469555233213401044724248907103605002182903,35977477782177074272853764230447336079335674,38803245693227757678421519726710496546955515,4580747757537991202111882433942788545116286360878541552206762079932697675797686420265606857150545012613694388276976154374997909758,126764632968600559871,2967429076082324593615475382930757362557186,34401264523347253393620483181912324,319628754331142495727430777817253912997827084499156204659940395618729916479457731415651872655755063698537693226715274133318285746996617498,2464382518668588766438062212812398433922353744421147,21038363958127922324164563478704283503417694939089747110488860607685951604895980664908715965858258214729148757390114656117875469782527945123930398,8139014636096279536657921096323321696881897314821591518750306137212977046536309868289823960415640683549040342821085481,20048215946120654493273706506240048125566617399523909934,1425322150109417373485363501580060656044191969076215628374384285336935295863021244592489610835174662847994958051969519413198405607732,35498353562520027586880086553607694312382774,21449922604898091531830474523868363184565668089958801903340407691869276532783406840079943314463186473928541721230414700609464744393078741743542583,11676239042864283797044811063449813509061795272148421126871690417031433133534255891979110470310373897969981821534704306078402922424672570,362234426345247027546482342635132526908,2967427747260402916223941404964564476469568,11010178381725551038460144660317675635588444486701069476173,36456595354801755629410195677711265721065806,588838196845799222542015346481922294009595387853729034887630965049961450235189013006394756227026350917587422260875375163842903,2967430405716394486055687212578685037158745,37646328269030231535689095004076396276745943959029962445388276574309471899213472633182504432330446246032265046542738860266312838521179,1425322149861390251615604437189837840959878261441452015338452857807714483399255352434604859464516906825853787774701842519255834272092,24759369368467896853354534349020656624426953397828165320998365781069794803257555536509666061423519225757113690856752021286396123240571229,307408778278922026415722832997443009122795971181300822074120903079128418169946769054942184904775688665352407856187777105026423222272368990,25122788730615700298629196252964658891603774078171824351139110880660114447314254498172761586780401008537494951659885110253163424054878559,38640098846787801591861443916827957863734902499135593310861614850661050703152760003859463397870757166713189352994460771421722658316640,25168216150884175729288528990957659175000876663214781729906704018108904402821341868380648527450011231385042609260276746374009336656666977,1661573151674361165159900408323597071555096984295914360428112971759651015658247924177118121151878854206206445402834241569859397049555306724565346,37901430127000835491919876951288170190843170992838026100479205835254809723328315614089817077542062853660065452352814715848632146436451,4716808941258275329742561436862669340450688166831591266768970967804247539335618785505645306744650756742999954111529276561101529445,310488127426633667435727291007168767173393309550148472687566961277870328792742798692712768868753332500346278054247843118940530322146697576,173989520277012480458001410118524158699968175225025484610002530893078819292809427647276584269374930415654956312218163907655737705,2744207833338450011440451157845256800313706,233962301564917945138891001122389860716,38268561107775612400677936416152784647474419931035233889788770586858691447906806170372106827452802463248138930725632692796640121168246,313496052596930564132473292427897493976836969997195029707227768426029654020815713731763960363018111840863574422943340410618033074589507967,244591987919657472651088220817162936704,37484250253795317373405635171950978,4671455213351533655320035470087031225462451719056670580564888815206774459124969848992816530902970644351222773849765371797485756804,4671455213351539811883503656724408144062467366496327624274149825432816326045814262386843327342128677830325099617834247833109242250,362233777308130038105880238570134937996,24309140885626566414948165253271219629915742605,4209276636240164724941923819919,4594963105090856707983744407286069182642376301005558858264120129639282647753801857560176514894903125574876572944279248668698190226,39516262470378117191262592587441718474265753373029838858634793011719652589100362585823672785317972115086217290320560805950180699513235,69691372300930018442830211555748,4808870239695906368644836195635796325653677504753478689889288339804097606681688774466217058894653173522163580043899903370531545509,1425322150522446220405852926035896975590621191336161696780530814201907001293659939057055145509319014484631383758501763582271818932646,8589247504806682855256203687,39394265003671527228778038020477467943561819409214450314183345060017199120666577881788598237002587735275072889180742148736205711319464,1425322827691866078798867643186678137108632887312088470068660075805121042920054285346238666757844684005691064387115026997214600864169,69691375925493147428529279967659,173989520256838653285447463640962014402759667814868844630024556695971710515223008703289912674520267833284599578675415519772909996,38313243082525767351176026633343068502335917,1425324181617152443925556037763568683189728072546985617290289790213241160790221657190162263457970800896724249186832504463334276440494,6419089453213164794803541612043879243612163670534857793558611954878242174343397971317560925801100673397657937842322074086159347463986680192825401775,6419089453213164794803541612043879243612163670534857793558611954878242174343397971317562733753523031301965763806898580994294091890923595288604156336,37402303551409870040463338013601001437470679314183648497882056142121440095719218569296300384122175723828202824000004259045418031227313,21238955110708687362271051064368340901903861443965973862703089726924839053978781992911499858552086452722434652935138056446386,128624276910164540265896841927230940761327327912372,1425324181617152418067538202538253432030615746158832067526891930171066405570863721221197419747354807227202075768762087559721042158005,21238955092238545688869697384602021437685597160997186037561680123931247088649950418460201485997766519861507508681260128117237,570911791224741243513593725497483767,319628754331141917263083336661585482716277906677231670981382925445172681465218963484562991715938926633300416224066801353104873250499961338,1425322149448230271121698952739034600037368251615004086963573832864352708972750528298049208543386547520094045881166044041608861688317,32453598578868994207128212440457727]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 10535427535324567630958665416335146744736453709507087570231833680699285101804522452770714776696071055309105299586388171293939430512228693176943307454662639399527296188182455875758591241130574082532585560310555813232501795904080222740756454748478686517744982685983018825829750366460121733455645741286939886400704972374356726901292942851222956421186096123831718858261097142197422490599276391301545177683378698018660460555665866337960881803743288951498460663265461849183118834684957864418144601704850510980307591617010123208062523961250799240334285594763800088942242321595651165753086186336557385257389789946318620040779451847025806588585725931264707619778603218501198831433619816582728921778516102039646776251165149930129519806257282263830552550902223461126048586297350315809717054895577226241251982690402369691674740506099226405339723364543673977892466088964852278035251295908906981554636689627447133819458748197167683058307081001057607685815077308269020379587865282971449459123270392036563690736510126353230411321958877215497357280524566231579801748624015999467760979653390841374522853812124069151186319635397034503116201330368220856876842443735407429444722195023362579494020316978867170373597218712630389113076208159995510823713371551783310840183040976282618472475028772281368927767661505987304503010617904593548656850191840281294595615209382728843401541672756954029848759129705150270482767129070412301850057644627258401753443517906733715177060381856053824990191978288117916759349598850132773986025226195988765436157293648704344034714110751858529567370473235017081781470811356203959790554079777225539875712161521871911215946634956308990573677510664413109223037035734278409002865755854724453791215705244680052559268094727351614925800541688053882834543802171672615472284334102590016755802726532468194821870214726022876000958496858255517002580629464167962417932267611078356629389117811980439624316604965039220273758970075591994547106844218026750891586092482547278682431491233796567022842284485917767267836899157810486912520672369409608823765127214055248940549400114992529568414329687162192139575519508435352049629605609571918807259904976950720439598139015456999502011544055604312691945522020862598396017722013525289511421719098687987075124510589689716927128530709487261528391976832213022513890438557348306261608733648665111248177039027107480671647575370324730470012492013240551482496937969411569638046145344065357678165422095553311316635488879459995946689217280367087738570171639850169028388821708106583758633530477123786123476786637979084617400638095983338035124445818737138151608389370004082604847299754641749560853727597278317099190321712529335592024766511924608156552209952641795246598576354422766820072466320865203081665723515945763074303343002598109655744018014263635023193911803157908218440191811312388974916227704087583089376655639164002370028226030325470476754247162196346096171496369828173740514028950446823473384939911615082882063970874043748511543998724622871107551017076136737567112323241187346025133864632708013036538054471046791457935978853157175805979251488844594038990023068493377447282239090721416069116243789786149560)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [783579138958489286580404741439148327872980720509303363532529803135010913027449693249654687418919958763234670258357894892522631581615711005549218,285803329829580036330057194135986021042,4671455213351523804818486371467228155702426683153219310630071198845107472051618787562373656600317790784659052620855170140488180406,4717485862570342402325723423453346057107798841380496454135378490345363750101181094019342902443466932544832570893560674318551196356,783580255519185155615666700688950102980000448063337133002760248398222921562296207932787448296595189082441843348228315692736017049532451128451781,362234832399535420818180432880251019988,111506286661763842553011029164038011960067536259134261114144297818623910092140466931918367418223354405486396425644276768300784627510210167565729547789115,39017181925188222322153727619822446620639392904935506711594595391215985986206897919075067388856228637143733972722416866388100539065148,95651750239144212865270039415387841262856080140485783712760123220030175264986893613869179568704653428184998501030787104475006584639686026046,11676239042864283797030034108323711091657236345274143519624038479007535832487077618347695789517265118386126729560060068009999402532971327,95651750239144212865270039415387841262856080140485783712760049103140965844648560457257541993491430009421800847796809475208903730900802577216,95651750239144212865270039415387841262856080140485783712760123220030175251500334445586719732100621595784984451931102959510075790501502624578,4763516511789144992767943190182283970153130316264665283996607155257911174156547925651842477544805187259340042169287100803993150277,11676239042864283797030034108323711091657236345274143641063082657291669209389438369590007938654910409402219146788822885896137973455496006,37897023368763413118884048638058353040820537643942744928167681065453777488882034034400975747590057268045821356857563053677623975715657,38141018301846044826527099484728186571652389497766847116435912944093593863172046424926148257512146330712772212640432716556324833436490,24759369368468475337877034441205525589664558228857187742615755505928625242593571956644688852621751488924846099349311677545621424600884045,24759369370500726861763029384511995435448726496440505582915827813449910359606179606591215323925999393071876374976116367772632802505368399,25077361312380054876378358550462997419228444591741207234288979775591440048155791198046423908613270953004709978178857820618554190717887313,24895651629273323145332532562999648515639292441740195227532022919639052183196828708535187283475946039132271943014145406138960774617473874,4565710882740462648267250998336875755164986204564879754409015903574129069885156076329880835332490244704035704351598748839010476883,38141018301846044826528001325079971723611899058316014221854425206192374658002545144231139751108192741669668702737439866694018722276180,39022727264576685867668576890986827751652943252628130151099985555361652215871782136911491107709667118827807191977604917310626218484567,4534717108319188611669662678412574342959975938781584125187754805628377737915567263133052786868166113799991643905637194247591535448,11676239042864283797030034108323711091657236345274143519624038478344954696639429931118244323188143210649443704672970737245565418702218075,173989520115618166283440754762486807311047500113841820697473005508870716147040443159155771431321896384112967275554163116610790236,95651750239144212865270039415387841262856080140485783712760123220029623057869406254466036353091945993108627686993099065947127998082367726429,1425322148787144018192142835488734264118314983553972612434458332013669997543151504631972672130691200169557394044899760182781880148830,2568159662857411038748007894157803591645264819736227189837250763108291887631889211021150635288557622579518851066026057562937781271675155882847,1425322148787144018193946663018776063017758315660084852288599672217916752840405848834592985438322912759719309840659783056922350035808,11676239042864283797030034108323711091657236345274143519624038478344954696635412218190707742012581310575676790865496028313033377321165667,4565696008981164867673774580242445017816590065459513058081581998976235395754853259324599768575255351110126633549328185813448631140,95651750239144212865270039415387841262856080140485784707588773128533906303026023373439394507596708713112858861576928565068740483992692826981,95651750239144212865270039415387841262856080140485783712760123214601868874870209593986146430809700312486597155791197626597553747711439774588,95651750239144212865270039415387841262856080140485783712760123214601868874842236016511685928093065830938604326471475701467789171126222037886,173989520327447048389386343510241330028152000895527550876198302628052634850243951514793013851985191221907648332450647735248462719,712342381458998143834017587002707516162492701693567291700499598136952015133277925677383880321336005715328796251348640847370189139337037023712287868703581058,10348721924240466487393379394338322920508760966,709462595451127712726360640990692512946104302140924808,1689066588420439982517351538336627778079305980340519137302866710113560585496745822889171864859371460343587370458692691606995457967157468379325321,265862232723678545942227750459126424459,4671455213351513953865668431409156984950140978342777860876289783258061106246519577652623625518931064488862636665220477030997533624,2967419107278430314271948193896984103461817,4671455213351531192694648195432080458022445460080807763081184411116357712356632083635205812327307430959581843542537821383236363196,557107510343867289792323411696349284097831963071443536361967822876789972255846068406785674125920017244903044083674253965239234,4671455213351513953865668458288281709184206001200822047402790117754943524255865327294290625632992212220307136311466719137717396422,4671455213351513953865668431409156984950140978342777860876289783258061106344599292268040512453865274226482424416819780850748072933,32453905637567794638647164934562790,111506286661766820093289175266471287569098437406464979007619661522630255090469776035206385962456876719197479210175247167162336644104535886884491640284137,4671455213351513953865668431409430958666370339077688741132730861600513534188039347612548864786881049184076337808116225848536835050,38268561107775662835245867801086176365079624556600091876022825977370501197639952456689714923570814787854686910399854614016025511961579,4671993065074671953355568740869393064153577731524901143326181830026465163279136982883026140276099824233923846902838413677494903790,95651750239144212865270039415387841262856080140485783712760123218220371663508364512076834722215161966790425272695446954646941059984683803632,172347155538996973415822246935204855685549959487951807579545018731719913644337574512162750799417672261433981688337220311347884545904972218968012071924,11565997271423835362449161996991097397352401950340714823338894979084804500349468378628516060257039486829710678499559949547498034908241044515597545641678578687]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 13717724937115766171391229388232535914559164516988223504986197944788205130370692579445663415647801833038856291819924459515606208965396175992732574997915435000296432756294324223170415515383117749888366896613481016356959591672715686845642101929143742948830289970287447663870506545744855819359946115034597576076307891300473142075781712054307523951801963604027347821623162979926762737219723328768875770545564079937873965073913093609852755270336135239029964895066552919264335889231902752978482884545482863758176474876285191601990863084631903307215123543001460035629431308633521205569471348535262246409800509105413199920156341735588638921712851851745434816879251781410470830062186982688798583837882611436823296352223757613218835732523947506064775186933386084334717907161401423010577955975087562090824484573387318808616688966243451533965795734729418821780909817513937275799115474298141362805394450741942634073719060753640563282884332484529372458218863416825444649202751281867784205310782915020707620535294465336504762707347204295082827643705269566412812307360502499465958633820531875995818248332542667105336270133603147629359694560150724582664555468567373569408479773260691307678393213486396810391740036760029193969000858025893648605571761792732058964661678635134240128409606045731224124061752914426174591798675678709995816574859668185061147060021755729334620098107345583672656063722822259711119686810131212552184245949251658433248056399286868326220041872455584027280909458274099028901709004861673502279681195485398019681858344522609064939442735384190828043928307244016508997651791793122721801909340914264761305179520720066311379145412073565979727403308998201332423038456058346892601344373893662447894407348011813039514083726548545425810983717861492599390903586313136143070826252658503464700662283802618323875983169508311739220494767163788667665060904220343960169355735287341456906975044863203051744836224996302239291016500421946490870653617649439466863261408380849483484084155198732663835447175018187856493315831039957805795393934254223594135226824550301845255356872691878159394468322855078775942366621308042195126417088257167203580798487083775626678100338882292878205797029831124595667084915532656809297210614531891420831830812722138715145135383116410189047130421224944264529476837369017305848052847300609211741696192953585613500730501873170599364778756461868278767927562712415037012570133487166582721091204834124839002263553321427766732048729993612965491303739953890942522304140128626345397276243345353196747172197572538786715923265457694614793836154240534079979550067841152932029102566016772744085842123583745537555761093543064582789840606787516894000907940608811164446716000738149315369648240482616873058853553367526231053848005130552643711697869177764682092172670470040716739731329155072136494113483707203208138271848975962714480108346960482410153819798664469087165724261032752943938371060485531188067165094854550146642096780438555143937279050334628059423286588162050469100250339702470778768240814140804134202530241424368441741290960009109781161335325521140134736611374666772847757259247341750121708168967841973777679887629701848950592299694776645261795435497220200911989637085570575043532572425318289559275472253)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2592645885283025596785851731490282443916503295538809830050659284491691444681712607467027849960939595550149585818754327972]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 421 s10 9216 (Replay.Compact.unpack 421 9216 274363222692304626561959613922862770369182107429141834626670519851910970035375173829854568547735636419055617410422638179736288198662043558313054817736809111976287480752097619160614780714956487880121796171758920616365678391070065122714021838639941008899270306455213031001205357299530062912197520592237280600134903729376929742386898111687761623061897320041216963451580293537386471565961925377271646988784029480216805101052421378667255101308798946982970857205014918721717618050722545687998761286864188321015841628656767390714813091322815883193660176689112169714593199275227554597569539635182411655295089098704166034025945681053791528579849809147770293344667386301275448763459193043643286825581730939712049190109275164454018371620089520021383742147087018684435277499794370276558779504076828576178165369265218418414036155785066541995304143962980079485070041243849098232419513540757297261658880729912681777603761373147470747973236122227972171874073760657103830274120814569195755072116586398509895676253723808277224163161964527907770961185932656701683255893015433779674116680733263022410339102956083376789970512063380694985278664843195905610070928483930871723568889302134841040329500462326347246267688054259644964511710591276264546556725325146736258244496522201913120884468678465930198856676898863121025605989969110536607821652547569950705078121514112437239038856538865908937669678918013464876663041992022980024953719542177268973945718335385878269905589853603283438136816644329281209120133641358168185183730946975263576334356406728804542937565444871155088663283748818831924536822138895862349093275567208168488807982173796324453566118848971758427453316514640586783174725572334498281120456853465815783591436898541135654752034793436790808932916635131276049453745530620667015357437251704339093258758093321979717442062254401143323722987482499977590665910918043343709195721305836771855308184574447956374769635096292002093032793426729134289943237194980721209245275307978139612141100261449032300760468102281063803862413705340564649718323576431922538964969109902643528301917493279145606528117386019363762143630254870272624113356437897787742761362379148901235608149844794186653126886943484398262932306978821676133160649216237980243858976286029592962570424018102007830019838709173700118978179197304372493642912238892)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 235202681505938093380504814702440844530285705626256090367130971541111285219944 := by
  have h := step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))) 9636
  rw [show get s11 9636 = 235202681505938093380504814702440844530285705626256090367130971541111285219944 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 235202681505938093380504814702440844530285705626256090367130971541111285219944)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b15 : f 15 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b28 : f 28 = true)
    (b29 : f 29 = false)
    (b32 : f 32 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b64 : f 64 = false)
    (b65 : f 65 = true)
    (b67 : f 67 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b78 : f 78 = false)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b128 : f 128 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 235202681505938093380504814702440844530285705626256090367130971541111285219944 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (235202681505938093380504814702440844530285705626256090367130971541111285219944 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=31 ∨ z.val=40 ∨ z.val=45 ∨ z.val=53 ∨ z.val=57 ∨ z.val=58 ∨ z.val=64 ∨ z.val=99 ∨ z.val=103 ∨ z.val=120 ∨ z.val=123 ∨ z.val=128 ∨ z.val=131 ∨ z.val=134 ∨ z.val=153 ∨ z.val=155 ∨ z.val=156 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=257 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b15,b20,b22,b26,b28,b29,b32,b49,b51,b60,b61,b64,b65,b67,b76,b77,b78,b86,b90,b102,b112,b113,b125,b128] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
    exact eq.mpr (j8.mpr trivial)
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
  have b12 : plus l z d 12 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j3.mp (eq.mp a))
  have b13 : plus l z d 13 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 12 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 12 0) (portPin (p:=z) (d:=d) (t:=l) hp 12 0 ins (by decide))
  have b15 : plus l z d 15 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
  have b20 : plus l z d 20 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j17.mp (eq.mp a))
  have b22 : plus l z d 22 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 0) (portPin (p:=z) (d:=d) (t:=l) hp 21 0 ins (by decide))
  have b26 : plus l z d 26 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 25 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 25 0) (portPin (p:=z) (d:=d) (t:=l) hp 25 0 ins (by decide))
  have b28 : plus l z d 28 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 28 = true ↔ (∃ i,(z i).2.val=27 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 27 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
  have b32 : plus l z d 32 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j12.mp (eq.mp a))
  have b49 : plus l z d 49 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 48 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 48 0) (portPin (p:=z) (d:=d) (t:=l) hp 48 0 ins (by decide))
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b60 : plus l z d 60 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 60 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 59 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j16.mp (eq.mp a))
  have b61 : plus l z d 61 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 60 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 60 0) (portPin (p:=z) (d:=d) (t:=l) hp 60 0 ins (by decide))
  have b64 : plus l z d 64 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
  have b65 : plus l z d 65 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 0 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 0 1) (portPin (p:=z) (d:=d) (t:=l) hp 0 1 ins (by decide))
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j15.mp (eq.mp a))
  have b76 : plus l z d 76 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j4.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => j14.mp (eq.mp a))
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
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j5.mpr trivial)
  have b112 : plus l z d 112 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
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
  have b128 : plus l z d 128 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b15 b20 b22 b26 b28 b29 b32 b49 b51 b60 b61 b64 b65 b67 b76 b77 b78 b86 b90 b102 b112 b113 b125 b128
