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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4522433) (leaf 4440547))) (.fork (leaf 4489617) (.fork (leaf 39729766433) (leaf 138003676356763)))) (.fork (.fork (leaf 466329117457) (.fork (leaf 85214231748627) (leaf 16084282273381965851))) (.fork (leaf 128108474212521) (.fork (leaf 56007327) (leaf 871577492225609516479488327712))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 23 47 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 57842559))) (.fork (leaf 130303738880045) (.fork (leaf 141304224768221) (leaf 52615184480)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 55597677) (leaf 1228109365533442170262822191216))) (.fork (leaf 97318524526761) (.fork (leaf 69826572574799) (leaf 16404059292234702979))))) :=
  ⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140200551768223) (.fork (leaf 54516201) (leaf 132505178595529))) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 72018749857795) (leaf 138005018271867)))) (.fork (.fork (leaf 130303738617901) (.fork (leaf 125908377247941) (leaf 65427854876711))) (.fork (leaf 51004375112) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 434381398715) (.fork (leaf 4292977) (leaf 1064700371882249584611865772078))) (.fork (leaf 141304358904001) (.fork (leaf 87421576536091) (leaf 59930162339885)))) (.fork (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 113811198713999))) (.fork (leaf 124806583574659) (.fork (leaf 135804115935383) (leaf 55794309))))) :=
  ⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407735) (.fork (leaf 43219853397) (leaf 440421933773))) (.fork (leaf 4489677) (.fork (leaf 66528440279127) (leaf 472101184289)))) (.fork (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 38118957065) (leaf 4473219))) (.fork (leaf 34636831121435) (.fork (leaf 4538825) (leaf 120409073868827))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56728311) (.fork (leaf 46732801187861) (leaf 4399639))) (.fork (leaf 125909316427875) (.fork (leaf 54860307) (leaf 95119231787051)))) (.fork (.fork (leaf 58384713) (.fork (leaf 139105066770555) (leaf 124807926014083))) (.fork (leaf 85222285795459) (.fork (leaf 452503003883) (leaf 911196409186092210184163819568))))) :=
  ⟨⟨⟨(monoC true 22 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 35 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 467537224469) (.fork (leaf 1163737994057491022557568614486) (leaf 460020114175))) (.fork (leaf 673) (.fork (leaf 54139323) (leaf 89618989211651)))) (.fork (.fork (leaf 4506029) (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579))) (.fork (leaf 25840603766799) (.fork (leaf 1084509830362490931464203583542) (leaf 42817151055))))) :=
  ⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 8 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53598585) (.fork (leaf 1138971334737397541162416439372) (leaf 106113677910161))) (.fork (leaf 470893077275) (.fork (leaf 132503030833321) (leaf 107213323526147)))) (.fork (.fork (leaf 102815008776219) (.fork (leaf 141304358510783) (leaf 4563499))) (.fork (.fork (leaf 54696447) (leaf 132505178579145)) (.fork (leaf 4489723) (leaf 4374829))))) :=
  ⟨⟨⟨(monoC true 5 4 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 26 52 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 119311307448517) (.fork (leaf 51809779796) (leaf 4588005))) (.fork (leaf 55450203) (.fork (leaf 42145980485) (leaf 435992208065)))) (.fork (.fork (leaf 114912723574861) (.fork (leaf 57285435) (leaf 4407727))) (.fork (leaf 141304224686273) (.fork (leaf 62125695672337) (leaf 4456857))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 15 7 (by decide)),⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 3 7 3 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56367819) (.fork (leaf 106115691307167) (leaf 124801751244899))) (.fork (leaf 54352341) (.fork (leaf 4587983) (leaf 62127843418129)))) (.fork (.fork (leaf 1242968575382764907675556429942) (.fork (leaf 476933612333) (leaf 15976165094388424707))) (.fork (leaf 106115288719541) (.fork (leaf 43756789853) (leaf 4407775))))) :=
  ⟨⟨⟨(monoC true 20 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 9 6 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),⟨(incC true 30 61 11 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 94018647187587) (.fork (leaf 4571523) (leaf 52228882915343))) (.fork (leaf 4538779) (.fork (leaf 48453926946) (leaf 129207851573347)))) (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 4374827) (leaf 58384741))) (.fork (leaf 4571561) (.fork (leaf 139105067229307) (leaf 49796268086))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(endC h 49 true (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538769) (.fork (leaf 55220799) (leaf 40132468775))) (.fork (leaf 138003407790235) (.fork (leaf 112706183635021) (leaf 136905372803241)))) (.fork (.fork (leaf 136901614280873) (.fork (leaf 871577491081897872010833952800) (leaf 44964896879))) (.fork (leaf 4588021) (.fork (leaf 4440533) (leaf 55614063))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),⟨(monoC true 14 4 (by decide)),(carry (bothC h 18 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42682916941) (.fork (leaf 53565813) (leaf 57465681))) (.fork (leaf 132503030849709) (.fork (leaf 67626206978075) (leaf 107211712913411)))) (.fork (.fork (leaf 703197093815532109814848192524) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (leaf 130307497500845) (.fork (leaf 56548065) (leaf 4374801))))) :=
  ⟨⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),⟨(monoC true 5 2 (by decide)),(monoC true 26 9 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4276601) (.fork (leaf 72022507954179) (leaf 1252872095844639916863203786938))) (.fork (leaf 4243837) (.fork (leaf 51407077454) (leaf 453979579121)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 623) (leaf 53205321))) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 15 31 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 3 2 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115691372719) (.fork (leaf 42686259806) (leaf 444985893593))) (.fork (leaf 100617059377319) (.fork (leaf 58203051) (leaf 457201197817)))) (.fork (.fork (leaf 4522423) (.fork (leaf 647) (leaf 55528894341157))) (.fork (leaf 4587981) (.fork (leaf 106113677861009) (leaf 57662313))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(incC true 9 19 4 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),⟨(monoC true 30 10 (by decide)),(incC true 17 35 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 575) (.fork (leaf 4530727) (leaf 140203907735727))) (.fork (leaf 4440475) (.fork (leaf 464852542219) (leaf 48051224604)))) (.fork (.fork (leaf 127008828317795) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 58384725)) (.fork (leaf 4555179) (leaf 140204578660475))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),⟨(incC true 22 44 9 (by decide +kernel)),(carry (missingC h 13 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 95115071037453) (.fork (leaf 117111747322053) (leaf 50601672770))) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 53332689936415) (leaf 4972718)))) (.fork (.fork (leaf 53008689) (.fork (leaf 911196409186092210184164016208) (leaf 57105189))) (.fork (leaf 4407767) (.fork (leaf 68727060930605) (leaf 15940171481205268579))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (dblC h 22 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 2 1 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56187573) (.fork (leaf 138001260109979) (leaf 4325729))) (.fork (leaf 45636067449) (.fork (leaf 443643552467) (leaf 1143928535577249675705230868558)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 58022805) (leaf 53823291506))) (.fork (leaf 641) (.fork (leaf 128106594902153) (leaf 69827109511271))))) :=
  ⟨⟨⟨(monoC true 19 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),⟨(monoC true 29 10 (by decide)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588017) (.fork (leaf 57613155) (leaf 132503030833297))) (.fork (leaf 4456905) (.fork (leaf 120406926319643) (leaf 464449839883)))) (.fork (.fork (leaf 129207986053219) (.fork (leaf 448207512287) (leaf 137997098901619))) (.fork (leaf 4588027) (.fork (leaf 52212482138) (leaf 95117218521101))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 437334549187) (leaf 68727597867061))) (.fork (leaf 69826572574823) (.fork (leaf 16516663028424859803) (leaf 124801482776611)))) (.fork (.fork (leaf 132505178595533) (.fork (leaf 58399683) (leaf 747768376060085868192602570766))) (.fork (leaf 132506789388457) (.fork (leaf 655) (leaf 112711552868493))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53959077) (.fork (leaf 473577759523) (leaf 583))) (.fork (leaf 101716972740661) (.fork (leaf 56908557) (leaf 4424129)))) (.fork (.fork (leaf 48856629288) (.fork (leaf 133605897822307) (leaf 55073325))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 4497955) (leaf 4424105))))) :=
  ⟨⟨⟨(monoC true 7 4 (by decide)),⟨(incC true 28 56 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384761) (.fork (leaf 4555177) (leaf 140204713140347))) (.fork (leaf 4243835) (.fork (leaf 4555201) (leaf 4506001)))) (.fork (.fork (leaf 101716973494325) (.fork (leaf 593) (leaf 138003407855771))) (.fork (leaf 105015105871919) (.fork (leaf 4432411) (leaf 16079778123998781467))))) :=
  ⟨⟨⟨(endC h 59 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 101716973658265) (.fork (leaf 665) (leaf 473846227747))) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 69827243729007) (leaf 66527500755017)))) (.fork (.fork (leaf 52883652708) (.fork (leaf 455456154355) (leaf 437603017411))) (.fork (leaf 68727329169461) (.fork (leaf 57449295) (leaf 106114751783085))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),⟨(incC true 16 32 5 (by decide +kernel)),(incC true 4 8 4 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 80823433846787) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767))) (.fork (leaf 132507057627309) (.fork (leaf 56531679) (leaf 54532587)))) (.fork (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 72019286728707) (leaf 103915460059181))) (.fork (.fork (leaf 138004481663099) (leaf 134705007239381)) (.fork (leaf 940910596906454227163330347068) (leaf 55401045))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),⟨(monoC true 21 7 (by decide)),(monoC true 10 6 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 24740152582149) (.fork (leaf 615) (leaf 4309361))) (.fork (leaf 68726792233005) (.fork (leaf 16516627844052246619) (leaf 139100905971885)))) (.fork (.fork (leaf 124801482793059) (.fork (leaf 5014110) (leaf 54303183))) (.fork (leaf 4407759) (.fork (leaf 53331750395977) (leaf 99517413531813))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58186665) (.fork (leaf 141304358985975) (leaf 4325759))) (.fork (leaf 54494462076) (.fork (leaf 4407703) (leaf 457066963705)))) (.fork (.fork (leaf 4456887) (.fork (leaf 645) (leaf 53778831))) (.fork (leaf 4506061) (.fork (leaf 138005018599603) (leaf 57645927))))) :=
  ⟨⟨⟨(monoC true 30 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68725718556749) (.fork (leaf 569) (leaf 99509627953173))) (.fork (leaf 4587977) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107)))) (.fork (.fork (leaf 54876693) (.fork (leaf 132505178546321) (leaf 137997233119347))) (.fork (leaf 140204578857083) (.fork (leaf 124808194449539) (leaf 134705812644067))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 12 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 98416693764227) (.fork (leaf 55253571) (leaf 53332690001951))) (.fork (leaf 40669405231) (.fork (leaf 52822711) (leaf 911196408632676376074215096368)))) (.fork (.fork (leaf 57088803) (.fork (leaf 105015105675311) (leaf 66526426865737))) (.fork (.fork (leaf 67627146567723) (leaf 16408510665058967587)) (.fork (leaf 56171187) (leaf 138001394393243))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 24 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 45501833335) (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166))) (.fork (leaf 53331750412361) (.fork (leaf 58006419) (leaf 4555181)))) (.fork (.fork (leaf 43432789811215) (.fork (leaf 1084509830362490931464203714614) (leaf 53332690018385))) (.fork (leaf 639) (.fork (leaf 1138976170883411369896697167948) (leaf 4530727))))) :=
  ⟨⟨⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),⟨(incC true 8 16 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel)),⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106114751766673) (.fork (leaf 53332555767885) (leaf 955748349207967563039883952259))) (.fork (leaf 16480616639220310139) (.fork (leaf 120407194820635) (leaf 46843117578)))) (.fork (.fork (leaf 448073278175) (.fork (leaf 114912724066449) (leaf 4407719))) (.fork (leaf 4522491) (.fork (leaf 51944013910) (leaf 454248047345))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 11 22 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(incC true 15 31 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 629) (.fork (leaf 138004616012003) (leaf 4473241))) (.fork (leaf 461765157637) (.fork (leaf 140200686117039) (leaf 124802288115811)))) (.fork (.fork (leaf 985462536780692576485103419406) (.fork (leaf 445254361817) (leaf 114912858317001))) (.fork (leaf 62128917192777) (.fork (leaf 58383297) (leaf 105015105904687))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 20 41 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel)),⟨(incC true 9 19 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85214231765019) (.fork (leaf 15971660945005240323) (leaf 55958169))) (.fork (leaf 101717107974313) (.fork (leaf 653) (leaf 53942691)))) (.fork (.fork (leaf 134705544077493) (.fork (leaf 103915996995637) (leaf 4596271))) (.fork (.fork (leaf 52231030431771) (leaf 4571547)) (.fork (leaf 56892171) (leaf 42336097181701))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(monoC true 18 5 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 137996964552795))) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1054795642494563965795006758954) (leaf 139105067163771)))) (.fork (.fork (leaf 95115071070253) (.fork (leaf 4596271) (leaf 61029942616163))) (.fork (leaf 4571537) (.fork (leaf 103915996749877) (leaf 599))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 96218475782191) (leaf 4210991))) (.fork (leaf 85218258313243) (.fork (leaf 132506789159081) (leaf 56138415)))) (.fork (.fork (leaf 871577492225609516479488393296) (.fork (leaf 671) (leaf 54122937))) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 53331750412365) (leaf 473980461859))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440493) (.fork (leaf 118209782210711) (leaf 455590388467))) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 5218380) (leaf 53582199)))) (.fork (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 106113677910169) (leaf 470758843163))) (.fork (leaf 106114751766697) (.fork (leaf 67626341195803) (leaf 89620063739907))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69826438291503) (.fork (leaf 16476099295160590435) (leaf 139104127393965))) (.fork (leaf 87421577486363) (.fork (leaf 463241732871) (leaf 125909315919971)))) (.fork (.fork (leaf 54680061) (.fork (leaf 4301323) (leaf 141303956300009))) (.fork (leaf 58384669) (.fork (leaf 4407803) (leaf 4268551))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel)),⟨(incC true 21 42 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 11 4 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 13 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 1178595087991454503742496538716))) (.fork (leaf 435857973953) (.fork (leaf 4391281) (leaf 122606218076311)))) (.fork (.fork (leaf 57269049) (.fork (leaf 1064700371882249584611865968782) (leaf 141304224751809))) (.fork (leaf 119311441764553) (.fork (leaf 812149115899509319876720771140) (leaf 4506089))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 15 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 3 7 2 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 25 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56351433) (.fork (leaf 106115691372703) (leaf 5218911))) (.fork (leaf 113811198828687) (.fork (leaf 54335955) (leaf 4506063)))) (.fork (.fork (leaf 62128917192781) (.fork (leaf 476799378221) (leaf 96218744414255))) (.fork (leaf 141304358985919) (.fork (leaf 55827081) (leaf 43488321625))))) :=
  ⟨⟨⟨(monoC true 20 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel)),⟨(monoC true 9 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel)),⟨(incC true 30 61 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel)),⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85221614641283) (.fork (leaf 440690401997) (leaf 472369652513))) (.fork (leaf 38655893521) (.fork (leaf 4538755) (leaf 132507191861423)))) (.fork (.fork (leaf 4489627) (.fork (leaf 127008828055651) (leaf 140204578398331))) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 125907840344261) (leaf 117110136316053))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel)),⟨(incC true 6 13 5 (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452771472107) (.fork (leaf 69825498701855) (leaf 139103053717709))) (.fork (leaf 4227441) (.fork (leaf 467805692693) (leaf 66526963769417)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 26941189365777) (leaf 62129722466349))) (.fork (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208)) (.fork (leaf 460288582399) (leaf 138001260044443))))) :=
  ⟨⟨⟨(incC true 14 28 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 19 38 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 681) (.fork (leaf 96217938927759) (leaf 62128917192783))) (.fork (leaf 124805778268291) (.fork (leaf 4235779) (leaf 55777923)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 4424141) (leaf 138005152948451))) (.fork (leaf 40133315338245) (.fork (leaf 68725987057741) (leaf 4555265))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440451) (.fork (leaf 4473289) (leaf 102814740209691))) (.fork (leaf 56711925) (.fork (leaf 47245819920) (leaf 133606032564323)))) (.fork (.fork (leaf 132505178579089) (.fork (leaf 137997098901611) (leaf 141303956185305))) (.fork (leaf 141304224768245) (.fork (leaf 1158778375661147563935220793428) (leaf 66528037642343))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 22 7 (by decide)),⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42414448713) (.fork (leaf 110512261177481) (leaf 53401953))) (.fork (leaf 130305886822477) (.fork (leaf 66528306044981) (leaf 62129856897103)))) (.fork (.fork (leaf 16512158879041675419) (.fork (leaf 138004481728683) (leaf 56498907))) (.fork (leaf 140200551833775) (.fork (leaf 124802288148579) (leaf 133))))) :=
  ⟨⟨⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 131405532487823) (.fork (leaf 54483429) (leaf 114912858316945))) (.fork (leaf 62128917192721) (.fork (leaf 4522487) (leaf 478410187567)))) (.fork (.fork (leaf 57730333745223) (.fork (leaf 55990941) (leaf 106115288703145))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 57826173)) (.fork (leaf 134702322573365) (leaf 134702322065461))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel)),⟨(monoC true 10 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel)),⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 466194883345) (.fork (leaf 4456897) (leaf 1193447346517305449837751713954))) (.fork (leaf 4424081) (.fork (leaf 451160662759) (leaf 139105066262651)))) (.fork (.fork (leaf 4456873) (.fork (leaf 58384765) (leaf 470624609051))) (.fork (leaf 97318524526737) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800))))) :=
  ⟨⟨⟨(incC true 23 47 8 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),⟨(endC h 61 true (by decide)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62129856700463) (.fork (leaf 139104127590573) (leaf 463107498759))) (.fork (leaf 4260217) (.fork (leaf 58384657) (leaf 72020360470531)))) (.fork (.fork (leaf 138004481400955) (.fork (leaf 4440549) (leaf 55417431))) (.fork (leaf 24740957921293) (.fork (leaf 4555189) (leaf 41743278143))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel)),⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53188935) (.fork (leaf 4334095) (leaf 57252663))) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 120406925860891) (leaf 16512123694669062235)))) (.fork (.fork (leaf 4456937) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))) (.fork (leaf 124801751228515) (.fork (leaf 5014111) (leaf 54319569))))) :=
  ⟨⟨⟨(monoC true 3 1 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456911) (.fork (leaf 62127843418185) (leaf 125906229502117))) (.fork (leaf 476665144109) (.fork (leaf 141304358985967) (leaf 54628696190)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 55810695) (leaf 4473271))) (.fork (.fork (leaf 53332555800609) (leaf 43354087511)) (.fork (leaf 1183547452611514839356069363806) (leaf 440556167885))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 30 61 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel)),⟨(monoC true 17 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 29140078338053) (.fork (leaf 4538829) (leaf 472235418401))) (.fork (leaf 4440499) (.fork (leaf 38521659407) (leaf 99513654517813)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4407707) (leaf 54893079))) (.fork (leaf 137997233119339) (.fork (leaf 58384719) (leaf 140204578791547))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),⟨(endC h 38 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124808731320451) (.fork (leaf 65428391780451) (leaf 50467438656))) (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 69825498701903)))) (.fork (.fork (leaf 4972590) (.fork (leaf 53328528793617) (leaf 911196409186092210184164016176))) (.fork (leaf 467671458581) (.fork (leaf 131404458745903) (leaf 62129722662957))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 14 28 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 24 49 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16404006515675783203) (.fork (leaf 48933703852041) (leaf 460154348287))) (.fork (leaf 138001528610971) (.fork (leaf 679) (leaf 54155709)))) (.fork (.fork (leaf 62127843434569) (.fork (leaf 4465183) (leaf 945862961526514563876414799934))) (.fork (leaf 66527500738633) (.fork (leaf 53689057392) (leaf 455858856691))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel)),⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43433863553039) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (leaf 1138976170883411369896697168012) (.fork (leaf 68725987057749) (leaf 16476112489837125755)))) (.fork (.fork (leaf 102814740275227) (.fork (leaf 56695539) (leaf 54712833))) (.fork (leaf 137997233135739) (.fork (leaf 4555259) (leaf 4391293))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 6 (by decide)),(monoC true 11 6 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 100615985504407) (.fork (leaf 4440541) (leaf 92919001391241))) (.fork (leaf 53385567) (.fork (leaf 138004750229731) (leaf 4522393)))) (.fork (.fork (leaf 124801482776643) (.fork (leaf 53331750363153) (leaf 478275953455))) (.fork (leaf 132506789388489) (.fork (leaf 55974555) (leaf 43891023967))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 4 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),⟨(monoC true 18 6 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 57809787) (leaf 39058595863))) (.fork (leaf 140203773255855) (.fork (leaf 466060649233) (leaf 1109252612881106658073752371264)))) (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (leaf 451026428647) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel)),⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel)),⟨(incC true 23 47 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 13 26 5 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407723) (.fork (leaf 139105067032699) (leaf 124807791796355))) (.fork (leaf 50064736314) (.fork (leaf 85222151577731) (leaf 55237185)))) (.fork (.fork (leaf 911196409186092210183895384112) (.fork (leaf 57072417) (leaf 66526963769429))) (.fork (leaf 136904835670185) (.fork (leaf 88520954912905) (leaf 56154801))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 45099130993) (.fork (leaf 57990033) (leaf 4522453))) (.fork (leaf 66528037642341) (.fork (leaf 53286355050) (leaf 55630449)))) (.fork (.fork (leaf 66524279136309) (.fork (leaf 1138976170440675999679115264076) (leaf 4489713))) (.fork (.fork (leaf 97318390276241) (leaf 1267728283084220674327277469824)) (.fork (leaf 119311307448473) (leaf 107212249784323))))) :=
  ⟨⟨⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),⟨(monoC true 29 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel)),⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 87421577420827) (.fork (leaf 46574649350) (leaf 447939044063))) (.fork (leaf 4325753) (.fork (leaf 4440571) (leaf 454113813233)))) (.fork (.fork (leaf 42334217674757) (.fork (leaf 130306155323469) (leaf 461630923525))) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 445120127705) (leaf 53331750395921))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel)),⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),⟨(incC true 9 19 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58219437) (.fork (leaf 105015105904783) (leaf 53332287348821))) (.fork (leaf 457335431929) (.fork (leaf 649) (leaf 85221748859011)))) (.fork (.fork (leaf 827006209981051255601953849414) (.fork (leaf 139104664461493) (leaf 577))) (.fork (leaf 4563499) (.fork (leaf 112706183602251) (leaf 4522395))))) :=
  ⟨⟨⟨(monoC true 30 11 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 17 35 8 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56875785) (.fork (leaf 46734412161093) (leaf 133606435217507))) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 55040553) (leaf 137996964618331)))) (.fork (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 58384737) (leaf 138005018534011))) (.fork (leaf 97318389293101) (.fork (leaf 125908377215173) (leaf 65427854876743))))) :=
  ⟨⟨⟨(monoC true 23 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel)),⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440501) (.fork (leaf 4260209) (leaf 62125695688749))) (.fork (leaf 1208304440598833875863278780520) (.fork (leaf 1010224360840251973481320742936) (leaf 26940249612297)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 69823216607263) (leaf 443777786579))) (.fork (.fork (leaf 66528440164409) (leaf 53331750412305)) (.fork (leaf 124806046703747) (leaf 58039191))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440525) (.fork (leaf 138005287166179) (leaf 57629541))) (.fork (leaf 99509896421429) (.fork (leaf 4465183) (leaf 18144022454287)))) (.fork (.fork (leaf 4506057) (.fork (leaf 120406926254107) (leaf 464584073995))) (.fork (leaf 47380054034) (.fork (leaf 125909316690019) (leaf 737863646672391243276268879882))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩,⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997098901595) (.fork (leaf 141304224768237) (leaf 1158785629363652716749034913876))) (.fork (leaf 62129454243913) (.fork (leaf 633) (leaf 110512261243017)))) (.fork (.fork (leaf 437468783299) (.fork (leaf 112713163448397) (leaf 66528305913909))) (.fork (leaf 57432909) (.fork (leaf 99517815234611) (leaf 119311441666201))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 4 8 3 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 26 7 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51129505521691) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071))) (.fork (leaf 16408563441617887363) (.fork (leaf 132507057823917) (leaf 56515293)))) (.fork (.fork (leaf 4407695) (.fork (leaf 54499815) (leaf 7129))) (.fork (leaf 105015105872015) (.fork (leaf 106115288703129) (leaf 871577492225609516479219892256))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel)),⟨(monoC true 10 4 (by decide)),(limitC h true)⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 33538661785629) (.fork (leaf 53975463) (leaf 473711993635))) (.fork (leaf 103916265447477) (.fork (leaf 138003542139035) (leaf 56924943)))) (.fork (.fork (leaf 4489665) (.fork (leaf 49259331630) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4473257) (leaf 58384767))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),⟨(monoC true 7 5 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4522433) (leaf 4440547))) (.fork (leaf 4489617) (.fork (leaf 39729766433) (leaf 138003676356763)))) (.fork (.fork (leaf 466329117457) (.fork (leaf 85214231748627) (leaf 16084282273381965851))) (.fork (leaf 128108474212521) (.fork (leaf 56007327) (leaf 871577492225609516479488327712))))) (.fork (.fork (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 57842559))) (.fork (leaf 130303738880045) (.fork (leaf 141304224768221) (leaf 52615184480)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 55597677) (leaf 1228109365533442170262822191216))) (.fork (leaf 97318524526761) (.fork (leaf 69826572574799) (leaf 16404059292234702979)))))) (.fork (.fork (.fork (.fork (leaf 140200551768223) (.fork (leaf 54516201) (leaf 132505178595529))) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 72018749857795) (leaf 138005018271867)))) (.fork (.fork (leaf 130303738617901) (.fork (leaf 125908377247941) (leaf 65427854876711))) (.fork (leaf 51004375112) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687))))) (.fork (.fork (.fork (leaf 434381398715) (.fork (leaf 4292977) (leaf 1064700371882249584611865772078))) (.fork (leaf 141304358904001) (.fork (leaf 87421576536091) (leaf 59930162339885)))) (.fork (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 113811198713999))) (.fork (leaf 124806583574659) (.fork (leaf 135804115935383) (leaf 55794309))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407735) (.fork (leaf 43219853397) (leaf 440421933773))) (.fork (leaf 4489677) (.fork (leaf 66528440279127) (leaf 472101184289)))) (.fork (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 38118957065) (leaf 4473219))) (.fork (leaf 34636831121435) (.fork (leaf 4538825) (leaf 120409073868827))))) (.fork (.fork (.fork (leaf 56728311) (.fork (leaf 46732801187861) (leaf 4399639))) (.fork (leaf 125909316427875) (.fork (leaf 54860307) (leaf 95119231787051)))) (.fork (.fork (leaf 58384713) (.fork (leaf 139105066770555) (leaf 124807926014083))) (.fork (leaf 85222285795459) (.fork (leaf 452503003883) (leaf 911196409186092210184163819568)))))) (.fork (.fork (.fork (.fork (leaf 467537224469) (.fork (leaf 1163737994057491022557568614486) (leaf 460020114175))) (.fork (leaf 673) (.fork (leaf 54139323) (leaf 89618989211651)))) (.fork (.fork (leaf 4506029) (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579))) (.fork (leaf 25840603766799) (.fork (leaf 1084509830362490931464203583542) (leaf 42817151055))))) (.fork (.fork (.fork (leaf 53598585) (.fork (leaf 1138971334737397541162416439372) (leaf 106113677910161))) (.fork (leaf 470893077275) (.fork (leaf 132503030833321) (leaf 107213323526147)))) (.fork (.fork (leaf 102815008776219) (.fork (leaf 141304358510783) (leaf 4563499))) (.fork (.fork (leaf 54696447) (leaf 132505178579145)) (.fork (leaf 4489723) (leaf 4374829)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311307448517) (.fork (leaf 51809779796) (leaf 4588005))) (.fork (leaf 55450203) (.fork (leaf 42145980485) (leaf 435992208065)))) (.fork (.fork (leaf 114912723574861) (.fork (leaf 57285435) (leaf 4407727))) (.fork (leaf 141304224686273) (.fork (leaf 62125695672337) (leaf 4456857))))) (.fork (.fork (.fork (leaf 56367819) (.fork (leaf 106115691307167) (leaf 124801751244899))) (.fork (leaf 54352341) (.fork (leaf 4587983) (leaf 62127843418129)))) (.fork (.fork (leaf 1242968575382764907675556429942) (.fork (leaf 476933612333) (leaf 15976165094388424707))) (.fork (leaf 106115288719541) (.fork (leaf 43756789853) (leaf 4407775)))))) (.fork (.fork (.fork (.fork (leaf 94018647187587) (.fork (leaf 4571523) (leaf 52228882915343))) (.fork (leaf 4538779) (.fork (leaf 48453926946) (leaf 129207851573347)))) (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 4374827) (leaf 58384741))) (.fork (leaf 4571561) (.fork (leaf 139105067229307) (leaf 49796268086))))) (.fork (.fork (.fork (leaf 4538769) (.fork (leaf 55220799) (leaf 40132468775))) (.fork (leaf 138003407790235) (.fork (leaf 112706183635021) (leaf 136905372803241)))) (.fork (.fork (leaf 136901614280873) (.fork (leaf 871577491081897872010833952800) (leaf 44964896879))) (.fork (leaf 4588021) (.fork (leaf 4440533) (leaf 55614063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42682916941) (.fork (leaf 53565813) (leaf 57465681))) (.fork (leaf 132503030849709) (.fork (leaf 67626206978075) (leaf 107211712913411)))) (.fork (.fork (leaf 703197093815532109814848192524) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (leaf 130307497500845) (.fork (leaf 56548065) (leaf 4374801))))) (.fork (.fork (.fork (leaf 4276601) (.fork (leaf 72022507954179) (leaf 1252872095844639916863203786938))) (.fork (leaf 4243837) (.fork (leaf 51407077454) (leaf 453979579121)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 623) (leaf 53205321))) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413)))))) (.fork (.fork (.fork (.fork (leaf 106115691372719) (.fork (leaf 42686259806) (leaf 444985893593))) (.fork (leaf 100617059377319) (.fork (leaf 58203051) (leaf 457201197817)))) (.fork (.fork (leaf 4522423) (.fork (leaf 647) (leaf 55528894341157))) (.fork (leaf 4587981) (.fork (leaf 106113677861009) (leaf 57662313))))) (.fork (.fork (.fork (leaf 575) (.fork (leaf 4530727) (leaf 140203907735727))) (.fork (leaf 4440475) (.fork (leaf 464852542219) (leaf 48051224604)))) (.fork (.fork (leaf 127008828317795) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 58384725)) (.fork (leaf 4555179) (leaf 140204578660475))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95115071037453) (.fork (leaf 117111747322053) (leaf 50601672770))) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 53332689936415) (leaf 4972718)))) (.fork (.fork (leaf 53008689) (.fork (leaf 911196409186092210184164016208) (leaf 57105189))) (.fork (leaf 4407767) (.fork (leaf 68727060930605) (leaf 15940171481205268579))))) (.fork (.fork (.fork (leaf 56187573) (.fork (leaf 138001260109979) (leaf 4325729))) (.fork (leaf 45636067449) (.fork (leaf 443643552467) (leaf 1143928535577249675705230868558)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 58022805) (leaf 53823291506))) (.fork (leaf 641) (.fork (leaf 128106594902153) (leaf 69827109511271)))))) (.fork (.fork (.fork (.fork (leaf 4588017) (.fork (leaf 57613155) (leaf 132503030833297))) (.fork (leaf 4456905) (.fork (leaf 120406926319643) (leaf 464449839883)))) (.fork (.fork (leaf 129207986053219) (.fork (leaf 448207512287) (leaf 137997098901619))) (.fork (leaf 4588027) (.fork (leaf 52212482138) (leaf 95117218521101))))) (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 437334549187) (leaf 68727597867061))) (.fork (leaf 69826572574823) (.fork (leaf 16516663028424859803) (leaf 124801482776611)))) (.fork (.fork (leaf 132505178595533) (.fork (leaf 58399683) (leaf 747768376060085868192602570766))) (.fork (leaf 132506789388457) (.fork (leaf 655) (leaf 112711552868493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53959077) (.fork (leaf 473577759523) (leaf 583))) (.fork (leaf 101716972740661) (.fork (leaf 56908557) (leaf 4424129)))) (.fork (.fork (leaf 48856629288) (.fork (leaf 133605897822307) (leaf 55073325))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 4497955) (leaf 4424105))))) (.fork (.fork (.fork (leaf 58384761) (.fork (leaf 4555177) (leaf 140204713140347))) (.fork (leaf 4243835) (.fork (leaf 4555201) (leaf 4506001)))) (.fork (.fork (leaf 101716973494325) (.fork (leaf 593) (leaf 138003407855771))) (.fork (leaf 105015105871919) (.fork (leaf 4432411) (leaf 16079778123998781467)))))) (.fork (.fork (.fork (.fork (leaf 101716973658265) (.fork (leaf 665) (leaf 473846227747))) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 69827243729007) (leaf 66527500755017)))) (.fork (.fork (leaf 52883652708) (.fork (leaf 455456154355) (leaf 437603017411))) (.fork (leaf 68727329169461) (.fork (leaf 57449295) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 80823433846787) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767))) (.fork (leaf 132507057627309) (.fork (leaf 56531679) (leaf 54532587)))) (.fork (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 72019286728707) (leaf 103915460059181))) (.fork (.fork (leaf 138004481663099) (leaf 134705007239381)) (.fork (leaf 940910596906454227163330347068) (leaf 55401045)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24740152582149) (.fork (leaf 615) (leaf 4309361))) (.fork (leaf 68726792233005) (.fork (leaf 16516627844052246619) (leaf 139100905971885)))) (.fork (.fork (leaf 124801482793059) (.fork (leaf 5014110) (leaf 54303183))) (.fork (leaf 4407759) (.fork (leaf 53331750395977) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 58186665) (.fork (leaf 141304358985975) (leaf 4325759))) (.fork (leaf 54494462076) (.fork (leaf 4407703) (leaf 457066963705)))) (.fork (.fork (leaf 4456887) (.fork (leaf 645) (leaf 53778831))) (.fork (leaf 4506061) (.fork (leaf 138005018599603) (leaf 57645927)))))) (.fork (.fork (.fork (.fork (leaf 68725718556749) (.fork (leaf 569) (leaf 99509627953173))) (.fork (leaf 4587977) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107)))) (.fork (.fork (leaf 54876693) (.fork (leaf 132505178546321) (leaf 137997233119347))) (.fork (leaf 140204578857083) (.fork (leaf 124808194449539) (leaf 134705812644067))))) (.fork (.fork (.fork (leaf 98416693764227) (.fork (leaf 55253571) (leaf 53332690001951))) (.fork (leaf 40669405231) (.fork (leaf 52822711) (leaf 911196408632676376074215096368)))) (.fork (.fork (leaf 57088803) (.fork (leaf 105015105675311) (leaf 66526426865737))) (.fork (.fork (leaf 67627146567723) (leaf 16408510665058967587)) (.fork (leaf 56171187) (leaf 138001394393243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 45501833335) (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166))) (.fork (leaf 53331750412361) (.fork (leaf 58006419) (leaf 4555181)))) (.fork (.fork (leaf 43432789811215) (.fork (leaf 1084509830362490931464203714614) (leaf 53332690018385))) (.fork (leaf 639) (.fork (leaf 1138976170883411369896697167948) (leaf 4530727))))) (.fork (.fork (.fork (leaf 106114751766673) (.fork (leaf 53332555767885) (leaf 955748349207967563039883952259))) (.fork (leaf 16480616639220310139) (.fork (leaf 120407194820635) (leaf 46843117578)))) (.fork (.fork (leaf 448073278175) (.fork (leaf 114912724066449) (leaf 4407719))) (.fork (leaf 4522491) (.fork (leaf 51944013910) (leaf 454248047345)))))) (.fork (.fork (.fork (.fork (leaf 629) (.fork (leaf 138004616012003) (leaf 4473241))) (.fork (leaf 461765157637) (.fork (leaf 140200686117039) (leaf 124802288115811)))) (.fork (.fork (leaf 985462536780692576485103419406) (.fork (leaf 445254361817) (leaf 114912858317001))) (.fork (leaf 62128917192777) (.fork (leaf 58383297) (leaf 105015105904687))))) (.fork (.fork (.fork (leaf 85214231765019) (.fork (leaf 15971660945005240323) (leaf 55958169))) (.fork (leaf 101717107974313) (.fork (leaf 653) (leaf 53942691)))) (.fork (.fork (leaf 134705544077493) (.fork (leaf 103915996995637) (leaf 4596271))) (.fork (.fork (leaf 52231030431771) (leaf 4571547)) (.fork (leaf 56892171) (leaf 42336097181701)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 137996964552795))) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1054795642494563965795006758954) (leaf 139105067163771)))) (.fork (.fork (leaf 95115071070253) (.fork (leaf 4596271) (leaf 61029942616163))) (.fork (leaf 4571537) (.fork (leaf 103915996749877) (leaf 599))))) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 96218475782191) (leaf 4210991))) (.fork (leaf 85218258313243) (.fork (leaf 132506789159081) (leaf 56138415)))) (.fork (.fork (leaf 871577492225609516479488393296) (.fork (leaf 671) (leaf 54122937))) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 53331750412365) (leaf 473980461859)))))) (.fork (.fork (.fork (.fork (leaf 4440493) (.fork (leaf 118209782210711) (leaf 455590388467))) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 5218380) (leaf 53582199)))) (.fork (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 106113677910169) (leaf 470758843163))) (.fork (leaf 106114751766697) (.fork (leaf 67626341195803) (leaf 89620063739907))))) (.fork (.fork (.fork (leaf 69826438291503) (.fork (leaf 16476099295160590435) (leaf 139104127393965))) (.fork (leaf 87421577486363) (.fork (leaf 463241732871) (leaf 125909315919971)))) (.fork (.fork (leaf 54680061) (.fork (leaf 4301323) (leaf 141303956300009))) (.fork (leaf 58384669) (.fork (leaf 4407803) (leaf 4268551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 1178595087991454503742496538716))) (.fork (leaf 435857973953) (.fork (leaf 4391281) (leaf 122606218076311)))) (.fork (.fork (leaf 57269049) (.fork (leaf 1064700371882249584611865968782) (leaf 141304224751809))) (.fork (leaf 119311441764553) (.fork (leaf 812149115899509319876720771140) (leaf 4506089))))) (.fork (.fork (.fork (leaf 56351433) (.fork (leaf 106115691372703) (leaf 5218911))) (.fork (leaf 113811198828687) (.fork (leaf 54335955) (leaf 4506063)))) (.fork (.fork (leaf 62128917192781) (.fork (leaf 476799378221) (leaf 96218744414255))) (.fork (leaf 141304358985919) (.fork (leaf 55827081) (leaf 43488321625)))))) (.fork (.fork (.fork (.fork (leaf 85221614641283) (.fork (leaf 440690401997) (leaf 472369652513))) (.fork (leaf 38655893521) (.fork (leaf 4538755) (leaf 132507191861423)))) (.fork (.fork (leaf 4489627) (.fork (leaf 127008828055651) (leaf 140204578398331))) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 125907840344261) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 452771472107) (.fork (leaf 69825498701855) (leaf 139103053717709))) (.fork (leaf 4227441) (.fork (leaf 467805692693) (leaf 66526963769417)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 26941189365777) (leaf 62129722466349))) (.fork (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208)) (.fork (leaf 460288582399) (leaf 138001260044443)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 681) (.fork (leaf 96217938927759) (leaf 62128917192783))) (.fork (leaf 124805778268291) (.fork (leaf 4235779) (leaf 55777923)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 4424141) (leaf 138005152948451))) (.fork (leaf 40133315338245) (.fork (leaf 68725987057741) (leaf 4555265))))) (.fork (.fork (.fork (leaf 4440451) (.fork (leaf 4473289) (leaf 102814740209691))) (.fork (leaf 56711925) (.fork (leaf 47245819920) (leaf 133606032564323)))) (.fork (.fork (leaf 132505178579089) (.fork (leaf 137997098901611) (leaf 141303956185305))) (.fork (leaf 141304224768245) (.fork (leaf 1158778375661147563935220793428) (leaf 66528037642343)))))) (.fork (.fork (.fork (.fork (leaf 42414448713) (.fork (leaf 110512261177481) (leaf 53401953))) (.fork (leaf 130305886822477) (.fork (leaf 66528306044981) (leaf 62129856897103)))) (.fork (.fork (leaf 16512158879041675419) (.fork (leaf 138004481728683) (leaf 56498907))) (.fork (leaf 140200551833775) (.fork (leaf 124802288148579) (leaf 133))))) (.fork (.fork (.fork (leaf 131405532487823) (.fork (leaf 54483429) (leaf 114912858316945))) (.fork (leaf 62128917192721) (.fork (leaf 4522487) (leaf 478410187567)))) (.fork (.fork (leaf 57730333745223) (.fork (leaf 55990941) (leaf 106115288703145))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 57826173)) (.fork (leaf 134702322573365) (leaf 134702322065461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 466194883345) (.fork (leaf 4456897) (leaf 1193447346517305449837751713954))) (.fork (leaf 4424081) (.fork (leaf 451160662759) (leaf 139105066262651)))) (.fork (.fork (leaf 4456873) (.fork (leaf 58384765) (leaf 470624609051))) (.fork (leaf 97318524526737) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800))))) (.fork (.fork (.fork (leaf 62129856700463) (.fork (leaf 139104127590573) (leaf 463107498759))) (.fork (leaf 4260217) (.fork (leaf 58384657) (leaf 72020360470531)))) (.fork (.fork (leaf 138004481400955) (.fork (leaf 4440549) (leaf 55417431))) (.fork (leaf 24740957921293) (.fork (leaf 4555189) (leaf 41743278143)))))) (.fork (.fork (.fork (.fork (leaf 53188935) (.fork (leaf 4334095) (leaf 57252663))) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 120406925860891) (leaf 16512123694669062235)))) (.fork (.fork (leaf 4456937) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))) (.fork (leaf 124801751228515) (.fork (leaf 5014111) (leaf 54319569))))) (.fork (.fork (.fork (leaf 4456911) (.fork (leaf 62127843418185) (leaf 125906229502117))) (.fork (leaf 476665144109) (.fork (leaf 141304358985967) (leaf 54628696190)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 55810695) (leaf 4473271))) (.fork (.fork (leaf 53332555800609) (leaf 43354087511)) (.fork (leaf 1183547452611514839356069363806) (leaf 440556167885))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29140078338053) (.fork (leaf 4538829) (leaf 472235418401))) (.fork (leaf 4440499) (.fork (leaf 38521659407) (leaf 99513654517813)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4407707) (leaf 54893079))) (.fork (leaf 137997233119339) (.fork (leaf 58384719) (leaf 140204578791547))))) (.fork (.fork (.fork (leaf 124808731320451) (.fork (leaf 65428391780451) (leaf 50467438656))) (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 69825498701903)))) (.fork (.fork (leaf 4972590) (.fork (leaf 53328528793617) (leaf 911196409186092210184164016176))) (.fork (leaf 467671458581) (.fork (leaf 131404458745903) (leaf 62129722662957)))))) (.fork (.fork (.fork (.fork (leaf 16404006515675783203) (.fork (leaf 48933703852041) (leaf 460154348287))) (.fork (leaf 138001528610971) (.fork (leaf 679) (leaf 54155709)))) (.fork (.fork (leaf 62127843434569) (.fork (leaf 4465183) (leaf 945862961526514563876414799934))) (.fork (leaf 66527500738633) (.fork (leaf 53689057392) (leaf 455858856691))))) (.fork (.fork (.fork (leaf 43433863553039) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (leaf 1138976170883411369896697168012) (.fork (leaf 68725987057749) (leaf 16476112489837125755)))) (.fork (.fork (leaf 102814740275227) (.fork (leaf 56695539) (leaf 54712833))) (.fork (leaf 137997233135739) (.fork (leaf 4555259) (leaf 4391293))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100615985504407) (.fork (leaf 4440541) (leaf 92919001391241))) (.fork (leaf 53385567) (.fork (leaf 138004750229731) (leaf 4522393)))) (.fork (.fork (leaf 124801482776643) (.fork (leaf 53331750363153) (leaf 478275953455))) (.fork (leaf 132506789388489) (.fork (leaf 55974555) (leaf 43891023967))))) (.fork (.fork (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 57809787) (leaf 39058595863))) (.fork (leaf 140203773255855) (.fork (leaf 466060649233) (leaf 1109252612881106658073752371264)))) (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (leaf 451026428647) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)))))) (.fork (.fork (.fork (.fork (leaf 4407723) (.fork (leaf 139105067032699) (leaf 124807791796355))) (.fork (leaf 50064736314) (.fork (leaf 85222151577731) (leaf 55237185)))) (.fork (.fork (leaf 911196409186092210183895384112) (.fork (leaf 57072417) (leaf 66526963769429))) (.fork (leaf 136904835670185) (.fork (leaf 88520954912905) (leaf 56154801))))) (.fork (.fork (.fork (leaf 45099130993) (.fork (leaf 57990033) (leaf 4522453))) (.fork (leaf 66528037642341) (.fork (leaf 53286355050) (leaf 55630449)))) (.fork (.fork (leaf 66524279136309) (.fork (leaf 1138976170440675999679115264076) (leaf 4489713))) (.fork (.fork (leaf 97318390276241) (leaf 1267728283084220674327277469824)) (.fork (leaf 119311307448473) (leaf 107212249784323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421577420827) (.fork (leaf 46574649350) (leaf 447939044063))) (.fork (leaf 4325753) (.fork (leaf 4440571) (leaf 454113813233)))) (.fork (.fork (leaf 42334217674757) (.fork (leaf 130306155323469) (leaf 461630923525))) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 445120127705) (leaf 53331750395921))))) (.fork (.fork (.fork (leaf 58219437) (.fork (leaf 105015105904783) (leaf 53332287348821))) (.fork (leaf 457335431929) (.fork (leaf 649) (leaf 85221748859011)))) (.fork (.fork (leaf 827006209981051255601953849414) (.fork (leaf 139104664461493) (leaf 577))) (.fork (leaf 4563499) (.fork (leaf 112706183602251) (leaf 4522395)))))) (.fork (.fork (.fork (.fork (leaf 56875785) (.fork (leaf 46734412161093) (leaf 133606435217507))) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 55040553) (leaf 137996964618331)))) (.fork (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 58384737) (leaf 138005018534011))) (.fork (leaf 97318389293101) (.fork (leaf 125908377215173) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 4440501) (.fork (leaf 4260209) (leaf 62125695688749))) (.fork (leaf 1208304440598833875863278780520) (.fork (leaf 1010224360840251973481320742936) (leaf 26940249612297)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 69823216607263) (leaf 443777786579))) (.fork (.fork (leaf 66528440164409) (leaf 53331750412305)) (.fork (leaf 124806046703747) (leaf 58039191))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440525) (.fork (leaf 138005287166179) (leaf 57629541))) (.fork (leaf 99509896421429) (.fork (leaf 4465183) (leaf 18144022454287)))) (.fork (.fork (leaf 4506057) (.fork (leaf 120406926254107) (leaf 464584073995))) (.fork (leaf 47380054034) (.fork (leaf 125909316690019) (leaf 737863646672391243276268879882))))) (.fork (.fork (.fork (leaf 137997098901595) (.fork (leaf 141304224768237) (leaf 1158785629363652716749034913876))) (.fork (leaf 62129454243913) (.fork (leaf 633) (leaf 110512261243017)))) (.fork (.fork (leaf 437468783299) (.fork (leaf 112713163448397) (leaf 66528305913909))) (.fork (leaf 57432909) (.fork (leaf 99517815234611) (leaf 119311441666201)))))) (.fork (.fork (.fork (.fork (leaf 51129505521691) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071))) (.fork (leaf 16408563441617887363) (.fork (leaf 132507057823917) (leaf 56515293)))) (.fork (.fork (leaf 4407695) (.fork (leaf 54499815) (leaf 7129))) (.fork (leaf 105015105872015) (.fork (leaf 106115288703129) (leaf 871577492225609516479219892256))))) (.fork (.fork (.fork (leaf 33538661785629) (.fork (leaf 53975463) (leaf 473711993635))) (.fork (leaf 103916265447477) (.fork (leaf 138003542139035) (leaf 56924943)))) (.fork (.fork (leaf 4489665) (.fork (leaf 49259331630) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4473257) (leaf 58384767)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281878,8151543455024211173045014564,64095750325580225478420028559423,3961659608259595000986059673665,64313627772494452406802274422850,14383355602767939,127596536630518583370,116292382422731106390091,8451416384296620163979120718,8448998237509485726276882513,8451416384296690532723298387,559878120757257931113495510918467699,147384471681,78929162243978103665840319288393709218534827495558,8212023098997335974059544719,3822993396831870252159535779984,36775956625,38386765970,38923702419,40534511764,43219194005,44830003350,49125494935,51273240728,52884050073,53957922970,55568732315,56105668764,57179541661,57716478110,58253414559,59327287456,59864223905,62548906146,64159715491,64696651940,66307461285,66844397734,170744811687,64987767121915256146639552876712,1901354979497,1907260625066,127989809984170758316,15624128417435831,15575371702440120,1038482444534174224814267,8451416384314775299976958167,303476245283290184458277084,64095780548725715844149396213981,2414432684983263628590909325426887180690417430663398,120541450472,120540664042,122688147692,146312696045,170726461678,305741993610885359085577106872766697711,150605435120,4565774347430860575136832295154,123761889524,148996395253,145238757624,146312433913,86238722273439383881367815941645631050595296612610,147384996099,64095819234351943512282986811652,114098213127,35846809353279433902883828381193537086132490,118260847290719539468,1200341533860421441271563722594016331220651531157606675,121467608145554379033,117432083801528930595,121503834853592469797,244597424051107799771622916636940865831,252573684006177816238196290913606439208,2463393257448241757790378160817389586702225442443574,8153984033592630577723019577,4482700129461215894136961126892461297979,8560440773122258826367439168,150606221634,1840079802691,959924146214113622600290629,3644632100508856551023087980872,15324652449206607,1797660381522,1803565961555,15320253865824596,1031704150026294503215447,145237709147,1798198038877,1798735696227,311057201673539447808240220712296157541,567164715057864448183450861143331184,1846523040113,1852427899251,121503641340619854196,1834710438261,306806014093868873628156406454549713856738529659,15223485031092612,14682453367886214,1786386157959,14682447462109577,145239019914,281811021314183953288591506789509632395,121467801659600867724,15474204284391821,15421421283807630,148459786644,123125328636371276181,15131114779873689,69235813989854400959545846600091,126764729727234609564,38682501290526603175637321275183071092642210,4721985020816235739213540194724495856038,88066000847858773580431274631656733483131696583079,70581075010332554258768285503915,1051739546661867618931119,567179788214572678761046820105851319,3693336544184603065,148995609018,122688934331,15025548778312126,15175076990783935,148458738127,69927305056287634861903425376721,14928779943711186,122296565148254540243,84776730019711454914702035512877163176652828840404,127161046494980149718,1051739115552189626388951,40323728131240761338138923950674392,8398524109233535368553402841,8345329897430965788102201818,295711850489736188775409259190474259060337250779,126372767029025149404,8371927150906203168004215261,297674348734314108021956894882429628322611827166,305740289611161949215212099532488085984,38682441475266792854423040603865357403099626,4692738435204877347167925724912043528688,1051738754028333201691130,128386126751916298749,70580990671228353688033663226367]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5523400936447312691151418314846803261447791584093447497156395215580048597601971845414594049955531707082860006460697023464047427507107786054709202776922927652857906109337396556378716550131278345390511552899750031117755749445542399695891146543867274718268487791012119567640505094074287207798716599919987778109315747909327952888982509717600546361626633360460160189689439431490881927245087301447090526273392478065373071608361617898074494686993745699919875278686233192176364665422544452857652937510785957517558813078817435716632006641430934281018787489662401503940637295372297833042126906104738720583043709240593660529709852132183012442763939643666538410918949392692717576362611197760007001126422207547577796018237029380264087901548455644982839623078632845725491574947030383845258941469135963034686727078980809122759782087324445322190574186342519242104287198620917726076858654573561938519634781506565211899058769003520246140601821727820462710640753752908041960957592505969411134358745140993715464769036463756121731259700624747896026549903789307376510974516863707284674130543839012215280922750650531631210429075933029778972013929481813183663565900842416761331798863842612030947067110062422992445758466599301674281997834327635794113218952760821333060751906138580288227501683147627753493169375206295481250497644378217499327768910632147169197719756207324783309416458763739947712756657022168639636508387470622899214543367008978987677193755882124716118331348866762105894972974158457934775404669497727986417026258556922546440247937675019968138315999909042019763426506132121943213589832206774358074669626858234427989628990781750136917918917850649719798324532237134425110701153915407889811731733407662776321263522474312573277851995127780381037880909437137846810062623349201454884452397322643903580249308488778621035065827821375819771030542554048669690205184523885470367802741511276213346657838667552107920638924714739173144306760584602328100607589612188854545295309097999817610846345252471710554996183630103773551376016051959878083394282356273837288806168668200234522350524536444876910676715571102778940844011266579404471618469288559074435159322341074654182354557455365378946200091135909301213674280997670688423333376401872637872619998886670751812014314924327395734423197845598469369290541810693074483077304278910410854937106270301518053224335507098158218257775822141826159460650870621024298640634105112482935580940545079021731709273197360864680435943696971777987513959277247535720024991369666663200911525933934675578918503561448411563952499033608530775758176823188401980883558733747414589516216203836174592143681527680338443636166441710567810965759575973271989316779438645998861231887224576366884649182378226899301895530148410125418055321620434527910044230994200405095449423416325696218838053739620106045546123188569040347741465709405627197820218206958240038470198778161878627971861376425407420138481430877041007047714503700073682519885325822997945328698691323650212575511029227370389008093592605946215641342314974432470683111302458538678572307339418673483635099061795835219189815409256138182180836031167397474605523829211213615269755486334188189382929314011277943849580753949819968250691269829815766085267404676905901827538026663082849776134492738556973066813008569579513052578783004782361627298712930261495638759007691659346558572924790410071042234140495184124882885868657851308438723756738495742783379751175626)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [8451413137669663191098036736,45110495644783211040979675639321089,121503834854666342917,126764681347112178182,123918058929422537224,124314230557874655753,8451413137669733559842214411,121936281575574475282,127161042247548441107,3367337155829698736964179202580,88066000728069408861265608118170708138271052141087,20402606633,8533844405090736984523903530,1870148244011,15122317612913196,70581075010332608579074835452466,20589403074207529472151292857833917951619998830137348659,15623750214062646,145237971518,120674974606304744000,69235813991036703948119510979141,4736615763168766612058005986942802563656,14730843690865226,69235815202176403069772645077582,69235818830280045900932190638673,2439314832576714665409562650273912344023649,121900248380509000290,4179563652427549416711757435491,76006292801014731719675900597689718104484476097128,46710264426,148457951859,1038482426519775446143642,297762730957926503398663511738679300763,1798197318300,1785849221789,122296560900822831774,37484250259842012524943799266415326,1845984662240,1845986104033,1857798705890,117432079554097222374,271180036934751020713509114522490376937,244597423456874819511891398246761239274,1031694024579704590013165,11169720492843011442752615704951481882287906757872555518785742803708,2308641085631612934034811810755975228691200,36843219267795362675362925625846748806222608,294727840996886766499319826449681087925468631827,294727497991594592443221663943957535976337806101,532374232387833465962916436630410006,8451637450077511537241461530,14836409692427035,6099033274804232426413989097672820246152851457188593737523787642438270339617566,67237149145333539506497916461064902861678645089057,4575714142308980677426222142244,2504638410930206115896554092240310257160998,4833217762395335503453115126567,64551381168808963453445864526636,95142064855619948178544925005492386080550140771654288623186581980812090,2463369707861312109452340699098893670032475127124795,2480175237227036855928376740146708434010930350756676,128386078372599272264,2480175237227042172840359879810200049239171472134994,8183255918123063861530694502,8156659550091542019687158631,302666563282271494281637393868691103772659782506,304629028859742189118092537076684159585186059116,305610261648477536536320108680680687491449197421,307572727225948231372775251888673743303975474031,15276268031677299,36696154141114096307688411401343230541927293,8345251977951424170941322117,8318655609919902329097786246,8292059241888380487254250375,8238866505825336803567178633,14735224557114252,14227716433974157,283144549279841255679351079270186554254,9833197860365142662722582444608522269206364668666198791063,124314375698778887066,120541909916,559878120757249813249022404493906852,2480178047126387022481593868389608011879870638429107,4338039321449963725856814863284,3961699507091521129016755229623,4337971620718603565688125330360,274454940333379726998606783,266528063735506930964549791254217921472,148459983809,123918058931033347011,303467979844908465599124424,69235813991036703948121926898633,8451637449356935600889205706,38682441475266792854423040459743572257477579,36347989608005851935649620457165772,34400759434139228051697736707478477,29857420400348812579478538015904718,249909548939914125583305533325630411727,2069083619378608670623304015164262036444112,37970849813664483375029323816408017,244591987919674399236038446894653281234,36997413008230420575052420924675027,188763032536238681218568994381411783636,38782482959815263049639250856088534,3961659608259324778411347678167,4912437462133768681051288769496,321692972949234104031969997296585806809,3307908780684086572792722691034,253902912001965149962775360427838608347,2693854246634682870958395888604,236621000826574076888484617188686304221,3644650234838908665829292250078,3248480404358026903089244672991,3644650234838872628229737812960,3644650234838908665822849799137,332327446071478709594743429250420478946,288462110706147077643479683010251002851,4516266421989107470946063881188,4516285765982812925730270483429,4654951976229964090230274462694,4338039321449963725853593113575,4338039321449963725856814339048,3961620920271913868842934473705,3961659608259595000986596676586,4575714140242945341170752361451,4575714142308998702820923479020,10527187777519456040206032219439163946605876205,146526066145070976717710275041220724235848904053742,10125714474249002219938788087332641783094023151,296693083278471536193636830794470786966600389616,14735242274247665,1762224018418,1774036620275,1810011362292,1810548298741,1834173502454,1881960846327,1894310384632,5486784809631421341623958737913,44785719597174923942692205560665082,44461201043516497215909049540088827,44947978874004137306083783570953212,44786076203709068153779755927016445,45435113311025921607346067968168958,44461557650050641426996599906440191]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 240033290440859118479614615856029750302915734902553585810650189360124035403823698088270778371742280379432813775246606999840992213757241823429053313438779004773913047253407681443784456196674614005877135768585234079430995839660553953270817889969651296674238946699300518259426741642133635354842343457122820061634489883473308638128421339410234907609436525071919371368822470382829122009361099569210190877766818126567037931166180477323090930406283282567954007744731316273669160316340405192473515201695342081912017514479151680476646011166983292164809523712174317093643216579057855907482113538379635082801591135570558895266240441004273309103679504284522067839079131365439247741394393499106013402094552452606470198685925034652546923523259842917195093190877952470067857940949330951478749703774967567815424651606126167222557471721152653018838710698381288240977905851309575982701868079097223018976440969004617674286508723031520596602055219296974200358565741988969924929899461191270692062317107072546208737406687444367603886118202902326601322466421244966397149718918867516991097689401095751448937865202883775693674565099235906655130586898237248615663279373125102478648754116935811598323586602408276185484788003592012141145179753412809254133286498727581094132277083807592977156241603891831998991723890485163236517073442577934416903077268248243840415877024753151267104118120730508058661804193456799962111494678369082690510763701360368562763378929685632707684807683887571746940850287064279679018491544293648867966943053726864306268106779184714794802237186528405169626195361261346001019612254391343240017723305671740619761445173494910460931213894836792985678492262332883946347610991275431016337289052502069460333628113158237206064872473279344284198326889909361450018233161075973866901853659650784998201465107152241855964964415352768211424984829216436724645169392810885676811956355340784718138395367099793203121990013705332636974745227294137147766585273068173634833543002763732562178278586655498348050000682004856224148477358465819781640506606608843803703279179604529027838350829712242734604284289263410549895538383265228313513896411922617492868430914247805890794426996279060723045746689006953079271075125849645683912208267833596927700835774938343126227682018237668522048433298812516047427090591888623281494095738959322427059558537620607248491285297859049507941223488851946457143494076648703239568489139038069987667246038866133835989194257232128996220897107692645137124371031153714674393565143316789381736176365914391893634874284875253050065340090863739490690357770590748709693946406654565885333390659234104806795284366887430546161602308168312168526616746540842709603501419416427486462076655505004466321862150813739433401714437738772005518744767337204773502911598344714657865497989059011179298849027239851165361529463305454838858781761277616723458206207412184675220209261871422555986586002040251704136295115903434205133104915765324072760482967930778899660319333832162844839559129469967835804382833901357984308124082921435227305715691774336000947302830343015234005126672295483339441102610489303249188299595199178578967593774792223859178680359720925546815515214723206130770852464531725347601164314593522649661802514408689899473174753922044080081174641324339408414071459519147159459679017518449576307480762436599879816469025322501767994603727279980289999464695488135783775602198467058754240930156568987664087392570502955027180783720001505400606398588115039113046285047518744464711959150678173037589682160460517850598912821242)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4736716620114328340358944851130610750464,38803245693227757678421519636638503999542273,2918428407213271075427887035313955492238338,4736724327786593931330864671223300690947,350936555694264008684753275828303762436,146312958981,5397653126802873961831221793799,44217812128272677170821682524656649,44217990394058842542234905365320715,44218069622222537542325996582736909,44218049870799285927118155486925839,44218168734806821381909232891008017,7883151592712914041070687255,2836760639152245844196677129530331121488921,42269789607494636109080268566762523,138791064604,145236661277,145236923422,145237447711,145239282720,43893293574614250444038526504080418,5556109451831402637018309694502,45515886342906384077954306606961704,144158790697,43567685481380364176538565123380267,5437267208060006130627993769005,148459918382,148460835887,5476881289317138299424765744177,44867027501375695995801217406473267,148998493236,45029286778204909359192795416761398,45029366006368604359283886634177591,45029465118952888198867122942448697,140940973114,142014452795,547221897164575450549104420306555964,125539552712201344062,126332283006326477887,69235813992955435547764557419586,124314472455802131525,558093268712135992523297119877665863,8615846824533484254498001992,123125280256248845386,166441856444660025612658211763647387883485074058094554747981,36843219267795729181776880734129774940722257,20581011483265365810265073901266469769799111073356420179,554523564621892117937061686239761493,554523564621893003380777224298435671,124710789224084608092,125539504332078912606,4586521565243464228630873813984763253857,125539552713275216995,4601143073207005451210001295472451392614,4586521565253371375722615702271308928105,127125013299914675310,127989761602974454895,118296880485785015411,119053577583770801269,120710959421247788152,2446561234791766005239348658833204939231585435227259,120711007801370219646,2446561502400708387606826364515379128699698555229312,120674974607915553922,120711007802981028996,164235002993937070758853244912199986183318574902133559235719,543652193074331871110774166021543049,3049092192575986951805936803254530428998795,2967424424514961720574726897470906058249358,3010980567480841843898038847222172389315729,2308641085631612934034369088898206199452818,281815159004980933183323050765439997075,281815159004980933183323050757386933396,281815159004980932740529128797250000021,281811264752620426047860531181550572694,32291636405231357677767748917236888,34238985495089327422093531833013401,38620203875945421084130078857467035,40729594281769365617581106337092765,3049097510705073143356518418895975847990433,38803229741518084215638617454737763683701923,362234994638955640049776236956856423590,356911753345538916631358250414921553065,29856826167367814509814035403674795,88065688626536958410237262300772928968253761655981,10750244229500660261384961928487635270782686382,9278111914186125189591546844328878103845934255,78929162227644550053635273042151728061809953346736,84776730019711454914702050021020106358311085151410,1050913588099670173245190079339332992505019,281811994919366157507995793282596869308,9833179898875216803956658095132899612981051190829436900547,2447661063330048512720323292452462393105861654451397,19721992341941682805469672339437155862404489917459698891,4331965722258202627208587964369940354256,1048517491344462476842194,271177440578341782070598846770808886484,69691375927705657841269740213462,1051738321682768973370590,8424816769656296485252338912,2528407556556816421721069184797808806231793400386786,8478009210553279853588747493,567164715056655078543100153860986088,64551342483182735785312273929449,4601143073197098295116248308012542858475,69909257002875334939249959605485,8615847119681389467405227246,68344497162750221343874805241073,547040583443329621169287440901182709,29856974733472189069246165476152567,317876058045839865010221306329915910777189340408,2496254565137026954581834401549487125096085896402169,2528404791258953328915313917759957864324391495636220,565232676908339335781865885956936984,36711272116292281423747020987856075683370269,7965365632176601307259180319,2414407931161543758671389886831272523331041799279905,1051739150345117590459683,8534839054684247048303482151,536331471165347983835383557687186729,70580908382810644895949970019629,169727544830055051395308170897972666396919911024935240308020,40242687687381390667784776989447478,559878120758468183801602772959040828,366887455121130308600791643515655132478,359576782283967649014792691971842217280,36472992052585668895694808339989382037312833,559878120776602071095822210579633474,8425041082045989695397926211,565394975812547989158280073147684166,44217574414771062262949809348253000,2308629782568823617723482925987616550819147,8424816769656296485252339020,8478009210553350222332925263,308643162995477701283568966365760864656262534480,94225387176225045088460890468886163880890822180500649556428189446804819,22068053987224314990913578076607829,8369199393371902084001928536,169727598727312477600173257928571228719590225034542638536025,772094465794574496959011806410387358098483168715273276081733441980580664676,4601143073197098299838614790882188072293,529029348126754341461529853155186022,4333299087964585534618404165182371763560,124710547331526497642,10750086337153180950152999049765979870052226411,303747420935432045086235867252012619116,2504638410930206119524807686988434405168495,29856974723799453842295492120581488,1041729107541934894617969,1048517509358860717888882,35992595757355259388912373816960181220775283,169747532535443707141347871707131304290206410843286199702906,294816913309251991351515999386922427572499355004,576495772315336434556851234006439293,8507248038050211569595913602,8507248038050141200851735947,1860289493077123300647679554346998926565180816807203535018213556395140193628296596,1051739150345126180394390,6447142319150858909399628435975628982694904637130390430278960163819709790262693,1406931369418625690387893446154504492252734043795330470,52147985132575203757697957737734970909602902480644718066618721092377432278612612527,37484279947431151083997409745245626,69829975263817559083688844051336632262794932983366810954231055814830915051209107115447115562557728832584381680763329943019,4686887299455386268553827657577496751858413568458057600139697908712741576658753412189284471586533521087313458314159559726258558463]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1435474421507351609083841861688727981589704157596683372501755926763642677418499396148003065404516317053166086691186158843307906634812843862417340910001181900023650683236890133507064669216774322393899305653656689546379324695125404354273935710926119600009369389850897090046947194439019684292909788602965318577325528480987211900046644194333255876924737218761621495729659826377754971165739217205689837093083423925910137577606494574721968385286122751679549740217679776610248086221283529703125217067336147080013684309329610640273539718414835573966791293043115449240774401340967578812258913911595261271201635839940336455694560292163670543205887154642997046081261582795240254935418844862217861483145184561283866654229679990097658116667365795355050844616455183151670673109173415898559724886520163339555441974307834546658481375462842510530372514822911550955145670772883520774859867588037001736631552007878615317076727957851494837482891231950649063678524294523535246184558772944156209609486258386755921378383652184741319147648245248528072962064140450448915719940790775300528901139061042085479656840597458728173657584727945420706338307001498943046769192244406936377837442686486854821607152290468394067433291684761841566617956450026347465316959707251073848560805943439030047943599724344931405973920766488583662990001116469752036002794423013130456429335536486425979062596008993475380870477601569135610514138596660227243942344232083565882696249958258956696809870002943436532258401009912157591506474746619839808523396754642702894107542088186818721096831668976441483106085898135151580923241962592514140499588729060309227982179110600868593633659936716570642410811567737746110970450317006027965136420125356195476780494753056838038834317214596900001876759347995275767036674357321090961816310889555167880026086282842009580852366825466689840760877480050109794358101776249933026662067592848490117383504361700032412967056419515540209781563724360787375061308221195923658918286166855276179684702665047598037088397820604061947539132744217562315053167996371462306250552016398936915531865178286590653379417488131604741725430406886452417363283996360645960520982780790310721580582155976878970980797175846455047895327582742427441946939078755170050749982895464931215493843553827276470809002939436508219874999659738263086066293273701214551798227133451961063289858869543805705360058711406264574521550772037572242066897688978674174476921947025066883696969414595513062347666722126294810430211783483160856988053893637966947372224577576658957233435298586529299785536233610179597814817575019366031367683951939887505533459680184009295988435426761420525507698384088374045799178443648684427259121861822120491655150955280793008959629742952530861555281700618732469895471700096118488437320157320186937760532693595719783366179899410013289962123521556329080547917885049586239135749555577222166663350219432822614684191168235133323340146235397325034148526388022119323601858204003656628600306469608383052939126223963953420293722518169751360950320626738147485775448730586423725871507744885275361680830839647755681200645814487882851896037235831904591663670159743661190318259822829995404193251221895116540232723166142141802800636982897684665023411838177909960835302551363874498976211705147369687168735131796239717122373754972751809072118782492064779267377263511400564077877607686203785113348058889987297309993729823996331840209585018024145383775359396714682229493952651730872679065272162934927202462093138)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [567244099596145945448374876422084103,39149314113650244929855378743219858489392978498642431840245242273569703784305259710046000640941065147023184965116792679600067641972245,124710595710038119994,567245862637950685594807562069448264,2504629105766209310339425597183171434550858,2504629105766209310339425597183171434550860,37403100767231881279788628933219917,6155208559730273670599878962157263625114503860514682443346,19721992341941900602135886924655322919983420502490322614,1309861528508219086112880831505665932816460311950301147628148429,15505369269379078811221362790498220688646081446559350246668271614294323402472926709343152387156733946074846,4516266421989107470946059720415,4446978044907077190044716046082,694494991450978897979650256016656112422382399378429699,721433389496457629376796836004068331404790378974680897,1309861528508219086112880831505665932816460311896257952099702596,38067225435891838160488710591369944214869830,6261846796260343450225083898599233877014106127059640760618924308452147279796044,27585225986601521151303505958016954,21238955092238545688901055998577003824865176064692948260660100648043337068804180504096674949441300433629656730170759604967399,2967433065957455996594894795497731973257192,572063901637746664343610499368546564885917917507527443622543815976522310409523961649980635463517830816178300853061734553982960,307071221517524085315119916800511416307,169727598725120225144176903551206280348630102251863581759476,233962301564917944548433045784204646390,4677450348870318467740678905837886707704,10750195224851652970192670477069933422734219260,2529429456937736766384428339963755459926317027137535]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 22865829383134554075173773068947929684424340121228749067360133128480736927212501976916421618293006556273566757047425768459671294078572410498876658797469547689759179201258594027616268278788179351494099942386835956936672923575924352560775533886860882971493510464929241879728844520202785029176998773154019029860691648795841242866484809698375751252122977278914387202131533811980290335679132648205547024402715109031959344949606100935992935972281715273958327162455591598776344310863317169321392160436442663875504040545051290315781611778396702954448792724035613527429849602325335855343232214775501522870255980551128295163789467487133973345128572134513601933875993513746248545001951849239596434182432048095631971732927799175857465438395027345440493775136128371055333383299194116108816324240460562622761845100450965316677082546443497231385137416494362970028034939932848151249342657790250251748579179085767654308834379127048066405590718474652882253408748318639337393195468737250933500603026688100091503999586160628850536881076393517909930993325682462970891739300659176493520887596516033381863463339474141899685353042199005806558718757463465769294201669235516107966256393249730780083609393955972612126452816169532396252381477019957157258166295393629595870217260215723415557206671866490432097228577146692704507190224582646184111471612892303358475459628385913009755010901940585187758734304310676961089748709721186075910772429779946212814628539710991611517857115160282601435760915905803098366484326845846299117553502508808649126046201824761536840771447731335018015115292493120130073490872448223995271290796642736704564979134008171232172507196429610445701886141921458000094780956146717454582820736886959210044561639368504418989598433021181159694431459205030618835677581757486947798843172702741615384783339953945891514065878639253652371106996140667667173133791477634291004334751848068768891523228317089028282173680729828264158519346472896025357629226239189355233652503371677785784626461228888484214304850815693904870578816645884560561124524142637775243720461701589094109685757104787977808755923464499633939600262874744214349506054107730255473557938757077179930619924448421545936207543937066708087912046707327902097890544891592947845522115151875221298139657493831217347380940639942402808989295652305160714267291545689226576756847447617412974184249020072082404108066083712174939504793467284718994848328308557302253088094208327708088340456692037538048791161093436633038804243099530204895470988146506134064694273257341869819311616064283970592178723182151850824686227098921547653836878087795098160403643690446483653838496711320093161329227565978118828510216508755535747988080354143855257834970851733953296053996008951885276094914753026759465529650139674923015231255968583334250313246864073550343153427535848273976714399074739030686986084127621057055697207587612943858897463597699213259064523020855207476041581174643751656962002064)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [308768000409546273543840592496211931698878584832,2592645885283025596789679687326294412214987312583484090864765933398818401030756507522479249216191194055746907145861437443,10750195229504924530900638385899874640948467731,317876188718921790901635134230184412847604668439,20721706229928632769135362868149275509494318279295408159,38803245693227757678422257506401452381607968,38803245693227757678422257308210083428472867,38803245693227757678420338756772017273739330,1048517509020203082029123,570911811031785120832488057880516680,570911811031784087796805531636144243,572063901637746664343610499368546564883431240602237052715786528571755595330500149552611719940779331192728647455547809496930449,20718694437262579516028829277038634400392074487308327058,5689302968870292904251117708635683248427106491572228987027,266525142801093893509466749988326611092,570977825789833797331625842996746389,134470283181817740531354526329401211419010888308887,67237149145333539506497916462245548529990705092760,1309861528508219086112880831505665932816460311950301147628148891,233962301564946960096539601573296216228,29856974740725743986883362989512869,20718696629515035512383206641987005360514857166365104301,173989520115618166283477450740342648455233273855272917704628921582623906879277192331374976498601692366540684591519978220446390625,1269244028017125414454648172805413959995572137489602916,297762730888598233683335595109912680816,578212200768125867850180787944462761,75535111955741495898484841132392753412897021316962771097000363,23238743155935197955665223674300670464323131821,173989520115618166283477450740342648455233273248166654088525764031961751335021467210292799518315043436284685864325829645954030024,9191211311268240198581247283999945360182322873277869241395852636171511097648765257873188381307831483750760116976696011345431031353367115838928296437,6419080298160696474214723988705092866472634437906757218772252777457608347001028287865246251667763166407782517362035877232363922907644616976986380799]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 25512217655413847391445015533163407289586786142592055361859324356679830656014330357076178771708834362232346291454217419851624447260200961520387749960532357693298690294270311322388387081697243071358376135569275021782967170995905770454818869462210976370202687749218564357570761206723559418925401370329993965187404436229743037133331289299008474149803475602773379999874010853386371520370333842367415438853200551930173808362259384481697281994365930565326874757533005328764106268699388530269987171107903863736299222601351623645028508703385994107717946965464935238235779648116679167695082503980566496227480838873569160784798899382066405602228679108764752763261406361773457773578445510208989052797077471362953157407506702355519957367279237088380418449057628853288000602190554487246237108290608048122783564352201930009304112323701668835675912751701378567740095229463838413035213181842924313131826585529541022583699151657797516433538454417595232024192977895251061284739993479250537689229389576533959420187792492592722364842856058231124424698430640279199329788056207490441865535254986756662794580851876680029296445281742766702898228988660857883771968207634995468981499024336865784712794948673750625162104593455582796202352546023763371437983764800534323874521636302722166721836239826461308126154893119248512841075301555067857807255580987795341245763706041072203976858727572534606726510362369490423611026146727706359152401991491370989172089668517858783114095336842679593299451064166447946249238898339251595895799886538463722484029501263747041934810643559162238602230408509773972965515787095303912330915028279775960991708778499841309958651712381599942739497636591838615147987624827595167738988436288491828017542827926183491164489960966426722707209153738611099061031269293766043404901274695791245025263183472291586048530359967640762777615330198482985550642364142351798584105676014751452706463294958771547241655442057190982797318726289444262772926487369059415363665328094961127441222382911769339046964109703592622531143265085448485203198922035248149202255579948842698427577281432302556407784609861657353075985425219842976663121095704780104769234588779420843884421303257632591101427722745965385534721993793129084360139524996504470155676725231941662180998538499155298862207769266620914679240811537717237845246100445780847255294131609838241213016576840270670986851819808823212713978083462007874605480238170194286595695512474941201258909647149530741677739191404526847539025526706604810494591914576702601294723784276457444722381929923777895436909283943326140947513301628779199773318419419429952217078420578211713846402591835577886858280121353945573419405002345325046909849813859010235527054674600099545568660802760324285572685240939836061951457702100649610722061083282977979172368171186173711614384706265589477615332559592135762443328590390309964793135092684538847100822505797611367953180054185086350179006347425106644949)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2308629782568803804637782431841925297609277,2592645885283025596789679687326291925538082022192577333577361166683739377218659138606956510716567744402349393220804385343,38803229741518044597930287319503132826180160,2592645885283025596789679687326291925538082031239165629515482806900466937441853567577747005772698279898094741909026216529,528804409455347000355622547974363730,7880733741073656191928867411,8073828112005269128414157296529625817808116308,4391781955624184819130839045767553981016,362234994718233369408034506071582579291,300704261041001535493537171459701390906553899612,2967429076082324603288062675563905038326365,32453885830527166342785341260569239,9144400007775491243421273071796042681582361246,8609122225337674333951574607970674652257196704,9144400007774760997438915583767573245673609946,2314082280026759870725047651201911092255454,281812644075321763204737861099017476840,8615833542823565050775149294,302790409756199321472678572911572867195305302772,169747532534712554909268846696812914230919361662951125785341,2464382518668588766438062212812398433922353744419583,123125231877737224960,2967430405310508553880243159746167185709851,8369199392813455730207988519,8451637450077722649916709680,173086936721102476723399191274286866193139825902307137592119,173086936721102476723399191274286866193139825959482280024909,8523184196511125708978075642267423543435887425812152264847019597516644275042339460412589340526460229028833925217229808,69907498015659915682935819312117,69235817621356081910089396624377,70580937397031036222988394535933,70580937397474190655024633322495]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2553789833360590005339201504059452566394945612585934792038189474190762941920066475790647884512041335120101819363709212095944356341300430004386647905452792716327580752368116446006026850510509751385610467164346552233236873349455110611444903444766904595406691628743258036043289482171736217553582689849937673410735427485072814653235766113114558219916952057743772464717866680906385963639952786363413163865284594805056071034723147805422106223246487601103911193271682975088452073097895758465342245122196805572098996450268952457598997471628822771540249027946464458859186880231819686134444336962643013741566023168371738210539321719084096724258389294573022435570291367558143648177366511901033332243155884335472719889551991938222067451233242042744184829270805385004991508157467368533321638725191424831866228978272465716251595405480401285163279913085604947114945876040699574083578746525725553080626187665785905468471710992461255863885300934059276218248283432758873924157741492660075038005595073024909282255764141931829399480771119071395982269766793027768027194098003533006644309470502554308772477249274237403124104432415335263058294887445266339476164950636085890109913079001615823497631222062964177135731845240032674794856106920297597141516536217648005972969008206783644421267553924712150586069212952895654053351269666262530068813714961159050658734311719303929250816301886190484028670216856817012612283325814534431763450222738941081918440830539246544687601229840894885170788116759320245848469600206560390300275999730918444499975941756662460572386488017602418505756730985861510791087271280595094103017481619534327561987024120309917848271179955844798572425108450518082284419430172823315962092166782361731250512631342569202826541443493363513955718115808866661506365663695199213388642180175767639277274906541820030227658149492842910332779403796905899305417416824938462290692064485169413941263026849677851027977465877605235031011445140113464174274544561630650813005788999068643857503704481961377917741300931612695541127910969569570126969656088856501996503142673642740210028597347263784599550033363648860330145920680437575566942495986302645387528395808897134609050950681445299639158661137157497486385900285840866235701732093834719694600554568858253035721481388809068167461337088644547924946776592405829086355969385180055382191343818903116884270848026970645678053074708274354938974862676384383809680151283335464815497538617994583908279431219132959224165091858866347873961624959153213396808776359081507569497376234089610539762990526716690164474823036877158413732926908200290609312604909396890516287146481867186925715835697385707407549096552399075265268950541073311986223694362089435861756732610684021955570888723818987681732770693124811246722274953983452422621093379035891939012139032104746398561333186980452032103170386513395770349715739886507180562084017490020628249385581367921515966595785171242044224720227866378856800383583409078962325448997207805896)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [8533844848983805534307720192,80553924677041616943078183348073366783196692958853518541102114,528804429267223776993679060678843427,1116259766574156645925005290858644043209768,2967430406040942752696154964602677319801903,8507037007568299095548763184,89890959818077196777534282937009072379996227509298,5387806432348279205700546337843,13364845814587690340936718302864637510997961252926511750201,27720541037994460742384249360844888395191348284111244237600856628136254565,81962471942627599953677514275838189497840244185186400964713711,294727536103886005338456563266032829061151169788,3464766216988358961117589063568123642490273823863591334308955667930379,11728928908213854733930058126271406779548013897198512873451126005010,1040427758363174525021737749300222600517076101783709993267458446962480455355199132985204572293481283899494943006010,8615837084598515163938790715,37212286064288032692953225855205247503408446,367550121552175152984178522314863156544,1050648615683406247229459801942872123314858415070940040492140168630378356173995836155372369897338566851335523769666,1057562725047092412252366432819819931523452424494926134191502433250569179543933243412929499748583325913061540339013,37731153544924371732157023054657650547048809471205210724479677258320500133286412482256818016653724146773939821898,8451637450077652281172532556,559878120757253355600389289494289744,4453598765664889211439053914544022592860,308643162995477701283568966365760864656262536541,120895461284069652254504903797173536573682795306102225650090122007213857386247249752428572593291471097417538914,120491805527655399668461399319600369272102599868008608172312306371481758960055676426208249327944088976583925091,119647798036971053352188617230129201277889463951994680718776873678587371341655114016838482500399562723931823460,128656660600580054249795921706875798781338371229447688972818122639699204398930682342937515377016136420718386545,783579137959069393825039549402478960379333943086063182075002602219240642081004535953578449662572233356502855961289774986900489218209503344958844,4601143073355558255924246935057416068478,570896480361783624690214555511233921,29856974733472189069246165207653762,244591987919657471765626490882205588868,4736722380605930410362078749169836006790,1071090330323869692112354786871082623964301917171991548888297584456983420410524807624062987819502737811338877312396,8139956759090802884105264524930562237070908454457030828486620417059301803589095439419071758483795638297355048515116430,2504645057800341886315318076258040196668817,2047259024915835941527102356384795412045214,319629880035037730313933567482963396520882166755992034085508500317531276637552000492308337985984003444719946134646173763597875221958335914,2532094851809704489665108569004466028086477217778972074087995793295861206320640867212709200692390521338031144769931025835,29856974740725743986936139547647430,20743052159596410449727903732634765923842835037845845375294893422091413873710007505798441213254936874032652710416937184763372,27585275504202649700521749582061039,6173290742710746692946959287327654806124729232379776565652690341230381203242347000867221756132719821626648260006481937249348969475412410446722129327853942117363974512127]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 31962607947023170131783991570559544564286384927352221595415487165052415563667791389114081065776819014584440612284602932821198344810792474601508438901253582855223998277142855796011646577388993138132074058616559573180948685287658095281428186234768958482409151291040239522174691951379854426439804804005899135365255242943085222125051797855957422485359670896794518901283337740868831865428365612395128989599008580982563720663157614759650373271502690646964177923543895988003124128897196299523505704601331544186207683961884751589787455680364929490388779226465479287507735754969235185069697104160495560782399069600682156125202145583911437776845710761476606829626163053395966313846138528713798814056880947230493557621026245140258406698239270676344936246608378765087936153257465777473431930035265904613073913208888701571753032588340473742397846412748655276443242225450308071373019875699237109295755458854469468154442401068940332977636611358930889838793964541321126216707777959695298454843875472581223466129573088645495670140382582625665725719227755307195815179754148051564719583905612902938870056493664376506716135937625900086125188014626037431089850169540532805098907687334921822438900319593654430321931207750221545643216093306340598411853209084416822687067977916994362473443267042493124069958193671317598597351472484932655897938576647588605895770428318140324320828705377582621257808550968264333864973642435476477730613067253545902303263485703236421688424561544819699852466814381449327896058892972159561193793963353152773807964770463535221969309088862936509798170804102370760002708092221013948693055369404998911543602202105636096677984083643504166772688246143896159835749771003862444322311288021452848925786650677383075498572711640641761528424860137748028786813843331888853291506344760037542671050843313677127220623506515287832196922694537131488156851434884149977770671281045506368576149911529508325374668543782804737233666011606530127121661264787801211995823940391515733180322455331720297062144913609295353463584452668703992324932133699537179327111245409672774158406837821303080956942270775161473291516823736105577048645891029536118865222917156345641057082046883537257639974458499489845723865944330560594140551586495109399442718380784718671564247270702433784670568116174184818004604350499634922140567399619524608421595606300106578247628564276761134457289826161948210211573964041453479874833787242965900386302074627870493344343501986514631474866013549083528317265418753710479046417537190040874633943195930085820594675737903997275760316396925324633253081182330938991394414194593371096348593876156957854480454153620229510983977710156633683987640889863093033939589126211834796897892800262972454843649455816261155482796344703742512155988568424778351568396484768027978404846014314261176422694189402074204380088383192378685257277416659050767597717979807145522049249545216834330007658542412278495437183744446189170433021835873605892691299558383231484403923910943834922290911621468484818080463344566)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [281815158975264327168581900466495168013,244591987919657471617944412317443071626,2047259024915835941527102356384795412045482,38803245693227757678422257596473444929019614,2532094851809704465022720883496553643113214377356536943749758334195153742643997990920404833037741980564199792912835387231,173989520115618168387955084794976426365136753643036797572401053034848463839620445254778374273730414404679486353696452475755798505,2532094851809704465019166334001142037982182213481159142895371102739384450867360825829233602162912060863265860408230125547,791455233342520907496041515815430670625155993027321340722716445919431148567357528037865085399278178522921244781482825657763773967307948788294065436483090249251135473,794040848581595230936900631802604989763721339305870252850610958690541996140713191167333151055151116705730673885390267554484123466865406248143266697640919187949985791]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 430941300433096913071279998298995109157829391118925629229222559901576316818996374614279959029799239164388569665877885962296411766507571325228994713374533698516409254800260448081447866173071555374764148897916856984523585872340990430000325175861775769631712907136330728104246936717773350248860149729848238637807007776383732859880470573464456621361797194024657609308730755259456885868727317071273324104922436729296582369541545044555240311691050360572459010314525681495888241616691454312379974995510945264446891958491384567265099292710119733710210290740999240672324530756604903031414197091445431044313645247359290847239115194023121573676623766707516797794002170729485111094898095527470638982024899230207043546188316647509062772606936805092686060077604638156978388416237532949149161442604254315817523655829107924724562354298124157061820341625372810146100739420396440248071487475431045953059939773494379807247232186040487602544149842449263298059366016636084773843271257267621764083068606402276533968923488267608571301548797112429629649396304483259018658616984665045322927667887011415598070962414580143629800688491076329448170165817691909464173067078150333047062293000732980648054458672013889102218719783621446152076081121967527965552331424009333701038182246453765071839680535755001103191076258053572611065936900659567951253005686388452028989557600133771201587863413606001625216931547808777306454786901437128658931348560695583390452278148861796641569193341148857122812891792844644488042911937314932759759770287293610844612203126510514617020627096359495151596618454310353886437682020362591571720177987279073732452218700755172878381522396160421159882536913862915791747398285334929991061249357202070631473029861605447973671758902561471629307181949085411978439159327298644974216036610607592935185654265642529568259654465655667511960558319924678253734633164079862259205597489739606435375683401827938426073548271505528248252616382279552903346732843785733261335231883242758985918141975321889174552478184796077357503193223309848431159904423749971205144630360897923611673983043958200181134241614340684982565751777846070821680352532438173740068785206572469708382581414344075486800225152747520958414947215667185321841443740936846369442128045421167276761675144988445195203214272075352580990763472154335136483359108964231232664112376673929031947096284907500832986109508579625924155890424150582665015961244732905454056421580903121539131422756901182170245105563197264455067328373715534474881680458069813583219991256407137622147024578145788459053270463505903424550935755431930474251934164650428015058397877372737663507090117794040718033434147242674484986811518518384090808933551858236470179778192692391926897873240926774407563169163481386139761842025835604287864653738551865898107935860414238072781774695452700)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4824324571458805870954524047389830484034344643101270372925788805762971521365370348060764957785115831470028702431434271555202424871,8690642723121028803978384271630416308675672889700151211305960291224159756914844560484095542466662080780805908740546603,294861819739838949280120990842162060450134335532,38644596312481027397038645738649423648075137223415722569436679725242100580019437360947184976405791377157936234903999980767400605884461,202828753866489011022680351544943342888681151850055105427484497792484540630931559121763149345434048007834112469912107387128282105654123012142,1661573151810698890867863065774101354933081522329752592587558375067383957862009233418740137039864520087585510722579230254830404351248968538234929,1707301890340718308319741931444899689489945752935196505930221807093146239192376893869721183471458640758872038033927960082400443057488543030026290,1670718899516702774358238838908261021844454368450841375256091061472536414128082765508936346326183344221842816184848976220344412092496883436593203,203945178147007063206564112913859317853448344980070825968076866738426002577473738331992178799330388844535443703099332236434191253755675123764,294861819739838462502290503202071885714492858421,205433743854364466118409128072413951139804602486758453355533358666347951839529977278964218071192176626803885347348965368842070117891077939255,1071090330323869691645009841056901546568456916988470569842006455602580283171430216693603390244968847510907878744121,8663553843824311621664101287375794439859847177898961176895053292489082094058305994704227608677414528628337431137067066,313496052594897816786353655121123611832110448075040636025149608647656828282801205805823359522172936252079962649814695903264502936227651643,4671455213351513953865668431409156984950140978342777860876289796738034440385797834024778268904618107298748627507202714546368258111,119647798036971053352188617230129201277889463951994680718776873678587371341655114016838482500399562723931824192,319665597570100905791987303972828066836721868375999743047277583379707925201256354745169322374259801417892702246391881357057202407677730881,29856974723800044570451415052886094,281815159173340778526134768148231233621,21238955092238545688901055998576983454007967925801593516665742677473192978175255841917708790720014787361853736621190825484753,34401264525766285732600836907082195,18912295178803640767595132123908403606624412116,281815889340086509986270030249277530581,571981269641647883268741506127086632493971068438139863795872422415968659879869115842821613918164116136709711987817142875693526,575617077469994250562977040321266873213027294194443410501937990789977891731668828244860154575582550203371463653954771346366935,202841655287133540734014032556465833912571944860535671034523184050323084477658849246614751975909528977736930817857308430392421857698387173850,29856974738309073029397391865192923,2651891483901817737483509823075102094363809230612314843600298080301336884967270123191510271677996408205937893384316678000504576894466642780642,313496052595576638634305141651172359864046599836564429083968555829556547708535204068267149432985013065048550219616935519193344156807307753,35536663516926800193920150494355947,1038482426398829167845868,35977477782177074272853764230447336079335918,34400878286054996355003299541557743,36347989610424589054654002088649200,34400957528725801118401359754043889,69691383182590831029883487756786,136262178536884356192017247419265720819,2047259024915835941528430521958102499762676,29856974733472189069246165207654901,29856974740725743986883362721014262,32453885830527166577005508574847479,154937015138808589917874125282138397998618602906104,4580747757537991202111882433942788545116286360878541552206762079934343180355007626307761826333102363118677124142609734238346519035,126764632968600560124,69017936546041208619382311559677,2923821084786264716932543426334345320833535]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 71418846996275674756192835278751042308376218376070361463490848464025176220411942710529561826899532429587801494505038500881177317598379058199467202841659852787095669536181856618593289747939410870545301262060842133784574201193430289007035822382496044774331400601782917321405151068246764002779364245459118185136277070668434338055590612154807347696260344417934900851275139570987911353963190580683176243293257720757627852607578144008161696031827691563455379005587884094259215147019186464416331720027838359794783060835565107931929275689850957400381033303674526184473036040755658016776878654848644648413172094689210235527406734408019955060249151456265404646734610026592146228452287232271262735567013767222782822803209540350011265518181354532853917949385605657281645834909928637175253245311154339114080557189758661807172643077648790964076615161763083169893323241530285159019848803707999175745997008404501122717354446254181809539886513812144506561225977522753376015648937754563498361304438633242726232409124956731111469055127906532909775404885841889939351834509840009031179028978794475119449514196713391742306223749601325907130377797894507963779676264565303177917283419830395066151828274425724344367228009392990948724483740994598304620006144532787505623851564144860722670073989154981082274873071140888284370326485332062440748186658808991144082606682426812776559986108933336065391335566959025338979033151789515751787488830822553920040021292457755640050707883817209816648920046822178097303437255323029994115034376806552726787632202119456958419404181023157440527715989653797489548547529287927423119218447371762874813067304303409138519665378132784320104039937516350782708782926329368625345532753157689751954619988760754217530058221944527965153698767301857138694235577470199737144842599981944718558850113077225957479109651168607612290132610029472622735584215700737291144418504500471420806522554474421620251496155391990338842494797876853901395747308205723162072859768770740913584865369988145206617242130735860231980337476571798414685190775277348629886391394967368516511416329600294450957431153480501606888668015872548349945203430150294599031130930157672931256908253387863673681072164313163487799456371723342244111359927939257782123928318309582421400168518571209829116257304907835801065236999836168425174700196153752486930234605094222913786875258954075248215413196463319983076599034867353197513907605013305211455976089842840872374251960119073366244534246944107300718575608852049464664588256826581316273917745375795593141755897566580295411493121212416098681673116462420602981007959220654652560767622474847659479702297072097356373900014847401019601685515185618517919862752548409512639081284894327497976908205801989061057890789030887489393797206422604925037238967187244295344072235838203256654105668453460620797888252866410264852381035164393836828620357106382150683245303196354578004161235277804104458418399387448144219690621947099580748163761856075742953857691324971555825715232517974406413969086965652657753980446837804)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1339479681550923615211037370300354762121729,413068250387824486827615638983918553519118832420542335071835922947,24665952808803056385212735564969915102562198020,233962301564949377948124805230182113798,8533844848983805534306935304,2568159662857406976641681390039636588696301343976001596036397741408614683689099520770552001515465525294917334887880393492209426737932030550539,71879657775652450858650956189964017512516461358895998770880617911332158228297534507749378417521630053460993494327872299534,4823762508560797082017007658437978603278891122108189703553254281277976070909786127682652219868185542918526803737054131757137371673,4823762508560787231064189718379907432526605417297748253799472879175840356458510707728222175902404738832080688135498785014293832222,11676239051664508941235030647471993499120576853382627630825048050355364837936094176930161152723536760190779645268311141363072714603078178,47804487993737030683949250599740284009219329612774653086286852624509228182268139294642751975079630217544659609326425432593369500021118237888836234691691123728032301,70296009878328202697223307650384844787347140393381266619882211671590724918275679272314158916251383340845422712746202473008,95651750311236334415997081485845669438056847931471926350251961195257853475593189243370200412573253630736347884655659863554101231144518394420,39516262470212843082599488244579763626513022640530986243490846492848068749661644527276680655137574151715093749377464187277706665239096,319628754331142495727430777817253912997827084499156204659940395618729929959431064990971769989262607208353030045287485403604526298801742393,2464382518668588766438062212812398433922353744421434,21038363958127922324164563478704283503417694939089747110488860607685951605006408606457364986457214308525581164629332399672601654665128332704719421,4333296491816156267204589899934207156805,69691375927707477293315879182930,1425322150109417373485363501580060656044191969076215628374384285350415269196596564489823118378684478184813530263239805653750210732630,4824311515603418565999197341410966564741339274808896558494940340907754017735031435757265503611893746563223401120740297563315479127,39516262470130110217364844399870869903390503957923952698174305007476280496060848923780460680678054344662357805957368014701922818826844,4824302178187859403737737145607240601850401698592749688022717945243520766753230222859505722814296285584824928894870444108379431522,39516262470129968996877842172968201687257951583476568206668398892957850290307550863356492176309445240727099124070848324915820000027246,21449922604898091531830474523868363184565668089958801903340407691869276532783420320053276889783083807436085231045751519181676014679319293548667503,323717222155305201844684015075289998244690774105458023823544443693432111930690260266061600276072257583565123227697323585125732741330084467,11676239042864283797044811063449813509061795272148421126871690417031433135179760449300316512465343080527332326517440171711982785773281912,362234426345247027546482342635132527354,36456595354801755629410195677711265721066296,4823762508560787231064189718379907432526605417297748253799472879169257534196245395025817428315257460239534703999771577200916144961,2967430405716394486055687212578685037159235,37641937756904298151802834386333277916739808689915632503918432733070552995127352758201022763678519771220045791497569413306136593015621,37646328269030231535689095004076396276745943959029962445388276574322951872547047953079837939873956061369083618754009146506864643646278,1425322149861390251615604437189837840959878261441452015338452857821194456732830672331938367008026722162672359985972128759807639397191,24759369368467896853354534349020656624426953397828165320998365781069794804903060093830872103578488408314464195839487886919975986589180744,307408778278922026415722832997443009122795971181300822074120903079238846111495418075541140998572121072591625599742503289909023609853158217,38640098846787801591861443916827957863734902499135593310861614850674530676486335323756796905414266982050007925205731057662274463441738,25168216150884175729288528990957659175000876663214781729906704018108904404466846425701854569604980413942393114243012612007589200005276491,37901430127000835491919876951288170190843170992838026100479205835268289696661890933987150585085572668996884024564085002089183951561548,173989520115618166283220560974659759617520411942888948019705297055218110510195967382541990551422345541462949107793905927002891085,4716808941258275329742561436862669340450688166831591266768970981284220872910938682839152850254466093561572165381815517112906654542,1425322148869806298430231428656108705508693591765149989367113557345328391264148315153884318118783554892155941696660705815800911602511,3022383956111803815106754681276935623199121802071637693114631111601925704855302350231957670340561428564727828484708308094857139823440,310488127426633667435727291007168767173393309550148472687566961277870328794388303250033974910908301682903628559230578984574110185495307091,173989520277012480458001410118524158699968175225025484610002544373052152868129324980784127779190267234227167582504404459460862804,4823762508560787231064189743019287414582866229598350159757528922066166625879383132514580087937068093174013942046788187482759471962,29856974740725743986936139279147867,39516262470129968996877842172968201687257951578503153695128900550041753055183422684783156621963458642283554256731147563691284887610218,4823762508560787231064189718379907432526605417297748253799472879169257533901988291881893397413974745201304936650013878386797159352,2836760639152245844197414801101910550422457,372202663164069242732033835730715386810,38268561107775612400677936416152784647474419931035233889788770586872171421240381490269440334996312278584957502936902979037191926293444,313496052596930564132473292427897493976836969997195029707227768426029667500789047307083857696525655350678911241515551680904273626394633165,244591987919657472651088220817162937294,4671455213351533655320035470087031225462451719056670580564888815208419963682291055034971500085527994856205509715398951660834366416,362233777308130038105880238570134938578,21038405266098915912959910338036574919714059561225748005508479204931083062921905837390390783358327893242296807853471879328783203677967674509468631,4594963105090856707983744407286069182642376301005558858264120129640928152311123063602331484077460476079859308809912828532046799834,39516262470378117191262592587441718474265753373029838858634793011719654234604919907029714940287154672436722273056426439530044048122843,583219221111082109450924066363643740171053948048532644523711451935633558330886408721849830495639275979118762592242539966866397,244588337076025294740854818156374827998,2003697565037893440706377970174856447566815,1655305534156398359711546421106072161353532581942141927,1502724033092785000144879726886449908735109491718202350,1628367135977131513939291868450529884732514501792113648,1431755165335239536837074561094040384232651804668874226016887796,2543226187259165739171005441971093369632511482855516641346839132162822547974839430446492885148074170596463438460245945190345350906490950624245,1392033866098117581520594741297286680705704345969876292338649139333149260159840551243494895545287471898408250230079245346253693887487]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1953391889173129152596199216097285945778785175860408023013291751312919393081283188991670723394684687792896675652732602168659198785288285460280580368187366768712124378674264383900897756863563233192937753467860893448443587151014194219405458521002052038505635788925067351709898518791399815478055708622609479071658719604192244696025367357979302730862603989253432713288989214429685483948802771866435038094914087037265743409518464013081335093782372313803808115604531215282479587738344876524357221911216434101892396711776627362915996761681053800854030082180310121184310437298849558116376499056891620793340714195876082307561955692044028231652640066198043557603406503391624599187020183182888583683834246877400901593019109113108749387265037088279311024926438389113764102981192250079713282922847507399881966261342196910390171405748400261767290846051429176296821944428953492570845786902948873940717890018731291969550676975128136952935971578109103668018147537334403653647235715786993269039729642530604449819640466150304033106988022268511316216156328919125637244367020318434357659561151889302829280116498636832095326413030731412670595385960273295741557268598438175409732339967246422000962591819816339856926162156362346983845180457848859228413391972603673501168131701011655322689001954637223149348612541423435840584708413202622833361928430561702928737533347690751887377296192585491327577114933417256897501785808974293282172794134245182151184493850871851453806125719600004018119974862818456863341241196084605865959090723107417424397182574895021998670372585481289204899206457076712172645654011571647926103634040622864184688531445332662749216037754855929682775070861762254731552986991862569414563893624359701959478471202081650869090105086392076495490837048269945265604452826018870177728920317577748344246295599079968701269032310234754669054583969887399575619049535755540071588106949251082684845502388300475312088798264722905965954528386187947885080829874589570435533475092001518256588094329675861418344195808206227160987921164733962811363737074737334901549517732095959505235805241814359756266975067057286556381252750135811921618574878611965723854061324001961708853920331814671569596433014267092244079772858537885363931424108414136728730529144668406813569473249777379007721730040449655339635229727354078654728539231543120376374738265645216881251797901987218560023493932978873141025630482721634661790923229650161183115990557361542816190413555202017882721927929413440630817612680737498170973004215648203991585977479421104663047130180846120386495372587291411473434636373127603524446767480974654439840281968858836246068076200488919773771264387152765844977381322098091040669185035082382732313998987411072290255591478486463180189468644560047940047462525489457734283678123405021961907945334381733193980144305652066358455838273259989748104483536529273117355041393350053208130053526305460161487450618265880024628641459061555157397956082166096288874670540687602851961584768582969344227874161981525914030790775003897020334333560759642153078394798890600896367763922113845605724362)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [8589247504806682855256204456,69691377136633296910143003403434,69691375925493147428529279968427,1425322148787144018193044822662506773532591560383425089737900917981463231328213589583357101206229498820309222070170410831324138022060,6419089453213164794803541612043879243612163670534857793558611954938950577225452004783795918341757997134540977527277941033413229695264354201266922669,1425324181617152418067538202538253432030615746158832067526891930184546378904439041118530927290864622564020647980032373800272847283375,21238955092238545688869697384602021437685597160997186037561681769435804409855992573429384043348271502597373142261123476727023,570911791224741243513593725497484529,1425322149448230271121698952739034600037368251615004086963573832864354354477307849504091363512569104870599028617031677621472210298100,32453598578868994207128212440458486,560908582164411219236296924717537717576845289998488153372854555095122362876660900800249694643298885115512559186398001624098039,3644650234838800511252675732875,21238955111940000055908375258608906091304708889773618726806951217413592783627154389621051185409785381108630280287307379615116,4671455213351515185629630910174900469662404776737699449437105784530294362919757814852891110768053894418898532411192323553963910541,4823762508560804469893169482402830905598909899035778156004367493549226311214799423755484375595175183093449594658736782999885555107,4823762508560787231064189718379907432526605417297748253799472879169257534122685609064254763114056802936319863186072099336103241143,4823762508560787231064189718379907432526605417297748253799804189983470034473444255266796128699555972769647591349589185367526974955,4823762508560787231064189718379907432526605417297748253799472879169257533901988291881893402858492615936320352064007597295088543222,21726767171849332920618272292770264725623020119808446435425000865617579366773664445378879333962227469740161089015348973713163015140990464349545983]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1667570339470512925308147237323005616928060492789705128964182417662388786656560559826404809399940844231340034420479465987489133072137191496324184926009591099534467731792441840450712677063761731224330532173683165855851361991241487699139712759370739495475511489059809467548790677034116797995668107842300503190393484410812282452008132521591053443056010028009499295929237018804500228090539793877912328339160531884827231318470961901623126461018768994867064059705613051258432486311394521619257842352160471645136880588743893231095239471643090149835693657806501846102629974688521645535306371026703401117970806108412450195572807559638064054241445106041522704059557562970976933227414373876941692938952035798794718931348874409403624705001233105531890745012672890387705869856891451458189626800573352408997422716626540012811188341640482134279497591009737727518843564913882977948909123983370019041709669828804118655296786252643709494418414808342127571044629084375636462735891827177780010854012839683885572873449894081353300022198873453695021570520183961341274834277857956516846904473056779694651151376788803556615571363344264715925619896593672977467609558957689112549713237641789906649710142343735572141104441653947764274000494356045321837487290189768581841624602400966588014142063028637666170010020598902638358564134052238096146493690876313934557615482122432742640283655720830034854330442165725308447960570190724398680871575195102135058481503922296908244052266976938881114775224983397620901434897787572013000765687938659705282832121296933572574111152537153146538784406385540775694286512621447957535884143248022413304370505386950467166712114692290649351927499912875110314670450478183634561851302366144875763991258155829176825532982235119712336699728808049601994425222304091255311742731603155958164073858210792095924756018384252691072994391452583763088704821388014586228290467476059031146942650334229555553129764711899442156974450444060687012705361031164845250591785322372214363695826024255186723573472334613161380930504580294365709673293959074500561702008095464159788336138099391487879406899989269925040352115242799781730268406827729140365867169755902576905416248897903777922494808045681653277463598959897338052037743436059080871323202231490866799716162491366659469383132981367192455266941441662305807181765081571875245834100956489456313065774664496984086408497249475834378405794437919251473073475339521238966382463756065467005601166179029837296187842516229957629661372448423778062516612922768500938097431446456201380176625529187655666941648587193796697110783857319729955821603499609161381587139653891193722472852944605729611855421542074329873396860320215246135244545452419267928265241518874229226969322965743915276390232801721767330394764266760247151832764209292509157392364580730960118612269548978542945149970859192622987524115457807031492461985559729051543693529732329641685839121874154225359552515704)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [271180036964455537027206124799605351947,1425322148787144018192142835488734264118314983553972597611261437386980822884839915640842121913119545323683737724395608589371984422432,38645644186176164264543636069036384152352963014467954148970994679687938666402902075311659641708352326614618534657119247654436085016109,316585117173154063408908043216054463728672033479353526603976420937617625477617410888799073598185375331591242243546428939341601637044168240,203945178152568650111381671014079894317613529727987020965330314473022164256549903126120132335737434201042941306038435837137433660809233409742,1425322148787144018192142835488734264118314983553972597611260885314679528727356618918774504865153096348634391797299851334395403282135,3022383956111803815106754681276933982627566798374959772940443716175740495456382753473383571891477556403630990698176691566811820435162,25440780674527858321653020454406999686405265272084866264429724875181759693857994717030725476125121918342441743964726775218901354880804578,3077837349994220112298322964962040049880272493666278119538238004128508158604624088336629627363262127149895911375081792484632028096235,1425322148787144018192142835488734264118314983553972612434458442441611548602579169976551881876041577899044852554389133457358713890540,95651750239144212865270039415387841262856080140485783712820757506021142225619843511450372010243196363521952907826650421362449386338303190765,368943354017554176648773764804313330429684026008986910355557725751502657108537844579896902256139165550513439690032920490785482478,39022727264576605172359886675093401004178818158507057347793959642126877903271447562879345236391517499761022170406238178916365418735344,5835508788297977378411773754851108887844156446871905894322125564315033783658305006769948025295218367625245183427841185372661515753272691884663214393637956855545,1425322148787144018193946663018776063017758315660084852288599672217918398344963170040635140407505470110224292576525416636785698645754,11676239042864283797030034108323711091657236345274143519631449172056142933142520761231263768115190589594277786964021313689539817618122493,95651750239144212865270039415387841262856080140485783712820757506023019716315617110314953064079080947186243472069683179589371724413450430207,24759369368469053802196148489875103342314063487865322596237600230636449926208659958409564244771945425625208306599782567583685692564285185,11676244604451105861551533484386315383885887841820800342119498154929606045389067228136771408485208992867105386661626125925745997343991595,368879349547960068857082329375143503662,1425322148787144018192142835488734264118314983553972627255845864818084562819567171373988670207664680891299429817208287166419557263227,11676239042864283797030034108323711091657236345274143519631449172056142933146538106341911243804045494825130693470326821173996799706376108,557107510343867289792323411696349284097831963071443536361967824522294529577052110561754856683270522227638909717254117313849291,111506286661766820093289175266471287569098437406464979007619661522630255090469776035206387607961434040403521365144429724512841626840401520464354988894157,21238955092238545688869697384768895424866918261184297108356178028389140700665106071081496668959382418673985685231667389769685,11097333156988270160926998855188985622442474640327978335356531615702,37397942823821666444159933754648797271631681298416889021136475266251267186577918746549792527808118958363652914597431398346039960381400,173989520115618166283569190684982251315697706083978737566157626613427128318338587939072502187329947496857648369320159756991703001,4580747757537991202111882420502132273949046601365151049090927427645661574599918276780402454192915561740953143620982330765162424282,173989520115618167636421458307349793440502962670448948812182637384186105433966692249159481840657684405940329311668901099975321563,173989520115618166283220563217138565201303387405796856372046601883555068748806341607054833752755023509278992870952853848725759967,173989520115618166283220560972745881850385220430377338723910038267411461774483790776940513247973683079585448924619209280302720995,113351340405200822865273532382315383738288437137731872631750597423137137234806021233866517485516566387242147838829850694411423966103086274253280791078885,1425322148787144018192142835488734264118314983553972597611260885247273075622171112895715089530478036324324442861427652909502686144491,316585117173154228703184380085942693882267853415008969429907337619956739850735190995412875801070713714169681151759993550936676355339823087,4565178567361043267109366913409277010697226720998155398087948640899812888986562346990941465229866832829141929012608917745529104368,316585117173154063408908043216054463728672033479353526603954186141502447201966701680854855746465402521549779560270912452331183028131964917,783579138367932823090224062172514344434955277316952521265544539269897143444829011843987815793252163919454450859699086879132284685272818141734911]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 7245397182127259745969354213789238775399094596290981208102857258050902601213101405622895302288533479550853944137092742020948167527937494775832076627435900073338637743084947560461801954833191498505754913729346227410134408634903246924947653147786458101820412757514324415909940515296717110076573745248926165334286084398425729561850084254070954987119145075633960655699727177183226485202885483075608245310365292097939888017168097198521439422006466523540762478212341656599149536968295547387876970582924837126274944727661351788674880559903094840882863882608754234674185885745860295789626222564653707726329412836024155308071679795446090064684027179159529421248215444068688922644888528915308189674858074600306642497807542836076956649726387069017983273145742927634101656206372673498021057869291975728400360982920518449869767821103270043283023107471403941025120066388892814646464342322336871045757331179690351105563708524713155670129828269265121973070809503529326397413674467309052860854433559519104324995207067143570252558574336319173261092937744252740356011032213447226451649650487058226623318451747612157886657060409495223372962952079138218165187780918732992723372641743176252402042024215728891469816904847470999716046216867985561144698616290830651560138120994606104274806077932790854838102182754409257932355207363198355606503295798688310530914271391084488883098827100043841307235440346605078400534155114786040288672819859295258803064324765176206633720395789391822537903188319862931277235528433655696914840463164004269784845122259119316124246422257750297196419842379948271353513070411049951077422308538427085470860706490061632077214023392371560784439339003892605979952034678910355641302560044892631738328178545923148019572228349295309907581372278066228276472492169589944237632991975241680902227586454372359394682570846582562307847595247975042350311702016263166651085993972365001775918449511139092489309769765883035220051363383881852222988829236697618418762435198472994745989652200783511890456676228302042905106812937343371698533409858650262357399617248664916061040817868348015441144695946632543298696599255377285469564656988178374944306024910769032952067963579455053587917274500494690944921071313081638479434980368832689182457638707628465147778779257899453289805899308955599375650166800798296932328939070132277219081333381223413338184264804559166839436683405846693189625898422302049293100995079972883736155095820398900572166272065520500814646486757806260998532454747834774210637298517137484300765303893925713939518793986597317187632010939469549858652015545869118014170150244857234890332714361097040494606851248141729689119685966689862878009128732827994956617834625524375172346563480027224644887747532525693844310089160775579926434605497820736095063993913008536511985570819827571052279629870132149750524144482603690924611192421060484355030188308230962182541837882720063577126356182153285740564219292582327505057215084152146038151247406919300758064728529753811947185189237540895752796692814584569816101765662316367285335177950767289442072835329931285162379026511450897513806957795233383386686740037918853457551473173383236040432945524520606255765989097643604153732342205743699767435233628)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2592645885283025596785851731490282443916503295538809830052304789049012650723867576649585200465922331415783165682102937874]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 275 s12 10240 (Replay.Compact.unpack 275 10240 316753148712643145842777816051640787153650629430302281950587104430805684616058000942817319296586034351613330902381537380530659641808206865421525324008868833002120022004946210323413228320115013379968501137715744259970118750267587733272859128756622814464059671853580090591165579135950581356852120745746834968115245810744545461925189197152220907940607129175634262773268224688073542625355209252817049058186879072990463953471984706495849237573115115596665731923324710788481644851998440932059624484572955931471126153194798252009076399804751292866509875531240363252701691062015231692955572505016321804388644677039963493045045487087071471700526709921255581889234885687400196833071947210226374678975869934952022304662437847640764072404168280185806789799816657499793182011508764062207267606373514593062089655755774129650012621763317975166294753462709136444925152114302452214470000681028824624127327447700571475008303938486410602835178804234702108881656359420146357889447968386181051437388742558063958474934915952270202470177107160870619092367253294915177990330187958185258933129106871366348078396184421589179602395749695036249680544570291814066767868013890398501416643276136525426236302888435256774027880917141512447591740236170344643059365540840764430845874606902299654966101295453824963320899527463095534890834187625402262282147084992562423621466871690961543388087281643068178894990025544804285931834139665715661192495848180148547376086238540832623585442496491118093454332896619912163800453237576549970043508954778025)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 235202681505938093380504814702440844530287034854251875283003875348171565564520 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))) 10514
  rw [show get s13 10514 = 235202681505938093380504814702440844530287034854251875283003875348171565564520 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 235202681505938093380504814702440844530287034854251875283003875348171565564520)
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
    (b60 : f 60 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 235202681505938093380504814702440844530287034854251875283003875348171565564520 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (235202681505938093380504814702440844530287034854251875283003875348171565564520 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=31 ∨ z.val=40 ∨ z.val=45 ∨ z.val=53 ∨ z.val=57 ∨ z.val=58 ∨ z.val=64 ∨ z.val=99 ∨ z.val=103 ∨ z.val=121 ∨ z.val=123 ∨ z.val=128 ∨ z.val=131 ∨ z.val=134 ∨ z.val=153 ∨ z.val=155 ∨ z.val=156 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=257 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b15,b20,b22,b26,b28,b29,b32,b49,b51,b60,b61,b64,b65,b67,b76,b77,b78,b86,b90,b102,b112,b113,b125,b128] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have b60 : plus l z d 60 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 60 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 59 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j16.mpr trivial)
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
