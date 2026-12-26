import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (leaf 841863304062557165278745624596)) (.fork (leaf 4588025) (.fork (leaf 4211067) (leaf 4522433)))) (.fork (.fork (leaf 4309349) (.fork (leaf 46734412128261) (leaf 4440547))) (.fork (leaf 4489617) (.fork (leaf 39729766433) (leaf 83022725570691))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 466329117457) (.fork (leaf 16084282273381965851) (leaf 128108474212521))) (.fork (leaf 56007327) (.fork (leaf 136902151184565) (leaf 871577492225609516479488327712)))) (.fork (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 57842559))) (.fork (leaf 130303738880045) (.fork (leaf 52615184480) (leaf 42548682827))))) :=
  ⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 18 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 130306960629837) (.fork (leaf 68727329300533) (leaf 136903762043033))) (.fork (leaf 107211444477955) (.fork (leaf 69826572574799) (leaf 139104396091565)))) (.fork (.fork (leaf 86322065858587) (.fork (leaf 54516201) (leaf 132505178595529))) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 72018749857795) (leaf 138005018271867))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 65427854876711) (leaf 51004375112))) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 52232641437727) (leaf 41206341687)))) (.fork (.fork (leaf 4292977) (.fork (leaf 112706183602189) (leaf 59930162339885))) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 103915996946589))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (missingC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124806583574659) (.fork (leaf 475457037097) (leaf 4588029))) (.fork (leaf 54225993848) (.fork (leaf 55794309) (leaf 43433863667727)))) (.fork (.fork (leaf 4407735) (.fork (leaf 43219853397) (leaf 772530199529286403885239697432))) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 138005018599635) (leaf 106113677893777))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 38118957065) (leaf 34636831121435))) (.fork (leaf 4538825) (.fork (leaf 120409073868827) (leaf 56728311)))) (.fork (.fork (leaf 4399639) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (leaf 95119231787051) (.fork (leaf 1247920940039696207939779362936) (leaf 58384713))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 35 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440491) (.fork (leaf 53332555800661) (leaf 139105066770555))) (.fork (leaf 4391291) (.fork (leaf 452503003883) (leaf 69825498701911)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 911196409186092210184163819568) (leaf 4506095))) (.fork (leaf 4489629) (.fork (leaf 467537224469) (leaf 67627146567755))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 673) (.fork (leaf 44535523155985) (leaf 4506029))) (.fork (leaf 113812943986823) (.fork (leaf 455724622579) (leaf 25840603766799)))) (.fork (.fork (leaf 42817151055) (.fork (leaf 4506097) (leaf 470893077275))) (.fork (leaf 132503030833321) (.fork (leaf 67626072629275) (leaf 136903762026649))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 107213323526147) (.fork (leaf 4563499) (leaf 54696447))) (.fork (leaf 132505178579145) (.fork (leaf 4489723) (leaf 4374829)))) (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 4325757) (leaf 51809779796))) (.fork (leaf 56630687899719) (.fork (leaf 4588005) (leaf 55450203))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 110511187370119) (.fork (leaf 114912723574861) (leaf 57285435))) (.fork (leaf 62125695672337) (.fork (leaf 119311441764505) (leaf 4456857)))) (.fork (.fork (leaf 56367819) (.fork (leaf 124801751244899) (leaf 62127843418129))) (.fork (leaf 100616656707719) (.fork (leaf 476933612333) (leaf 128108608430249))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 20 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43756789853) (.fork (leaf 94018647187587) (leaf 53926305))) (.fork (leaf 139104664330421) (.fork (leaf 52228882915343) (leaf 1109271653573455062324326170688)))) (.fork (.fork (leaf 48453926946) (.fork (leaf 55530505183301) (leaf 129207851573347))) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 450892194535) (leaf 4374827))))) :=
  ⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 4571561) (leaf 841863304062557166928214507540))) (.fork (leaf 139105067229307) (.fork (leaf 1153833264669805403740172337234) (leaf 4571585)))) (.fork (.fork (leaf 49796268086) (.fork (leaf 4538769) (leaf 4227337))) (.fork (leaf 134702591025205) (.fork (leaf 40132468775) (leaf 109411004637315))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 112706183635021) (.fork (leaf 1020129090227928585098253926428) (leaf 1163737993836125587323841855574))) (.fork (leaf 136905372803241) (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800)))) (.fork (.fork (leaf 44964896879) (.fork (leaf 4440533) (leaf 55614063))) (.fork (leaf 53565813) (.fork (leaf 57465681) (leaf 67626206978075))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩,⟨(monoC true 5 2 (by decide)),⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 16480603444543774819) (leaf 130307497500845))) (.fork (leaf 120407060602907) (.fork (leaf 56548065) (leaf 4374801)))) (.fork (.fork (leaf 54663675) (.fork (leaf 4276601) (leaf 72022507954179))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 4243837) (leaf 51407077454))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 11 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473317) (.fork (leaf 453979579121) (leaf 42334217707533))) (.fork (leaf 623) (.fork (leaf 92918464454791) (leaf 4358513)))) (.fork (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 461496689413) (leaf 42686259806))) (.fork (leaf 444985893593) (.fork (leaf 58203051) (leaf 457201197817))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),⟨(incC true 20 41 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(incC true 9 19 4 (by decide +kernel)),⟨(monoC true 30 10 (by decide)),(incC true 17 35 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522423) (.fork (leaf 647) (leaf 55528894341157))) (.fork (leaf 69826975162455) (.fork (leaf 136905641205941) (leaf 106113677861009)))) (.fork (.fork (leaf 57662313) (.fork (leaf 4530727) (leaf 464852542219))) (.fork (leaf 99515801968661) (.fork (leaf 54430859288579) (leaf 990414902064898750246514917392))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 27 10 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 58384725) (leaf 4276565)))) (.fork (.fork (leaf 140204578660475) (.fork (leaf 4522451) (leaf 117111747322053))) (.fork (leaf 61029808365639) (.fork (leaf 50601672770) (leaf 99516339658901))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 4972718) (leaf 911196409186092210184164016208))) (.fork (leaf 4571549) (.fork (leaf 57105189) (leaf 4407767)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 15940171481205268579) (leaf 56187573))) (.fork (leaf 138001260109979) (.fork (leaf 4325729) (leaf 45636067449))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58022805) (.fork (leaf 4235779) (leaf 4489725))) (.fork (leaf 4211071) (.fork (leaf 53823291506) (leaf 641)))) (.fork (.fork (leaf 128106594902153) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (leaf 88521223381137) (.fork (leaf 57613155) (leaf 132503030833297))))) :=
  ⟨⟨⟨(monoC true 29 10 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 4456905) (leaf 464449839883))) (.fork (leaf 129207986053219) (.fork (leaf 448207512287) (leaf 137997098901619)))) (.fork (.fork (leaf 4588027) (.fork (leaf 1158785629363652716749034520660) (leaf 52212482138))) (.fork (leaf 631) (.fork (leaf 437334549187) (leaf 121509793800269))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68727597867061) (.fork (leaf 1228113899115946189564484649072) (leaf 76425118900227))) (.fork (leaf 69826572574823) (.fork (leaf 16516663028424859803) (leaf 4260169)))) (.fork (.fork (leaf 4538777) (.fork (leaf 124801482776611) (leaf 132505178595533))) (.fork (leaf 58399683) (.fork (leaf 11545476112387) (leaf 53332287348809))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 31 11 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578824383) (.fork (leaf 747768376060085868192602570766) (leaf 132506789388457))) (.fork (leaf 112711552868493) (.fork (leaf 473577759523) (leaf 101716972740661)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 1223161534422098876556561989742) (leaf 56908557))) (.fork (leaf 48856629288) (.fork (leaf 46734143692805) (leaf 55073325))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),⟨(incC true 28 56 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 4497955) (leaf 4424105))) (.fork (leaf 58384761) (.fork (leaf 4555177) (leaf 140204713140347)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4555201) (leaf 55530505150469))) (.fork (leaf 4473315) (.fork (leaf 4506001) (leaf 101716973494325))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 59 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 593) (.fork (leaf 138003407855771) (leaf 91818818592899))) (.fork (leaf 4432411) (.fork (leaf 16079778123998781467) (leaf 136905372803273)))) (.fork (.fork (leaf 101716973658265) (.fork (leaf 871577492225609516479488393248) (leaf 665))) (.fork (leaf 473846227747) (.fork (leaf 1059748007188411278803332268172) (leaf 66527500755017))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(incC true 28 56 10 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 52883652708) (.fork (leaf 455456154355) (leaf 635))) (.fork (leaf 68727329169461) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295)))) (.fork (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 69826572574767) (leaf 132507057627309))) (.fork (leaf 56531679) (.fork (leaf 1104319288879598739917588643902) (leaf 72019286728707))))) :=
  ⟨⟨⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),⟨(incC true 16 32 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 21 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004481663099) (.fork (leaf 940910596906454227163330347068) (leaf 55401045))) (.fork (leaf 24740152582149) (.fork (leaf 4522421) (leaf 615)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 114912724033613) (leaf 4309361))) (.fork (leaf 68726792233005) (.fork (leaf 16516627844052246619) (leaf 1010224360840251973481320841240))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139100905971885) (.fork (leaf 124801482793059) (leaf 5014110))) (.fork (leaf 54303183) (.fork (leaf 53331750395977) (leaf 99517413531813)))) (.fork (.fork (leaf 58186665) (.fork (leaf 4325759) (leaf 54494462076))) (.fork (leaf 457066963705) (.fork (leaf 645) (leaf 827006209981051255601953816590))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(monoC true 9 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 30 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 17 35 6 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005018599603) (.fork (leaf 57645927) (leaf 68725718556749))) (.fork (leaf 569) (.fork (leaf 99509627953173) (leaf 52229017165851)))) (.fork (.fork (leaf 4587977) (.fork (leaf 464718308107) (leaf 46732801122309))) (.fork (leaf 129208120270947) (.fork (leaf 54876693) (leaf 4210987))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132505178546321) (.fork (leaf 137997233119347) (leaf 48934106603603))) (.fork (leaf 58384717) (.fork (leaf 4489643) (leaf 140204578857083)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 55253571) (leaf 4342025))) (.fork (leaf 53332690001951) (.fork (leaf 911196408632676376074215096368) (leaf 4522397))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 37 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),⟨(monoC true 14 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57088803) (.fork (leaf 66526426865737) (leaf 67627146567723))) (.fork (leaf 56171187) (.fork (leaf 45501833335) (leaf 443509318355)))) (.fork (.fork (leaf 58006419) (.fork (leaf 4555181) (leaf 4440573))) (.fork (leaf 4587989) (.fork (leaf 43432789811215) (leaf 639))))) :=
  ⟨⟨⟨(monoC true 24 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 19 7 (by decide)),⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 29 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 106114751766673) (leaf 53332555767885))) (.fork (leaf 16480616639220310139) (.fork (leaf 45631544647683) (leaf 46843117578)))) (.fork (.fork (leaf 448073278175) (.fork (leaf 114912724066449) (leaf 58384685))) (.fork (leaf 130304007577645) (.fork (leaf 1158785629363639204299945443412) (leaf 4358525))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 11 22 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(endC h 21 true (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51944013910) (.fork (leaf 454248047345) (leaf 110512261111943))) (.fork (leaf 67627683438675) (.fork (leaf 822024830477183337389646970892) (leaf 138004616012003)))) (.fork (.fork (leaf 4473241) (.fork (leaf 461765157637) (leaf 124802288115811))) (.fork (leaf 114912858317001) (.fork (leaf 62128917192777) (leaf 58383297))))) :=
  ⟨⟨⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),⟨(incC true 15 31 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578889919) (leaf 136905372803301)) (.fork (leaf 55958169) (.fork (leaf 101717107974313) (leaf 653)))) (.fork (.fork (leaf 53942691) (.fork (leaf 134705544077493) (leaf 653673446877058986333161201670))) (.fork (leaf 99513654485013) (.fork (leaf 4596271) (leaf 52231030431771))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 7 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56892171) (.fork (leaf 1109271653573455062324326301760) (leaf 42336097181701))) (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 137996964552795)))) (.fork (.fork (leaf 4391251) (.fork (leaf 4456953) (leaf 1049843277800734667185996464168))) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771))))) :=
  ⟨⟨⟨(monoC true 23 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 95115071070253) (.fork (leaf 4596271) (leaf 61029942616163))) (.fork (leaf 4555235) (.fork (leaf 4571537) (leaf 452368769771)))) (.fork (.fork (leaf 4260105) (.fork (leaf 599) (leaf 91819355463811))) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 4456943) (leaf 53332287332425))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4210991) (.fork (leaf 85218258313243) (leaf 132506789159081))) (.fork (leaf 56138415) (.fork (leaf 136901614280857) (leaf 871577492225609516479488393296)))) (.fork (.fork (leaf 671) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (leaf 4473301) (.fork (leaf 455590388467) (leaf 5218380))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 19 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),⟨(incC true 16 32 6 (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53582199) (.fork (leaf 4456945) (leaf 470758843163))) (.fork (leaf 106114751766697) (.fork (leaf 67626341195803) (leaf 16476099295160590435)))) (.fork (.fork (leaf 44535523156043) (.fork (leaf 139104127393965) (leaf 463241732871))) (.fork (leaf 125909315919971) (.fork (leaf 54680061) (leaf 4301323))))) :=
  ⟨⟨⟨(monoC true 5 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),⟨(monoC true 11 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 4506085) (leaf 55433817))) (.fork (leaf 110510650499207) (.fork (leaf 435857973953) (leaf 121510062301261)))) (.fork (.fork (leaf 4391281) (.fork (leaf 57269049) (leaf 851768033450220264447797690392))) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 56351433) (leaf 62128917192781))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel)),⟨(incC true 3 7 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel)),⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 476799378221) (.fork (leaf 136904835915977) (leaf 55827081))) (.fork (leaf 4555191) (.fork (leaf 43488321625) (leaf 69826975162423)))) (.fork (.fork (leaf 472369652513) (.fork (leaf 4522419) (leaf 38655893521))) (.fork (leaf 99513654550581) (.fork (leaf 1109271653573446052925511303232) (leaf 54431396159491))))) :=
  ⟨⟨⟨(incC true 30 61 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel)),⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 27 55 10 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55024167) (.fork (leaf 1247920940039705221737177612408) (leaf 4571563))) (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 452771472107) (leaf 69825498701855))) (.fork (leaf 139103053717709) (.fork (leaf 53002939) (leaf 4227441))))) :=
  ⟨⟨⟨(monoC true 13 3 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel)),⟨(incC true 2 4 1 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 467805692693) (.fork (leaf 66526963769417) (leaf 26941189365777))) (.fork (leaf 62129722466349) (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208)))) (.fork (.fork (leaf 460288582399) (.fork (leaf 681) (leaf 475322802985))) (.fork (leaf 4522493) (.fork (leaf 4235779) (leaf 55777923))))) :=
  ⟨⟨⟨(incC true 24 49 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 19 38 8 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43085619283) (.fork (leaf 53746059) (leaf 54428711542787))) (.fork (leaf 138005152948451) (.fork (leaf 106113677893785) (leaf 40133315338245)))) (.fork (.fork (leaf 68725987057741) (.fork (leaf 136903761928345) (leaf 56711925))) (.fork (leaf 47245819920) (.fork (leaf 133606032564323) (leaf 132505178579089))))) :=
  ⟨⟨⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997098901611) (.fork (leaf 66528037642343) (leaf 100615582834823))) (.fork (leaf 42414448713) (.fork (leaf 130305886822477) (leaf 66528306044981)))) (.fork (.fork (leaf 4243789) (.fork (leaf 1228113899115955196763739390064) (leaf 80823165411331))) (.fork (leaf 16512158879041675419) (.fork (leaf 138004481728683) (leaf 4571545))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56498907) (.fork (leaf 124802288148579) (leaf 54483429))) (.fork (leaf 478410187567) (.fork (leaf 37933755179011) (leaf 66526963769431)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 55990941) (leaf 106115288703145))) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 112711552966797) (leaf 57826173))))) :=
  ⟨⟨⟨(monoC true 21 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨(incC true 31 62 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 91818415939715) (.fork (leaf 121506840682651) (leaf 466194883345))) (.fork (leaf 4456897) (.fork (leaf 4243813) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 4424081) (.fork (leaf 451160662759) (leaf 139105066262651))) (.fork (leaf 4522489) (.fork (leaf 4456873) (leaf 58384765))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 470624609051) (leaf 1129071441200555326253214793800))) (.fork (leaf 62129856700463) (.fork (leaf 817101480593356630685620125706) (leaf 102814874558491)))) (.fork (.fork (leaf 463107498759) (.fork (leaf 4260217) (leaf 58384657))) (.fork (leaf 72020360470531) (.fork (leaf 138004481400955) (leaf 4243757))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),⟨(incC true 26 52 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 21 42 7 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 41743278143))) (.fork (leaf 84122371432583) (.fork (leaf 53188935) (leaf 4334095)))) (.fork (.fork (leaf 57252663) (.fork (leaf 4587991) (leaf 16512123694669062235))) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 56335047) (leaf 124801751228515))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 15 5 (by decide)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel)),⟨(monoC true 3 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 25 7 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 5014111) (.fork (leaf 54319569) (leaf 62127843418185))) (.fork (leaf 125906229502117) (.fork (leaf 476665144109) (leaf 54628696190)))) (.fork (.fork (leaf 55810695) (.fork (leaf 43354087511) (leaf 29140078338053))) (.fork (leaf 139104933028021) (.fork (leaf 472235418401) (leaf 99513654517813))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),⟨(incC true 30 61 9 (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 17 7 (by decide)),⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),⟨(incC true 27 55 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133606166782051) (.fork (leaf 54893079) (leaf 137997233119339))) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 58384719) (leaf 4506027)))) (.fork (.fork (leaf 4243797) (.fork (leaf 140204578791547) (leaf 124808731320451))) (.fork (leaf 50467438656) (.fork (leaf 116008879808643) (leaf 452637237995))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(endC h 38 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4374793) (.fork (leaf 4972590) (leaf 53328528793617))) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 4538781) (leaf 467671458581)))) (.fork (.fork (leaf 460154348287) (.fork (leaf 138001528610971) (leaf 679))) (.fork (leaf 4571565) (.fork (leaf 4465183) (leaf 945862961526514563876414799934))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide)) (by decide +kernel)),⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 19 38 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 118210990497927) (.fork (leaf 53689057392) (leaf 455858856691))) (.fork (leaf 43433863553039) (.fork (leaf 42951385169) (leaf 119310501748873)))) (.fork (.fork (leaf 4555249) (.fork (leaf 132504104607917) (leaf 16476112489837125755))) (.fork (leaf 4456895) (.fork (leaf 127008962797667) (leaf 137997233135739))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel)),⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384687) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293))) (.fork (leaf 42280214599) (.fork (leaf 92919001391241) (leaf 53332555735117)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 4522393) (leaf 124801482776643))) (.fork (leaf 127004935774343) (.fork (leaf 478275953455) (leaf 132506789388489))))) :=
  ⟨⟨⟨(endC h 22 true (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel)),⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55974555) (.fork (leaf 101717107974297) (leaf 95118293082253))) (.fork (leaf 57809787) (.fork (leaf 78624276406403) (leaf 88521223397525)))) (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (leaf 451026428647) (.fork (leaf 4473337) (leaf 1049828770395719859609753681960))))) :=
  ⟨⟨⟨(monoC true 18 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 28 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 13 26 5 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384753) (.fork (leaf 4407723) (leaf 841863304062557166928214507588))) (.fork (leaf 139105067032699) (.fork (leaf 65427989127267) (leaf 50064736314)))) (.fork (.fork (leaf 4588003) (.fork (leaf 4276489) (leaf 109411541508227))) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 4440477) (leaf 57072417))))) :=
  ⟨⟨⟨(endC h 55 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66526963769429) (.fork (leaf 136904835670185) (leaf 56154801))) (.fork (leaf 45099130993) (.fork (leaf 443375084243) (leaf 62127843434573)))) (.fork (.fork (leaf 57990033) (.fork (leaf 4489645) (leaf 1257824460501553204927940493436))) (.fork (leaf 4522453) (.fork (leaf 53286355050) (leaf 55630449))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),⟨(incC true 8 16 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 29 8 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 66524279136309) (leaf 4489713))) (.fork (leaf 97318390276241) (.fork (leaf 67626072694811) (leaf 119311307448473)))) (.fork (.fork (leaf 61029808201775) (.fork (leaf 4211019) (leaf 127008827564131))) (.fork (leaf 447939044063) (.fork (leaf 4325753) (leaf 4440571))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 11 22 4 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4292989) (.fork (leaf 4555237) (leaf 454113813233))) (.fork (leaf 42334217674757) (.fork (leaf 92919001325703) (leaf 130306155323469)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 4424089) (leaf 461630923525))) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 140200686117047) (leaf 445120127705))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53331750395921) (.fork (leaf 58219437) (leaf 53332287348821))) (.fork (leaf 457335431929) (.fork (leaf 649) (leaf 4374841)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 577) (leaf 4563499))) (.fork (leaf 34636696870927) (.fork (leaf 56875785) (leaf 46734412161093))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel)),⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 17 35 8 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel)),⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133606435217507) (.fork (leaf 990414902064898750246649167888) (leaf 55040553))) (.fork (leaf 137996964618331) (.fork (leaf 1049843277800703140339202981928) (leaf 58384737)))) (.fork (.fork (leaf 4342101) (.fork (leaf 138005018534011) (leaf 97318389293101))) (.fork (leaf 125908377215173) (.fork (leaf 65427854876743) (leaf 117110136348821))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 121510330736797) (.fork (leaf 4260209) (leaf 62125695688749))) (.fork (leaf 86322064891931) (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605)))) (.fork (.fork (leaf 4366867) (.fork (leaf 69823216607263) (leaf 124806046703747))) (.fork (leaf 58039191) (.fork (leaf 4268551) (leaf 119311441272983))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 29 11 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 643) (.fork (leaf 53762445) (leaf 138005287166179))) (.fork (leaf 57629541) (.fork (leaf 99509896421429) (leaf 18144022454287)))) (.fork (.fork (leaf 4506057) (.fork (leaf 140203907735783) (leaf 464584073995))) (.fork (leaf 47380054034) (.fork (leaf 125909316690019) (leaf 54843921))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 27 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩,⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 737863646672391243276268879882) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))) (.fork (leaf 62129454243913) (.fork (leaf 135805726941411) (leaf 118207768879239)))) (.fork (.fork (leaf 633) (.fork (leaf 110512261243017) (leaf 437468783299))) (.fork (leaf 112713163448397) (.fork (leaf 66528305913909) (leaf 57432909))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4276569) (.fork (leaf 99517815234611) (leaf 89619258433539))) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 62129856897071) (leaf 132507057823917)))) (.fork (.fork (leaf 87421711769627) (.fork (leaf 56515293) (leaf 4260113))) (.fork (leaf 54499815) (.fork (leaf 7129) (leaf 136904835899561))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),⟨(monoC true 21 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 10 4 (by decide)),⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 871577492225609516479219892256) (leaf 473711993635))) (.fork (leaf 56924943) (.fork (leaf 4489665) (leaf 49259331630)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4456849) (leaf 140204577906811))) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 4555257) (leaf 4473257))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨(monoC true 23 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 841863304062557165278745624596)) (.fork (leaf 4588025) (.fork (leaf 4211067) (leaf 4522433)))) (.fork (.fork (leaf 4309349) (.fork (leaf 46734412128261) (leaf 4440547))) (.fork (leaf 4489617) (.fork (leaf 39729766433) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 466329117457) (.fork (leaf 16084282273381965851) (leaf 128108474212521))) (.fork (leaf 56007327) (.fork (leaf 136902151184565) (leaf 871577492225609516479488327712)))) (.fork (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 57842559))) (.fork (leaf 130303738880045) (.fork (leaf 52615184480) (leaf 42548682827)))))) (.fork (.fork (.fork (.fork (leaf 130306960629837) (.fork (leaf 68727329300533) (leaf 136903762043033))) (.fork (leaf 107211444477955) (.fork (leaf 69826572574799) (leaf 139104396091565)))) (.fork (.fork (leaf 86322065858587) (.fork (leaf 54516201) (leaf 132505178595529))) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 72018749857795) (leaf 138005018271867))))) (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 65427854876711) (leaf 51004375112))) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 52232641437727) (leaf 41206341687)))) (.fork (.fork (leaf 4292977) (.fork (leaf 112706183602189) (leaf 59930162339885))) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 103915996946589))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (.fork (leaf 475457037097) (leaf 4588029))) (.fork (leaf 54225993848) (.fork (leaf 55794309) (leaf 43433863667727)))) (.fork (.fork (leaf 4407735) (.fork (leaf 43219853397) (leaf 772530199529286403885239697432))) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 138005018599635) (leaf 106113677893777))))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 38118957065) (leaf 34636831121435))) (.fork (leaf 4538825) (.fork (leaf 120409073868827) (leaf 56728311)))) (.fork (.fork (leaf 4399639) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (leaf 95119231787051) (.fork (leaf 1247920940039696207939779362936) (leaf 58384713)))))) (.fork (.fork (.fork (.fork (leaf 4440491) (.fork (leaf 53332555800661) (leaf 139105066770555))) (.fork (leaf 4391291) (.fork (leaf 452503003883) (leaf 69825498701911)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 911196409186092210184163819568) (leaf 4506095))) (.fork (leaf 4489629) (.fork (leaf 467537224469) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 673) (.fork (leaf 44535523155985) (leaf 4506029))) (.fork (leaf 113812943986823) (.fork (leaf 455724622579) (leaf 25840603766799)))) (.fork (.fork (leaf 42817151055) (.fork (leaf 4506097) (leaf 470893077275))) (.fork (leaf 132503030833321) (.fork (leaf 67626072629275) (leaf 136903762026649)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 107213323526147) (.fork (leaf 4563499) (leaf 54696447))) (.fork (leaf 132505178579145) (.fork (leaf 4489723) (leaf 4374829)))) (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 4325757) (leaf 51809779796))) (.fork (leaf 56630687899719) (.fork (leaf 4588005) (leaf 55450203))))) (.fork (.fork (.fork (leaf 110511187370119) (.fork (leaf 114912723574861) (leaf 57285435))) (.fork (leaf 62125695672337) (.fork (leaf 119311441764505) (leaf 4456857)))) (.fork (.fork (leaf 56367819) (.fork (leaf 124801751244899) (leaf 62127843418129))) (.fork (leaf 100616656707719) (.fork (leaf 476933612333) (leaf 128108608430249)))))) (.fork (.fork (.fork (.fork (leaf 43756789853) (.fork (leaf 94018647187587) (leaf 53926305))) (.fork (leaf 139104664330421) (.fork (leaf 52228882915343) (leaf 1109271653573455062324326170688)))) (.fork (.fork (leaf 48453926946) (.fork (leaf 55530505183301) (leaf 129207851573347))) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 450892194535) (leaf 4374827))))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 4571561) (leaf 841863304062557166928214507540))) (.fork (leaf 139105067229307) (.fork (leaf 1153833264669805403740172337234) (leaf 4571585)))) (.fork (.fork (leaf 49796268086) (.fork (leaf 4538769) (leaf 4227337))) (.fork (leaf 134702591025205) (.fork (leaf 40132468775) (leaf 109411004637315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183635021) (.fork (leaf 1020129090227928585098253926428) (leaf 1163737993836125587323841855574))) (.fork (leaf 136905372803241) (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800)))) (.fork (.fork (leaf 44964896879) (.fork (leaf 4440533) (leaf 55614063))) (.fork (leaf 53565813) (.fork (leaf 57465681) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 16480603444543774819) (leaf 130307497500845))) (.fork (leaf 120407060602907) (.fork (leaf 56548065) (leaf 4374801)))) (.fork (.fork (leaf 54663675) (.fork (leaf 4276601) (leaf 72022507954179))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 4243837) (leaf 51407077454)))))) (.fork (.fork (.fork (.fork (leaf 4473317) (.fork (leaf 453979579121) (leaf 42334217707533))) (.fork (leaf 623) (.fork (leaf 92918464454791) (leaf 4358513)))) (.fork (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 461496689413) (leaf 42686259806))) (.fork (leaf 444985893593) (.fork (leaf 58203051) (leaf 457201197817))))) (.fork (.fork (.fork (leaf 4522423) (.fork (leaf 647) (leaf 55528894341157))) (.fork (leaf 69826975162455) (.fork (leaf 136905641205941) (leaf 106113677861009)))) (.fork (.fork (leaf 57662313) (.fork (leaf 4530727) (leaf 464852542219))) (.fork (leaf 99515801968661) (.fork (leaf 54430859288579) (leaf 990414902064898750246514917392))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 58384725) (leaf 4276565)))) (.fork (.fork (leaf 140204578660475) (.fork (leaf 4522451) (leaf 117111747322053))) (.fork (leaf 61029808365639) (.fork (leaf 50601672770) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 4972718) (leaf 911196409186092210184164016208))) (.fork (leaf 4571549) (.fork (leaf 57105189) (leaf 4407767)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 15940171481205268579) (leaf 56187573))) (.fork (leaf 138001260109979) (.fork (leaf 4325729) (leaf 45636067449)))))) (.fork (.fork (.fork (.fork (leaf 58022805) (.fork (leaf 4235779) (leaf 4489725))) (.fork (leaf 4211071) (.fork (leaf 53823291506) (leaf 641)))) (.fork (.fork (leaf 128106594902153) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (leaf 88521223381137) (.fork (leaf 57613155) (leaf 132503030833297))))) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 4456905) (leaf 464449839883))) (.fork (leaf 129207986053219) (.fork (leaf 448207512287) (leaf 137997098901619)))) (.fork (.fork (leaf 4588027) (.fork (leaf 1158785629363652716749034520660) (leaf 52212482138))) (.fork (leaf 631) (.fork (leaf 437334549187) (leaf 121509793800269))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (.fork (leaf 1228113899115946189564484649072) (leaf 76425118900227))) (.fork (leaf 69826572574823) (.fork (leaf 16516663028424859803) (leaf 4260169)))) (.fork (.fork (leaf 4538777) (.fork (leaf 124801482776611) (leaf 132505178595533))) (.fork (leaf 58399683) (.fork (leaf 11545476112387) (leaf 53332287348809))))) (.fork (.fork (.fork (leaf 140204578824383) (.fork (leaf 747768376060085868192602570766) (leaf 132506789388457))) (.fork (leaf 112711552868493) (.fork (leaf 473577759523) (leaf 101716972740661)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 1223161534422098876556561989742) (leaf 56908557))) (.fork (leaf 48856629288) (.fork (leaf 46734143692805) (leaf 55073325)))))) (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 4497955) (leaf 4424105))) (.fork (leaf 58384761) (.fork (leaf 4555177) (leaf 140204713140347)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4555201) (leaf 55530505150469))) (.fork (leaf 4473315) (.fork (leaf 4506001) (leaf 101716973494325))))) (.fork (.fork (.fork (leaf 593) (.fork (leaf 138003407855771) (leaf 91818818592899))) (.fork (leaf 4432411) (.fork (leaf 16079778123998781467) (leaf 136905372803273)))) (.fork (.fork (leaf 101716973658265) (.fork (leaf 871577492225609516479488393248) (leaf 665))) (.fork (leaf 473846227747) (.fork (leaf 1059748007188411278803332268172) (leaf 66527500755017)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52883652708) (.fork (leaf 455456154355) (leaf 635))) (.fork (leaf 68727329169461) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295)))) (.fork (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 69826572574767) (leaf 132507057627309))) (.fork (leaf 56531679) (.fork (leaf 1104319288879598739917588643902) (leaf 72019286728707))))) (.fork (.fork (.fork (leaf 138004481663099) (.fork (leaf 940910596906454227163330347068) (leaf 55401045))) (.fork (leaf 24740152582149) (.fork (leaf 4522421) (leaf 615)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 114912724033613) (leaf 4309361))) (.fork (leaf 68726792233005) (.fork (leaf 16516627844052246619) (leaf 1010224360840251973481320841240)))))) (.fork (.fork (.fork (.fork (leaf 139100905971885) (.fork (leaf 124801482793059) (leaf 5014110))) (.fork (leaf 54303183) (.fork (leaf 53331750395977) (leaf 99517413531813)))) (.fork (.fork (leaf 58186665) (.fork (leaf 4325759) (leaf 54494462076))) (.fork (leaf 457066963705) (.fork (leaf 645) (leaf 827006209981051255601953816590))))) (.fork (.fork (.fork (leaf 138005018599603) (.fork (leaf 57645927) (leaf 68725718556749))) (.fork (leaf 569) (.fork (leaf 99509627953173) (leaf 52229017165851)))) (.fork (.fork (leaf 4587977) (.fork (leaf 464718308107) (leaf 46732801122309))) (.fork (leaf 129208120270947) (.fork (leaf 54876693) (leaf 4210987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178546321) (.fork (leaf 137997233119347) (leaf 48934106603603))) (.fork (leaf 58384717) (.fork (leaf 4489643) (leaf 140204578857083)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 55253571) (leaf 4342025))) (.fork (leaf 53332690001951) (.fork (leaf 911196408632676376074215096368) (leaf 4522397))))) (.fork (.fork (.fork (leaf 57088803) (.fork (leaf 66526426865737) (leaf 67627146567723))) (.fork (leaf 56171187) (.fork (leaf 45501833335) (leaf 443509318355)))) (.fork (.fork (leaf 58006419) (.fork (leaf 4555181) (leaf 4440573))) (.fork (leaf 4587989) (.fork (leaf 43432789811215) (leaf 639)))))) (.fork (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 106114751766673) (leaf 53332555767885))) (.fork (leaf 16480616639220310139) (.fork (leaf 45631544647683) (leaf 46843117578)))) (.fork (.fork (leaf 448073278175) (.fork (leaf 114912724066449) (leaf 58384685))) (.fork (leaf 130304007577645) (.fork (leaf 1158785629363639204299945443412) (leaf 4358525))))) (.fork (.fork (.fork (leaf 51944013910) (.fork (leaf 454248047345) (leaf 110512261111943))) (.fork (leaf 67627683438675) (.fork (leaf 822024830477183337389646970892) (leaf 138004616012003)))) (.fork (.fork (leaf 4473241) (.fork (leaf 461765157637) (leaf 124802288115811))) (.fork (leaf 114912858317001) (.fork (leaf 62128917192777) (leaf 58383297)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578889919) (leaf 136905372803301)) (.fork (leaf 55958169) (.fork (leaf 101717107974313) (leaf 653)))) (.fork (.fork (leaf 53942691) (.fork (leaf 134705544077493) (leaf 653673446877058986333161201670))) (.fork (leaf 99513654485013) (.fork (leaf 4596271) (leaf 52231030431771))))) (.fork (.fork (.fork (leaf 56892171) (.fork (leaf 1109271653573455062324326301760) (leaf 42336097181701))) (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 137996964552795)))) (.fork (.fork (leaf 4391251) (.fork (leaf 4456953) (leaf 1049843277800734667185996464168))) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771)))))) (.fork (.fork (.fork (.fork (leaf 95115071070253) (.fork (leaf 4596271) (leaf 61029942616163))) (.fork (leaf 4555235) (.fork (leaf 4571537) (leaf 452368769771)))) (.fork (.fork (leaf 4260105) (.fork (leaf 599) (leaf 91819355463811))) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 4456943) (leaf 53332287332425))))) (.fork (.fork (.fork (leaf 4210991) (.fork (leaf 85218258313243) (leaf 132506789159081))) (.fork (leaf 56138415) (.fork (leaf 136901614280857) (leaf 871577492225609516479488393296)))) (.fork (.fork (leaf 671) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (leaf 4473301) (.fork (leaf 455590388467) (leaf 5218380))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53582199) (.fork (leaf 4456945) (leaf 470758843163))) (.fork (leaf 106114751766697) (.fork (leaf 67626341195803) (leaf 16476099295160590435)))) (.fork (.fork (leaf 44535523156043) (.fork (leaf 139104127393965) (leaf 463241732871))) (.fork (leaf 125909315919971) (.fork (leaf 54680061) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 4506085) (leaf 55433817))) (.fork (leaf 110510650499207) (.fork (leaf 435857973953) (leaf 121510062301261)))) (.fork (.fork (leaf 4391281) (.fork (leaf 57269049) (leaf 851768033450220264447797690392))) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 56351433) (leaf 62128917192781)))))) (.fork (.fork (.fork (.fork (leaf 476799378221) (.fork (leaf 136904835915977) (leaf 55827081))) (.fork (leaf 4555191) (.fork (leaf 43488321625) (leaf 69826975162423)))) (.fork (.fork (leaf 472369652513) (.fork (leaf 4522419) (leaf 38655893521))) (.fork (leaf 99513654550581) (.fork (leaf 1109271653573446052925511303232) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 55024167) (.fork (leaf 1247920940039705221737177612408) (leaf 4571563))) (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 452771472107) (leaf 69825498701855))) (.fork (leaf 139103053717709) (.fork (leaf 53002939) (leaf 4227441)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 467805692693) (.fork (leaf 66526963769417) (leaf 26941189365777))) (.fork (leaf 62129722466349) (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208)))) (.fork (.fork (leaf 460288582399) (.fork (leaf 681) (leaf 475322802985))) (.fork (leaf 4522493) (.fork (leaf 4235779) (leaf 55777923))))) (.fork (.fork (.fork (leaf 43085619283) (.fork (leaf 53746059) (leaf 54428711542787))) (.fork (leaf 138005152948451) (.fork (leaf 106113677893785) (leaf 40133315338245)))) (.fork (.fork (leaf 68725987057741) (.fork (leaf 136903761928345) (leaf 56711925))) (.fork (leaf 47245819920) (.fork (leaf 133606032564323) (leaf 132505178579089)))))) (.fork (.fork (.fork (.fork (leaf 137997098901611) (.fork (leaf 66528037642343) (leaf 100615582834823))) (.fork (leaf 42414448713) (.fork (leaf 130305886822477) (leaf 66528306044981)))) (.fork (.fork (leaf 4243789) (.fork (leaf 1228113899115955196763739390064) (leaf 80823165411331))) (.fork (leaf 16512158879041675419) (.fork (leaf 138004481728683) (leaf 4571545))))) (.fork (.fork (.fork (leaf 56498907) (.fork (leaf 124802288148579) (leaf 54483429))) (.fork (leaf 478410187567) (.fork (leaf 37933755179011) (leaf 66526963769431)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 55990941) (leaf 106115288703145))) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 112711552966797) (leaf 57826173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91818415939715) (.fork (leaf 121506840682651) (leaf 466194883345))) (.fork (leaf 4456897) (.fork (leaf 4243813) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 4424081) (.fork (leaf 451160662759) (leaf 139105066262651))) (.fork (leaf 4522489) (.fork (leaf 4456873) (leaf 58384765))))) (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 470624609051) (leaf 1129071441200555326253214793800))) (.fork (leaf 62129856700463) (.fork (leaf 817101480593356630685620125706) (leaf 102814874558491)))) (.fork (.fork (leaf 463107498759) (.fork (leaf 4260217) (leaf 58384657))) (.fork (leaf 72020360470531) (.fork (leaf 138004481400955) (leaf 4243757)))))) (.fork (.fork (.fork (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 41743278143))) (.fork (leaf 84122371432583) (.fork (leaf 53188935) (leaf 4334095)))) (.fork (.fork (leaf 57252663) (.fork (leaf 4587991) (leaf 16512123694669062235))) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 56335047) (leaf 124801751228515))))) (.fork (.fork (.fork (leaf 5014111) (.fork (leaf 54319569) (leaf 62127843418185))) (.fork (leaf 125906229502117) (.fork (leaf 476665144109) (leaf 54628696190)))) (.fork (.fork (leaf 55810695) (.fork (leaf 43354087511) (leaf 29140078338053))) (.fork (leaf 139104933028021) (.fork (leaf 472235418401) (leaf 99513654517813))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133606166782051) (.fork (leaf 54893079) (leaf 137997233119339))) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 58384719) (leaf 4506027)))) (.fork (.fork (leaf 4243797) (.fork (leaf 140204578791547) (leaf 124808731320451))) (.fork (leaf 50467438656) (.fork (leaf 116008879808643) (leaf 452637237995))))) (.fork (.fork (.fork (leaf 4374793) (.fork (leaf 4972590) (leaf 53328528793617))) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 4538781) (leaf 467671458581)))) (.fork (.fork (leaf 460154348287) (.fork (leaf 138001528610971) (leaf 679))) (.fork (leaf 4571565) (.fork (leaf 4465183) (leaf 945862961526514563876414799934)))))) (.fork (.fork (.fork (.fork (leaf 118210990497927) (.fork (leaf 53689057392) (leaf 455858856691))) (.fork (leaf 43433863553039) (.fork (leaf 42951385169) (leaf 119310501748873)))) (.fork (.fork (leaf 4555249) (.fork (leaf 132504104607917) (leaf 16476112489837125755))) (.fork (leaf 4456895) (.fork (leaf 127008962797667) (leaf 137997233135739))))) (.fork (.fork (.fork (leaf 58384687) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293))) (.fork (leaf 42280214599) (.fork (leaf 92919001391241) (leaf 53332555735117)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 4522393) (leaf 124801482776643))) (.fork (leaf 127004935774343) (.fork (leaf 478275953455) (leaf 132506789388489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55974555) (.fork (leaf 101717107974297) (leaf 95118293082253))) (.fork (leaf 57809787) (.fork (leaf 78624276406403) (leaf 88521223397525)))) (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (leaf 451026428647) (.fork (leaf 4473337) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (leaf 58384753) (.fork (leaf 4407723) (leaf 841863304062557166928214507588))) (.fork (leaf 139105067032699) (.fork (leaf 65427989127267) (leaf 50064736314)))) (.fork (.fork (leaf 4588003) (.fork (leaf 4276489) (leaf 109411541508227))) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 4440477) (leaf 57072417)))))) (.fork (.fork (.fork (.fork (leaf 66526963769429) (.fork (leaf 136904835670185) (leaf 56154801))) (.fork (leaf 45099130993) (.fork (leaf 443375084243) (leaf 62127843434573)))) (.fork (.fork (leaf 57990033) (.fork (leaf 4489645) (leaf 1257824460501553204927940493436))) (.fork (leaf 4522453) (.fork (leaf 53286355050) (leaf 55630449))))) (.fork (.fork (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 66524279136309) (leaf 4489713))) (.fork (leaf 97318390276241) (.fork (leaf 67626072694811) (leaf 119311307448473)))) (.fork (.fork (leaf 61029808201775) (.fork (leaf 4211019) (leaf 127008827564131))) (.fork (leaf 447939044063) (.fork (leaf 4325753) (leaf 4440571)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292989) (.fork (leaf 4555237) (leaf 454113813233))) (.fork (leaf 42334217674757) (.fork (leaf 92919001325703) (leaf 130306155323469)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 4424089) (leaf 461630923525))) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 140200686117047) (leaf 445120127705))))) (.fork (.fork (.fork (leaf 53331750395921) (.fork (leaf 58219437) (leaf 53332287348821))) (.fork (leaf 457335431929) (.fork (leaf 649) (leaf 4374841)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 577) (leaf 4563499))) (.fork (leaf 34636696870927) (.fork (leaf 56875785) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 133606435217507) (.fork (leaf 990414902064898750246649167888) (leaf 55040553))) (.fork (leaf 137996964618331) (.fork (leaf 1049843277800703140339202981928) (leaf 58384737)))) (.fork (.fork (leaf 4342101) (.fork (leaf 138005018534011) (leaf 97318389293101))) (.fork (leaf 125908377215173) (.fork (leaf 65427854876743) (leaf 117110136348821))))) (.fork (.fork (.fork (leaf 121510330736797) (.fork (leaf 4260209) (leaf 62125695688749))) (.fork (leaf 86322064891931) (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605)))) (.fork (.fork (leaf 4366867) (.fork (leaf 69823216607263) (leaf 124806046703747))) (.fork (leaf 58039191) (.fork (leaf 4268551) (leaf 119311441272983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (.fork (leaf 53762445) (leaf 138005287166179))) (.fork (leaf 57629541) (.fork (leaf 99509896421429) (leaf 18144022454287)))) (.fork (.fork (leaf 4506057) (.fork (leaf 140203907735783) (leaf 464584073995))) (.fork (leaf 47380054034) (.fork (leaf 125909316690019) (leaf 54843921))))) (.fork (.fork (.fork (leaf 737863646672391243276268879882) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))) (.fork (leaf 62129454243913) (.fork (leaf 135805726941411) (leaf 118207768879239)))) (.fork (.fork (leaf 633) (.fork (leaf 110512261243017) (leaf 437468783299))) (.fork (leaf 112713163448397) (.fork (leaf 66528305913909) (leaf 57432909)))))) (.fork (.fork (.fork (.fork (leaf 4276569) (.fork (leaf 99517815234611) (leaf 89619258433539))) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 62129856897071) (leaf 132507057823917)))) (.fork (.fork (leaf 87421711769627) (.fork (leaf 56515293) (leaf 4260113))) (.fork (leaf 54499815) (.fork (leaf 7129) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 871577492225609516479219892256) (leaf 473711993635))) (.fork (leaf 56924943) (.fork (leaf 4489665) (leaf 49259331630)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4456849) (leaf 140204577906811))) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 4555257) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [3961659608259595000986059673640,147384471648,109803245665,36775956587,38923702380,43219193965,44830003310,49125494895,51273240688,53420986481,53957922930,55568732276,56105668725,56642605174,57179541623,57716478072,58253414521,59327287418,62548906107,64159715452,64696651901,66307461246,66844397695,127989809984170758277,15624128417435792,1038482444534174224814228,303476245283290184458277044,1761687081145,146312695995,150605435069,148996395198,147384996031,117857095874,133426352323,37971087502987729356439623719227591,103009051139467647226064,281815159004974887521045105129060307154,244597424051107799771622916636940865748,252573684006177816238196290913606439125,8153984033592630577723019480,281815158975264327168581929053797486809,148461097178,150606221533,1840079802590,15324652449206509,1797660381424,15320253865824497,150605697277,148997968126,126769088193474859264,1846523040002,1834710438149,15223485031092494,14634074856263951,145239019793,281811021314183953288591506789509632274,337644682622688423273093138116352282902,121467801659600867607,15421421283807513,148459786527,90882677945258400215863650326554063069792228908060639396839875500151072,123125328636371276065,15131114779873570,126764729727234609445,4721985020816235739213540194724495855915,3268289863133344097525284802860,70581075010332554258768285503793,4615343940339763719919879950655,148995608896,133428318533,15025548778312006,148458737994,1393964740100260887103775631151765384991057,311059716959742275538589418610991173973,122296565148254540119,135573836121,302758885973136479695930529581012920197516988765,127161046494980149599,1051739115552189626388832,8398524109233535368553402721,8345329897430965788102201698,8015285767888661174575796579,126372767029025149284,8371927150906203168004215141,8068479389395420396321345894,8121673306050084797419721063,8148270264377416997968908648,27585295333006009325259093646643561,128386126751916298620,8451413137669663191098036607,90989004122520579011121121537226811674958311461249,1041729071504341245628806,121503834854666342792,126764681347112178057,123918058929422537099,8451413137669733559842214285,244591987919667144500475095206665294222,121936281575574475151,150607008144,3367337155829698736964179202449,90989004122520579011160741663113041916900956967314,69235813985132034476676201386396,20402606496,1870148243873,41945271053836209382297112546185635,69235813985132070505473220350373,70581075010332608579074835452329,225985960004830868458990729612585734570,15623750214062509,271179793743935201531046476141237637557,120674974606304743864,69235813991036703948119510979005,140939792831,4736615763168766612058005986942802563521,4692738435204877347167925724912848835010,14730843690865091,135576195524,69235815202176403069772645077446,69235818830280045900932190638537,549169008486529847832570688017600980,147387617749,43893531317140859200334999466349015,297767842154857184562459473043582357976,281815078043705989663732045959830704602,15623756119839195,121900248380509000156,244597423456874819511909412645270720992,76006292801014731719675900597247140372899712733666,46710264291,148457951716,127596536656289436137,2047303558353575475705379100190985248477674,1038482426519775446143469,244597423605445758851427121000583959022,2635308834400125780231226743732519950225904,1785849221617,122296560900822831602,1051739561584473791107571,4646336825053666954309271387596708221429,69233819019937462108220895072767]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 21988653958776871376270088076321272398425413762289944678543369873115428002273416698422216915003101618335910664320670173685420601288642562945467673929131846853066553333071619653946302713577599151445350244229239048031642104950115338911295298774903528512201974475130944440033368113408300132516688908836837803891215799820192078144626348745989519776836857335122146747910991286232970183021077562281310091669270709697903874625533168286546482271614465534096938936605628342111610295307908691784214467884238256878414972424482868564755166936485996300064645728860910143013871648443901391896636194034045290227595297866153921458322898442383535929992486641643055768584011143975303761346012363017206237136559052496538820232161382576747808612940596253463110764626164890833050152768435034477083471514551164138445978207826355835120643216715800525409593275609945086008652247278599134646940198237227526263191877684196665517433372870521984682237457966864869234069535635961706114073842513199699645551811036964767136123022706757963874847066287855791248855695468442397937542408706368758920913041672596980527461076165092727169587727911853949476835789272848501990312318494578950509703551206447614546399367129615782770173059967772931349880321155603998052121436533882016132669090480655246425865298756159248794559693107267303966787075931999860228135013303670536589098747901329632336920435652603581946580547639658009386091875202549242962672290366923119734943576875306273801506000194271927607416500772376407550588632156407175252202448522773830163453414989238361282048540203224054386309627297920316943714474699499146519546653752476170247523175391561877507694067791796572205324810819991586075416532787815669446191355492737348037314691981986958161095929366837623324506201780283050399804832143656737554598450004816733752976034843486217665319244864065227291503318103451957279445835688697772431049240195181511259362466944978263933356419646359904124855886755135375134470748723225818040661609178155282462344937683616789541867174472627184951515584774796399928769810684237565866688887625827538307666147101807473781104342628439828514440432958297335566358150959458958428714582952730540558416416365984503128454659659695942344152420843324096970461864460855048969731880128354321208333416040459489746289407667994279932917023261269791452591579340561598626381909455681220069810517211506512811919391615167612893141422236327126625259022653990196963169297921617001478810047530287575735864395186866203231664129241567962184548784434937683087670929791066562512858024308045323695785235848676834716238586594723354371081698675981945163062461425112459761632860371192770186094762056178096637499124577974202430473763715960535778503824019628183813086213191678202001665564032454881128630089403040960968717145124179336617521105596993082062792030311349321114751131502389531194261474088437328005028720517443719197196018307358354574419881559144111785854033530712222770408543210578115687838177248510198187764170274755191215560834721715719927943535485764520226966759399047848667116383618775427016183092494308599203971132334963248543612264739427736738372688328181916537039096250604245258161137279741744647084913842586922985755610558881130974300148580512713756559190880207068982427333577155826566787042102191132173677224845906850673211070817247492243731940350855827691588186015453188382506830375668756317200418207433967450400537773288983248994689604946702916533863143719547657819357571614662023944113355735720506565122914492577162800381081034876074816580246563323116086882663823161752188026413582669293056777576460315109753642)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1038482372476579113144843,1845986103820,42269611266746657269405941041074702,271180036934751020713509114522490376722,11169770107251326285539671835150819650293544175906856366307442528800,233962301564917945434110957298710516268,4991683760158820886944415486509,128386078372599271986,11419359164859529434992665912137157039306674776,9833197860365142662722582444608522269206364668666198790754,124314375698778886757,3961699507091521129016755229288,123918058931033346666,4912455596463784758257938600555,297767842154853557047076794422966358637,303467979844908465599124082,29857420400348812579478538015904372,27585869709377320450984302746440311,249909548939914125583305533325630411384,37971156855437289494456716139041402,244591987919674399236038446894653280891,297767842154857184562459473043582358140,3961659608259324778411347677821,2614616411533125878225601499774,4516285764802221305012859179647,3307908780684068547398021354113,2693854246634682870958395888259,3644650234838908665829292249733,3248480404358026903089244672646,3644650234838872628229737812615,3644650234838908665822849798792,3307908780684086572791647113865,3367337155829698736967937299082,4991683760158784831759117456011,4991683760158820886948710453900,4516266421989107470946063880846,4516285765982939033116906623631,4516285765982812925730270483088,4654951975344502349295367426705,4635142517454610866992379990674,4635142516864261006841076126355,4991675297235325671585865274004,4635142517454556817199781778070,4338039320564501984921908875927,3406956072347351475513652417176,3961620920271913868842934473370,3961659608259595000986596676251,4912455596463820795857493037724,4912455596463820787054957564573,4912455596463820795857494086302,27585315112239720600590357585597088,29856974738307892383682901658997409,11107018054345552226680508951688139331301642916,1810548298407,1834173502120,1881960845993,1894310384298,44461379309302662587322272380752555,44785977091124784314196519618745004,45434994447018386152554990564086445,45435113311025921607346067968168622,44461557650050641426996599906439855,43486734183713736334517103643923121,2874872264247390952104575085562689161171635,2853094192764450890442919110687055995638452,2918428407213271075427887035313955492238005,350936555694264008684753275828303762102,44217990394058842542234905365320376,44218049870799285927118155486925498,44218168734806821381909232891007676,139865789120,139866051265,2836760639152245844196677129530331121488579,42269789607494636109080268566762181,138791064262,138791981767,343625801717446971383782336996761866953,142551323340,2891205817859595998350817066719414035321550,144158528207,144158790352,43567685481380364176538565123379922,356912402521302773063167725355582362324,44542568424457712653901311507501782,148461032151,44867027501375695995801217406472921,148996068058,148998230747,45029286778204909359192795416761053,45029346254945352744076045538366175,140937302752,140939924193,140940972770,142014452451,125539552712201343718,126332283006326477543,69235813992955435547764557419242,124314472455802131181,558093268712135992523297119877665519,127989809983096886000,8615846824533484254498001649,123125280256248845043,20317609429279793727313143730333442799907540036141290230,36843219267795729181776880734129774940721914,554523564621892117937061686239761148,554523564621893003380777224298435326,306681002312338699365871049618577502850099811072,124710789224084607747,125539504332078912261,4586521565243464228630873813984763253512,125539552713275216650,4601143073207005451210001295472451392269,4586521565253371375722615702271308927760,127125013299914674962,127989761602974454547,119053577583770800917,66314175143901789397270967456536,66314182397456707098240155226906,120674974607915553564,4451598676104722037035680516110096110367,8100778310805555430850564898,543652193074331871110774166021542692,4480842665706300445919923415261466694438,36472992052585609469737219363277668569781034,3049092192575986951805936803254530428998444,2967424424514961720574726897470906058249007,2989202495997901782236382872346539223782194,3010980567480841843898038847222172389315381,3021869603222311874728866834659988972081976,281815159004980933183323050765439996732,281815159004980933183323050757386933053,2308629782568803804637782431802339120911166,281815159004980932740529128797249999679,281811264752620426047860531181550572352,40080557174451183692190109838807874,297767842154864438560189090580207244099,36186334530542978556260243550868293,297767842154864438560189097180766671686,26773998937976510772478590708945735,1393964742615279677956582763721224544424777,281815078043705991434781679190300431179,3005520094411442905564027346306787143684941,2983742022928502843902371371431153978151759,3016409130152912936394855333744603726451537,2983762629694529639861422054052716298441555,366887292624202845604939561667837629269,3005544026357473576047363135114132470993751,3049100169323353699370675084865398802060121,2983765954874533514385707160238499305460571,2967408469316297797656129390274429104001886,2967429076082324593615180072895991424291681,2967432401262328468139465179081774431310692,2836744687442572381413774947629590805648231,343619473387689757902320179812118106986,356911753345538916631358250414921552752,3010985219048204716938492022647257755358067,2880300830408452504737086897380857136714614,90989004122527890414204376580424069034048866063228,281811994919366157507995793282596868992,8207632574555172661975951406373918421694550921,659893331653958006471979160826178525357322985371863069931754394507,528804409456555926211287964400587660,69909253375505328485190044750735,8533844406189608695457747857,69691375927705657841269740213139,271180036964486970131713954655714939796,1051738321682768973370269,121467608145554379680,4601143073207005451210001302069521159076,8615847119681389467405226919,4269898485921682344,29856974733472189069246165476152234,37676168022460406878449888427387776514757547,2308641084900990620323822835560223750755244,1051739150345117590459310,8534839054684247048303481778,2967408471263488363485682428203099401065395,233962301564954213651421278132505646004,1017796322570415821774348220733730021187127873902842805,5394935110573593478519119002736637102734289342815338763192,70580908382810644895949970019259,2529137504554099244029602624450007126032148053726142,559878120758468183801602772959040452,1393962083591657975272665940582864705295302,36472992052585668895694808339989382037312455,559878120776602071095822210579633096,3644632099475280368362979759049,8425041082045989695397925834,565394975812547989158280073147683789,3010980567156293577258751758876491555902415,8424816769656296485252338640,8478009210553350222332924883,112692685562221422453917425194896618833640752834509375247127512,22068053988433535958433386604139481,22068053987224314990913578076607450,766340221607835545585900110838484698430331395510211550,1041729107541934894617567,1048517509358860717888480,69909257002875335211928843457506,29856974723800044138110248872809443,372869223916712185379254196086606140388,27585225986601521151303505958015973,308768000409546273543840592496211931698878583785,297767842154853557047076814216054707178,225978901399467791160198382917081764843,38803245693227757678422257506401452381606892,38803245693227757678422257308210083428471791,22068054025910384210657657361929200,2553625111140436626084665867637398958871537,2967432401262328474184094277154920304841714,2967432401262328474184832146917868686906355,364890610667323539171432352405479232500,613662988083073577086339528817298108046023111469798389,11419293827322253826093745420911149172354454519,4209305654149688762115236041720,29856974740725743986883362989511673,40242836246231324253244880063861755,297767842630237040423233960028995064828,4736714105253993813023297030399788979197,123917962174010102782,2836760639152245844197414999293279503553535]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 72166367075387881862758368421028497989114030426107552555410812525290120548342279561705154256787972384964060154881562393343621678955622489734643466158287054258377178727842209970484585085047371155458297541403524255273327782052106381735973257282895773126960697057292134939509099358875059277133091601994359893169028937964844521562472871133933409978165885902181564456092570899374114579077394341195294938871291560704293634739714570237479301906751774837784708156328036543421644856467808909921377961717713713371494836498474278050590127534634997866601940414518694983118183359025515236868388025359515051137466746051282672164661962312885364454669476437637389441971057373230403112077551871117713714340496226178130883420922371608554056294597323308902911060994360908297326197008389101799517002340863360622562344388163909426898881444148974704315376894079036521239378067741045985700133622668118407304395971912439851143086735527992276856989415093581697002420939680027003551245480570286509993833453963446265967945488360834493448446618205621716836219961899502341374431545735759715930960880356407833473143800809207061562222042279200432013940773238344274494356691011191344254397335093982824340218626522624089908772467721828492794979893165665981080244475304055810136363936108662900622946564840071366641764189683365833891411061264036816583102500934064981618468511799748964472580000809908559983663776868987536644739994296640819672123694601562404222110368757796826563833024444563405044880798880539698722587186189412874150886656827518752326761309723930935625005984751871480192792073068055697927765910311120490677141079644123464279078028725970823816581045248555867358363556777165477765526274420070756349553878698085834243477555195683520969650844319614148822379594297268488473817008827217287546330424536995034481806874054213630962196498759643203631230553957453839356315898277775938938596051887786117194513511889204189006047928189039101562720977229099671279682573525512664750116028188246165959269169059845293973352842373258714795295869261745356950242182507030381395772133861752200761091719971535288253058785768014122065774691283396800115871353967378309684625152720202185980971448002768866196695712637471756746036843090707265521701604105624110872376844063021089193826519508464509145763795312863114412219631415607233708960848553896903616189986928289533690872474951123543599819174092222260304682789556919465760074928103916962981566959019806856766267264956375845899271416711469922454522005723503610599566620106362167713517592927996794132127874434444603822980629880054587500959515519361152059107728139409060020025464692118368879360590799292004949842095198344523810720222806184059156708411900544351324336581167376092260282063602743806501261492618559647670993382021272542277111221644746459295020038782415877963335135213754086605068874960848366291495154557820539093033746421669964497302582389731935548695388624762492943881315332427482164610771389915026966633617164827139920265291876529255650385404382519436139773907905179792385971192289042405716695686227155035855954035895896986066313095301932944387903786159834857749393897568719038672890521820565370045723374074903690806929070560211923266483624508246049769171407632805341223195412342589949289480573461477777717723446900360742652388523506948549004126247973015324634957022097033310130208376631599609347166412143181263853216566251619115985101708716785522985451963801187330942930113901106819700001772729552331415612022965871475645832761856206942433731059383921984886912267991442561747431154313559036246614049583025005040510477520650515458557095923813035951297067206158982725909867208629343831178828376470277937974397534471485747923795705152102387734337106563887540154296384824262966247890287118749400935836906856633119619923580973637806980130259280584583752765358090342317219862908272514836236239195677658382392740026063139379095800932)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [23238743155935197955665223674300670464323130368,111085747517962432178375463102555456231118549840726582411826179,64551319513739737081937863480324,313862054662939795986257278021062068255519806477,40242836246230733993472114470327311,362234994718233369408034506071582577681,366887292782708737477606301156369896471,3021869602897763608088399082635996689437726,362231911494812392124038972763471189033,8615833542823565050775147578,658573107011887293368511523666604914882548658544055359,271180037251692689122361962511932855360,2521395088601176248318687021396449200154801662071880,173086936721102476723399191274286866193139825959482280023118,2308629783298970550369242567064440167208017,6106099851810110820508804674604603281848791119935264527457,2221485593217756065636497792787388205634679,173087194133193652385555768064888799612925465190351770358907,265863530837507261644136817027384251522,297767842154853557047076794422966359176,271177359656683338692977124710313366665,766322681000930857312115546702760507570898638725813389,302790409756199321482582093226342298154254308500,4480842665627072283405659060075736700058,22068222383337875112896821497042085,233962301257902770029094813657891574970,1860304876242477933442474120970384705082980071804731204418248390988079830870168763,281812643976286560061907439098766038208,32453915545923812704590622852650177,29856974723800339592255804840252613,124842825506661605348841729698996868351420330632731820802392156357146742958109131514582247,126446507240,637617001167834145900159624583708732914246935519171821,3410846320640411321415624369355987258137824787209221358820349718205683,90989004122527889765097938574527782651182913262854,4480842665567651161519960793686439204112,2967419105087613117273942953059006972073234,74910032724984567515392592784740554929069934613779,37212286064288032692953225855205247503406360,367550121552175152984178522314863154458,129097023540135711167787596732597213176779848810363716901576740017202848176773723986636266707281381008875820319,4601143073355558255924246935057416066368,2497266305552110165917420495691206671010538245428550,3644650234838350151290476467528,2047259024915835941527102356384795412043081,32453915510862602248077800548439371,29856974740725743986936139547645260,27585275504202649700521749582058830,3367343201196612512266693285200,281815158975264327168581900466495165777,38803245693227757678422257596473444929017173,40242836246231619887547615265854806,745381921771748464978691547244665941583890739371447640,218001829662727834747757170540064904537,367550365178822037176870511019734177114,24309140885626566414948164072607541318466508123,19781855449006860059432153504003561912835917044115150173,8424813521750158885031613790,2967431071953203042390838193902156728079711,2983764625565408088637080175058881602229600,130748342543648562656147387777214710346178309730704367941917042791023287016861862471363820458378302240313152865,1057562816840795300903287089633813809194054845481552498602216553903278177644009573960115431531372775739211936535906,307796251955655624590785868737170799366794745187,37572784662474458887204366086505833429833063,38312214258677607993025849657743033727030632,6242850098655195998223408347824985581975899037335076956621617764615643187254637,281815159173340778526134768148231230832,27585315107403574456169878897956209,281815889340086509986270030249277527410,231021390941082729021579376560260615331205036761060424665375739575980975348662515093389251006535027,232489882028278354703225953983252182409994396120180623444714330681358751410136705471530037441303924,29856974738309073029397391865189749,300704163040346180023261195068537083496918783350,2521466940747445184735869475533181681845990113252740,2967430403525418814597585341019595368928646,34400878286054996355003299541554567,36348613544293647046421249882330504,4912455596463226243725028267401,2693853041988778158984962545034,2047259024915835941528430521958102499759499,29856974733472189069246165207651724,29856974740725743986883362721011085,32453885830527166577005508574844302,22068044119972218252357406558819727,20771574463036098655009667813741968,1393962083348150193603015755314243566998929,20652850137244423377534848086632346714016516336043267474,126764632968600556947,69017936546041208619382311556500,26773998929514030035090420015404438,2967429076082324593615475382930757362554264,3010985219048204716938787332682023693620633,3005540701177430095905482099562093550933403,2814930727371564408624263551956179493164445,2923821084786264716932543426334345320830367,34401264523347253393620483181909409,80553385211664795711911521978771629424676099982355438952158627,1017796328190263517451947144930920323470850181652649381,1037271408925626921157256596389139018212523440934948592603695778105754607163886380292493372636348917129801285866925,1418091169582039409928548639903269593411019219286009037665965487,40242836260739172444787536024737201,8533844848983805534306932147,93025709043655674522577036281909196762384581065792955616323770612815286,8774372738023875192832267738593945904934403704822866515230727535418519730750643760796538247603554318917007824583235001,1060993964173473890747580846933637604517673120315413488642464678237754612094951108068069816202113291597995762095551,130748342543648829744168397032332477741436380426014535562328639489949913759358835006052171161490109693687862724,130748342543648562656147387777214710346178309730704367941929016874294751027647195231462836457520717079733441993,2308635767989037197265903167531726081889738,8774372737987174739315565688920965250432580352164670133827047246794916583517127290660438733587956713056720788903794129,64987074407568190938702355207634,2221506862813077259319000716537446445880788,766335836433808616187101139817072593343417685661455829,298742094925973870640249031757116514694334617046,69691375926674459633988532278747,8581056645086094164149018598070527033513311590087341039589145009028799900076869570414868617341515095177824456751027678,8774372738042225428067417006164884803034607377143895868388453200467392078378603526648589854002609779410818144028169696,1071090422119815332507854878723273844942869507970763427162790790240628078841733199653369929069519819405233974515170,8663554595559781666805415455377621871188576388906426624885497540764689656397044117683718306872619292839884414674638307,570245987636662149314018301001977189468848722970996152935604056644490959509677446893148704271685446655866348180323133747729894,313898260708782545712209878884870376852080661998,38483127532111263601981543096157936310261114988440472864939963834231607473688747623259518302354332170107675055599,129500679296550464465434164314828404401142161366669525301822523920220140672442554825744588326158360081680406000,69691375927707477293315879179765,38483127565710989117200770957689335947173487771681609595786709753268549181653299663513551788464795768394392638969,130763225648828166952895913916540267701039554501718041378926896853484411545751003354965282204585100999133337082,581401307109997444004516400987438005477664897150598038871587834158483947168904474513275213130837345675881040217814969717200379,3049084216640055236460821452539610069571069,588838186758888943196527828405419359089800005974504218938005174165094814453290401644829450427807196044303614354672434848830975]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 44174395098616998769846163066078471382476001224060096726249603557892297151915915444950257544493387397649190986256379059191931374038575046535875150555732401489011967119012629713806716980706441635869488277072747238825487173552068543528666153771659431903197094604320060464557899328292243962316224846017576066565823918573682648038129821622373428275263994239542700091857683364735733920041038178569443181676974718025092225254795890148710287961433640630612236684416504386200418099528150233223311030532482251188667306391908311774097274078593836055687516841873228587522472118521891254487515884238436846457058039137338928149181940758873808004806739077970047858433905224267558790128438429317446246045935267745338859106046597714650542523829214403880862419254445184953192526272776885689474804239215889187484912608202541904088016925965874576336938439824972302643289075223130044195704096031742561227350755034058243837050440089843875611506586980839381662364007944494453585275613507535035952386162387705954638660783995777832680184329827389373137107885573533892384697611712206166345503583577741615094298588928817754525192616922224708170549313479339639226780892838168663958256641812147809751328735997831761017929538221351256034577029958541336825167380501252229271450044548395918822350409199261039240547016389104119120935937203306824382357518582285445115356593677310647560448955013576366015118998876571209865239196599729257556153749985960952531874981576425998352662411415816273208116630595667547379949391817703350554541136109896306217094367360970236645990423739963841039287267027661390016585741219719645875859200800270225727904359870759963045536158738971336503622357819418013151696548247177223539454479748986285461980531233824894094582599030656799360130717624427867903757201865684621559636526488243506361018858688496024384691634264736802735355705491953735889963061574804275994381862417907739720780720957550883034740222282197080034993053148923419079080969026277722714490636515372454332728573041363453149884606286507536695574693772289234863621298928087822217492278152505436852026449939145636230088215151633958121752622875254534776227185173358094301581567211209172062090897332991565772402787105744972742924365762956352076428704643102880084752056912998081746066937683305775566575169549129331166408447891827964508905758034235494438719649581293062192849288290494564563853589670833967609056116569959425156784264743107332823010422132811606549180988911916491917655174172593930705960243988872749643380910210249266374753362035984553253629972023658629057317837123819210561865811076975572779160077468838963774855291892286589796290760145033444585218397388406970563837083964437794203299045848609726456172036860998654132478554199653808812703010463358463535953492469338967381385220711277345536149087674283903230539481415173068871626443814550136768338619899660572217534377608806350958543861748202277373314076730056523758497451540264571158076133504154564063445834769367045760646966183993136729538369504206071834930289260464369222762083446854378970100532831298302334866084781482215319565122094500813518957657827465596473399360810911088955743588336484171008010242246529820025670713488370413799564439122726868040658552553336432618453028592725135624661826779734425782892243377069225797442766039124313213401990878903452317735060032578325366715100423688008599606800022425018089881826175416183225931044885808702362707299240056939244814947907384519556023475103443945368518034327180100147872148)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [8774372737987174737128114625711816599382396429946544742724463378647114566347617039529859423050959688455208009881196033,2967427747260402916223941404964564476466691,24309140885626566414948165253199162035877811716,8774372737987156819170177203288079029538582101827638580793929565531442865076982019904841332501375980186831580756547080,2967432401262328468137103725624361966474762,89161948669902673846062434583161526142198214661646,2480176842891590819779808888967119020128072613598735,8207183557138646914501285392,2472506591164683164654126553410762443638145026201105,15606611363896135953358186715225876207613575437615148138564110515183205254942039826742553463188188827850258,3021868273832037004734225569171607451178515,2967423095124686850580085631982524537345556,3049090863185712081811295537766148908094997,8262797686615782008771679766,15606611363896131877794264337024343744256051874418363515325954552512699242094764055014729264290284286613015,38483127532111263601981543096157936310261114988440472864939954854765547712621218179819906093511459404058131011096,15960491033160224933612105974316334766644616950869253950546500414295232044994142874220257146669650361292313,124842825506661605348841728052086117620891949688925517918933874477851612776044820137350682,302790409734931267882000147081514529262862964251,37212286064125713933346909993214386425140764,2497266305541217140544584393113713969313226487338525,38483127565707434734648606254519570518787779160265155323459706857731443988145625690961932483067494569181781792286,1071090422117575040952995880749453221421233174368866763639879557507107656129525219058803743016988922218254906267179,44866601641539258293760081205138990,3451289536471875285792967158278383979812665387727286564490105255630402,29856974740725743986936139279144583,323717216609965317780793563924145526000985149561188132447865923108636437045639926046000976821550706715273013911607064621566958008369518232,40242836246231324685605836648912549,39516261793208656955663276846209170654417132514793473199202383191972221319047842534912228615911951503166916525695014250541595599410886,323717216609965317780793563924145526000985149561188132447865919489912549850309096698667717006846270114195537643724950716470306322136536792,4823762425928791132283114849390767902150528871434750146387009613065608588610653216597820044159116947779517635055721490017962530527,32453598575241921600385743707182816,135573313249,40242836246231619887554211526121187,297767842154857184562405401256725059300,233962301564917945138891001122389858022,200727545010051708318226468935083857640,2496984468690719038062409585368878395443673909270255,5437333711378062570549549995820,71880017319710966943214899189397289550486194474352201886608166440765132615296889101237654536359991691635778233963357771570,39516261793208656955663276846209170654417132514793473199202382750125625771229647893873491380037707431457524873759772098083984815265601,177965421886969884419192750916823483926746310331615146131797615308849176351586241103854942406560545302009329285492734893343091526374753181794562053964,323753438770236067370597499634124226241057931279190982874924582751225911435058030971794031339563295268594157829423244770700130577859843929,71887647764473437472784591553711408631563275110294388376983053163816151677459077525777760718277788311856559664393789478748,11419293824661607264947570722750860545943148384,22068984978580443959704120929195895,177965470666152462612274132352968355113709794443664701024814363963591354774866633930215128496664100633822954294986345974872233137647314043579861669788,177985472515003107511263258384665598413773169049254114735516831318185117402919160243088269210388394656549734701692732324926750519856742961809841035197,21724294664027691487736750651788418783418418338683233861682133877670689138150253570959050519744822363055862739828307490414459953709435821003741144,21724294664027691486382659940036779606981649500845716596668825364128943787969959284275027463368288097114034040158494649840231388631636817565816811,1458062059754675672691451850008584871612198152530976832175826480084796448313751465571211326939992622286685915836168807215092287322367375062821672123996159]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 169369695335338975072815903509988917531145874428115683376078784291682843963671353084590543320413804129497260948813026879337707814438751010412395157929792742222287991313035627342743056845644389077736247210933513166922149347874008664994717438300555377710049638209670182965967507686186322494532214857914319116716740329366868706811343053819546282471713972040097907621035939416266702470805136217784968717883857861996479939267335563228682140242061973758102161062605028281872997212985418348577756266822119132411627201681406926830801062616268030445136910487265312790149208899564298249748017468331164134310984543291670433114787402009813349125881219278771909912343222559787292434690190802292999550408732138889119918864011654729224160496838192305933454432376969198417284473896736872904070120213599509221940662563104389076693378212146590632293836626052920420721329931581859644420767048726550406535754178568538280583509818457711067428134113303413365777997516268545976046027736902687775102576233350208581407991763534898722096839691314097135234595654674070244178874209274048122128760141595485575328035568848773833372654926608455538757374738523481048198792685626219031391441347355883012265721006709988128004008240807824163326461848339228212892513858867401298483958525464953931077897444989339929018027265784661451885333870899419001105304036166476311960952920415511289038380721713342775819642063897532065026118274647624561164835124992294179003864750295452196615409892516440955680876500130287358180597627229771465186583587526758031850481876868250325149077986228690527284664808229427866321423537324726432298030927900516327406877520189655979125675358281264455911634718837906194713002478692151079729105676084045722693063615208703763998776252761420810493458585486103209975744031469248683289766639013194210550906111773814628645311471838011447973308085074449490618635338278728293237950449255603062666396030520107850134792431792921046886367668959589374473985015935381521679679003202355867998552925892983060886452990925615058489500754404240811775484618612809243544993437058296382010699272689221661966430297602026380814415272528217050765425220480068758930884935136590013233905683990520171196398074743978910316431639772227169397627426289412356099639137148612220490385741960933324356037617268308632622028046488126311996587874414652073818251034096608397571355651914096260690770531533408755309243378378853812506775205818828660221350355541013109362892463079406997063259616124231626692929116170973680021657534181645960149250421829844994479931177039390187640612817677646240575571151614230201293019669430146048737344662706237992894133263042509819220078684653833082573726874076557462857832758037230712991326970017584175492943079142272033399423356346969396732950124679845528081349975670900504344691815093004886837935578151471556364127022135741635726272984285115388464942106017444165530765192181719169108040211920962969507150049916606101031485173601598799131970713472055226673925743728400)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [329669314529127012267150834990901008569,372202663164069242732033835730715384003,8774372737987156819170177203278132139844151882392319769560485501450835366434809329194889981763396641435261837024270546,39516261793208868784545383011989464031122304869403325588719705322899772374399537404343752273059608455577192918228572424217211651070288,3010972587893620793226187621541508709357972,39516261793208656955663728206752475987626207659815933404699129045122267739706439406740623305935780638615612367752280603307609686120878,323751941528601076624491507464985579271482595101217198232835559037996000961866486625318085404131938765871197626722758107633133771498297855]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 422254406116051705800818711915255388014436424795373853371517566600973203754268606719856546392033609741926579398360536410724105127453706165951168423720327581578539199764477859997205634760958139264162932881872134013747045975927205672944323669186818725956987348238547756264345974230267691073388723664353888565297052603289377482919851652348384460178700591073866707946658217947923796185235431230107479951695961678677323368048523693793445097022598884979284117181083096093009038212463454049255524994934055085121611171747985516354152558130339744146795445215575999898136791219587104003964524331560927922907967627717389810079000971574296073177576617703886388492985365821170099767486250372497004561081328959819243372984363947301384598360447511186121556665215585386489964252854420573154217581764364595110096595101228436320040417601938665757876812214447630234416667295731047401654709901478950144560920787408910246908936208622894092994444719718204253896711387090776166617476652066129486975496611286561171599621052149507241121314159569396621205464026966788352954362007918072703475760571124168931625950291628965152904724789598220379602286780445527474388997601124342719767108560024156184849121974372716623997283692556982902255539609767097632922416427597949659163132165377717632345587414321057307109737950576096454490549632957877744137098110562505232052577939383794463691634317778598177218707512519829585169257008589153145916329219161092151799713711547171892891591215152397546088088007695017573409528433099856848074415130474182285237071241805169049273161199808680358841250849604617772347983340685970806841048305098726753678962535593802300983046401383650876151842175050230477794459024997539665638757800823669611543284226984034099157042130350889135894843254225213467464224337730366611680937407782229477685900043673782500820283143069204260291096769801230654818647994074659484222857772022451240778748005448413112855281393348850883410584521125040130596524922319628804658934668953326758650028820943296713194058868972289461984012908101028485081266330457012500841746361049041293884108349373982654220642422425571090856919464117869950026859734870832220935551713340601122553591790872005280514981460450731608932324583319285614464310933888085211126571128821262659094799707266397934644119669543528359170816370383402605973948102553780900514733088841028292140022746746740397620665804418000675211072444286385056016656274169531870540068473224358363024362135931731609184910988609958874629995979125100850855333339482125596023093696857867072743799532402668233706246729308562790453260120490026078498592611344633971098679285584473401403667054064757161509062223245083420592404184623663688657367241521562748652715559702362848325517986956813752483341686383448450092415188710541633529945882094636028173305408649692695488928198762169893607332944095498161640841)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4823762425928791132283114849390767902150528871434750146387009613035988702251606975570845334642155477547806717255961839475552786970,329669314529127012267150881179784616475,8497327381918776055166777625017628704509859732636403382073896004729119333783949968128304214184279464107356150556629541,1037271408925626100938234802759667378524188271826936585165159193151090947499908976560118672870377708312359902222895,8497327381973826746106080005460750018467640460398435696504441762435863542160745185418602029722893255232322950693755448,126620045034866467399686865571248459292503451150749094868793846820156739624723706796243630508331724696411281978,126620045034866968021648409534549020625715834639525954877666274160649695962600540128991860345960636328150407740,329669314529127011824483075406943394366,1037271408925631569065046760289478309779756065880349968088736477066919143467139178810760570784832591700991825517124,766318296094605451030053127822903878407445277968177742,22068222383337875347114789251258960,297767842154857184562405385863562271313,297767842154857184562405394659655293522,2967432401262328468134889683972356111702611,2439314162932590055935668003166453462211156,37971087513869094894774399753919061,22068222383337875347116988274514518,1071090422124295096199635865010361914432935470842760726121637353568660388968516940327102453427222496839861474007640,27585315118283906832701541470313051,362233777476504391001411351854187453020,233962301564954213651349196349211908703,69691372300930018442830211553888,1067783674161029210361786892202965376439420933555766859848965601369065603121428171708240948171847506690782724725345,315253781110015244790322747884331532567917736042132265433256583313047199130679180812986887954219581783972387743701602,2814966616771087183193542832953711172328035,2918412456315052476086408713612968708610660,130748342543648562656150372141599414408352702061520928362876927376338123092253749105409594520888316150597917285,8589247504806682855256201830,1067783674163269775322986490042994458408324546941900512784761364766749165869170630307669826038980365593500197165671,315253931471831549754737299788926231434393075634504008412105457706515688839968915461548725462836101295391476811930216,69691377136633296910143003400809,315254232103636858709805071028173161814609053762347853118732240513812276478107336686576371488118696334210584383953514,126539715953654786744004429798172541228522796347773510000627569339504322373736863364941037422795346236546746257755121589675455510818972605035,1071090422122055077250032682933831287223437952248885072660000919846874213720963257972115685067962797072550643997293,554506728604706362029141212902038126,570911791224741243513593725497481840,8262794439988825035890596465,24309206231140994810961018652428933074285664882,8663554595559765987497860505031836006528361569240154475150455275418195079983938821706021853352383021480626708327537269,38483127547789476163007240072852314386779869897374207343720135057794538057422401751944706196742783351600862829176,1785870989814090243561679597899646721170041,44137058832095888489216994376161920,291121297022968532131775440974873074579,21156323115841218981039385845138253768980385927399575654802759821108610647496041424790307559650919201921611470281279979756436,169549651181729795499984324533033703008268249502547972935485513630843713048799731633220916062210217407466249895088424222717482960008213779891867458473,1388951941232173806076888437107948335619594907386575456669900281747756820586470633338762120316933156000386084111821090123431105552031627186363206467689410,271180037053622282836773182719180676035,11196329936131805742503187652237235888390937547,91720067140719802919069472802616245098867533814735,4473794107603502903463546308673354951733117767289924407705952544039614131874141000439032131435344912300254413257136340144046054399]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 947102720875652170275763006212662879340260362547046262579713959615171916896836981888391281962848320004084484354896629401496759136182455225143271965386775351269249448961236432498121027447290302815333540723913977704764286611151497072202370487502429706816249166730614527102903815388014043074225281720511962637293456396487557766000584106304594929528229252444250765905642956599419556292963461905420711766256401796790106854522640931154644210643874814946152024391047674052814371702812646665529463787593283589505517704128545390316134934876929024221853121414624206386324654651691094740025923705566421372855996257595062892299218216827759950157608349336884127348378634490145454425433661144372966111658248814674105560392926041675438490305710720159530235266295500974279133658518326309672741156797865341916063031890115367464077436357191449446660353352153854891817887906917264621966688440008221726282508593168389002004851731957158063706299397732810469715240044404689753724650521719765088364322155150943606685807329778435050646685985884238453377672658359758030134286799895513538389089913372832644363450339312008976488633350435488481788600172334040279694277877725924279210890744170011573881808867566000245376803291091844123914611644007648066129456655144026612068899254035648665556867786520062761094125765695505372518328009649349359407791823153901118400474128862751044202383361752465970360886259870922983023262911918090774848748285603672633627720656337465894639022668099702170672659236179796716661483374352848087338256760670177562373236957121120109082321525727908333105837695242694317348868187340459184291823568190006916472516154666154608819028239804320784789035551722949122650399034619656081510228499102235258188977371869634287500413310888678950606641901047184131194272689776645610842307920208086980683563236479057899646059326163793636660117798919785291370109653666800986548590819315000914132853559171174571555864941828037354847362224263777622754100637255746342681568488045663628106871634203792180978233488986904977971202022565307175531529381629560604767799366507180503449257739236226305734255078251528563511011373537737646646402415109915388408377638144731271965532847783411760045054042562963024890126545795225026103207655125919466470829214723591505101002491378986115182488106975499953078466859595929509998180462388100092679302897926920418338908151199095483216486616307923532825346103614846475837924653307886839517988038850310247178917399298202295579572151986941362793793085838300111040242245658035902754483973698911209859419842547363141935029265172995755501106815342385466946020489435726739080735636191342980844411265983421513647286177521112571974073231764721440552245001987180146406938488515522834843956285080081519133154507596122553213383942531569337324278599665641867103830784678443012763201102991893986325579303371675064674999905100062974521911835479937712818064799558154218494648747894494410252023449741008146667549411407817816610829489487432361884564272667497794827626232827890)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [36348613544293647046386061483711569,33103031866896808168636154989255900,32454242362093741034879657877708021,2582558974101711301396409404924103243283738516528268512549165017225172194892022820853007181528489749152516609576813042951,126620045034866467399686865571248459292503451150749094868793846820156739624723706796243630508331724696411282696,4823762425928808371112094613413417434946587574712815781961295489357830006232636352052043182378820854696093543444522151144453152117,39516261793208656955663276846209170654417132514793473199202382749990819450653116766234269289219946766449275777921860965283844946238959,177986091350098222936999911457647557133807637850009403516738976300399261180964040437516063515283653236151236480930134390490042962163826674707210542591]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 369667605171679621577190825034749454382748361431123977877944368161582925755509269515838897278402064560251578388641761356311111951928476989910743065523559102337894913159090738844755470934320358355051496408318136461234944064245974726683858751806722021758912938009193293394691226523134293382225657160685573252248187387752104759850672403496593930092721390526586826828468537790024931767278619588856070204305431201478348507681890851594247236357915832741932016300817259289267319397441043753799604948619138738727841295178831922001567174214483401578215768436420740792690264195048329298367222808829447319533159759628374915563938338921868002160482398956988377141676507404228843127941277212391308935709080370966432543690946739773757463253262226795873312577162374611481394071961212685670311015180333105185641655326001119435393901678412901779636368238795069889132540883250311008623237860017312923242997641455148265611920992491996800412154035871298186734529472643270451222850975797570793894531707866465658045168257734865909939005957754768398922795090209887874787596203282815500013935959138800449326903277981301442728777504685232010228322547845711075185146419825216515746303367533474006717503955650114029745090999874817969723170260894595648713149046488418013825205244562098304408431441917994387372184469443656630350791266260294278813048414623210151892086886203142669875554272751826849657772658173469666429757610266426757292781219967862978285028167732256196826974957337089106827140202768913688589196031689259062476335482793402162100580720977395911253373973348762756096386288478243251016094796431105285539241989742066412331926724021418843646058988605726579871861099425326835972069505230258039221502844364843334164332509379555638844980540561042836947954191916489139347395010602333707414095429311653410292634775476625231194913068477048674034287290657409657012339359689201563892416056403427111809816649012458851613862204021253567764534880365696509673542054266084435557158709867302485818251358584494381224064235022144790314410783220201326107309262107660802245535933022406626873135221904054073388093478140054973436591777475535164153955568083606398488495260872476845603988612877318659990923870052257234155696749860837099718555569051397133389703257717255051265354097223839980100617052120028875420462809795136569140024328804713797034603994704396824388417650628750378953104162416992165180468532001469222012864206490341930701959970409355203594335134664157948089946927309942483596503015641864091832623449224844048788406090375783756950969959266042180344112789868959346120049398761897502330334865362561843118681999245183069000185346556547871417405350311294188899249167888185973281745530345583221316259855462105331098192997881747643598036302365800918018992255220557990343986576161421719271722378209910163786865)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [588838186758885636265028668138521472430484481376312273728883009403807214630323117135112954559301261704339618534829745481293661,22561117493938930187844217394948980437477319832034874259170735151869353712517910517610247166380155821771796533894111173910366,25040077376902362433913899800071871836833837393150928831488168134148375429654078064454706705529088139950263578987948767551327,27188509275470670380507624551178377716276152612784842794163276718790194251172089938386571639458162815704935018069274682040160,27519037259865794679983582205194763236190354954266983403805601116427397146790245611299166244678020458128730624081786361192289,28180093228656043278935497513227534276018759637231264623090249911701802938026556957124355455117735742976321836106809719496547,29171677181841416177363370475276690835761366661677686452017223104613411624881023975862139270777308670247708654144344756952932,30493789119421913375267201091342232915418176027606248890586520695162223207353646667512517691656739239942891078194391473561445,11630811622595808366370701520949356397597041244990259177242861173992443177263819580266540510526782749119799408190723063223246985745244011,368880972378460000182699468181652741998,313862054662939795986257278021062068255519317871,109478809488669219427327286965893471781345343704714882217058162,23082203481010228008540667728153538671266552267885495350976450265516613494,300185812910895044699259207447580525417968108618944134929220340644397367645534762946885342849247825370270812327781786842114469772054863781,1037271408932351623510601972518926079472578595147351217460322960228502126292199575098428575265647667352971123990451,6183144360606871555502117058680570558887027125262962514367152508291991630258100,126620045034866701023268919420788721248002563445511629539600979579053452582399562351526137765891883457889542069,13731926386379971935649667007890694231432241874805116215225,6394106317573274870976270483359373609321675613101511747623837193885340051789308735304186969345337552498682217481170255709794836178291184408620801981,4717485779938346303544648554463932586455476517057534080092306486155616364517867755957470050405367468701758743811575979505073889225,4717485779938336453043099455844129516695451481154082810157488869793947770506472435536751634140622273972592500379671995055241011151,38645643509254721089755654792388242371538091273125466794598852493244771944693245376764776628255808673811904236620166152398651747573714,3375845368241168063210586771652167053497576662420582901621751926136575955857797256526798825,3397727590643198675465423590570627170461996733055666201189132341119874973726348725050253290,95279608812304862137308786859617127609114961878960203179973444626790258981216099764841347156540953310292026423760135865918045640437453135851,25213638025815080923135935289006328334889788198354264147475477498380844108633766245067141435862771665002668134755961750575943762516746223,11630811622595808366370701520949356397597041244990259177242852127293665404031081639845559859253678497421681562501343522084554815278522354,1400966981459696619923146606018695069179750586423287795,7346998535852675909876815303982484091002699895926615913817284648214517,8663554595559765987497860505031836006528361569240154475150455201858409118421273620505364550137542207781148843514634230,126620045034866467399686865571248459292503451150749094868793846820156739624723706796243630508331724696411283447,780530555390401430628833581953983509373869767712441984450342883371130561925981064257581540201091444546955388746473405738703118190154735209783288,95279608812304862137308786859617127609114961878960203179973518743679468603793529453709768318634248226207881093665154353944661321138430910457,780530555390401430628833581953983509373869767712441984450342519120713268939226095894409003293925090759920874066830252131747914774506946213027834,95279608812304862137308786859617127609114961878960203179973444626790259210421724982478055362256659771194543516088252090681665267956552146939,95279608812304862137308786859617127609114961878960203179973518741869775484207710135851616016894282103971566663190617491123675375326281703420,780530555390401430628833581953983509373869767712441984450342883371130561925994552458437902127018988829344811348562749224593716644294603757953021,780530555390401430628833581953983509373869767712441984450343247621547854029447316422353743891705203091238436151596819207857718949440626417049598,11630811622595808366370701520949356397597041244990259177242868412654507075410778366528377432604629065535357416006384924750936850202468351]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1522766713692202878191306112749155793379026081391446085617006296526505521605496310615942142128002196740076584828927502304913380066524144519802672985982987851763240524317188457049815553966335297513317726357446051771798539421724024749766868717136011611614701959482737097692583536531136678517395289414325120671722071160267891223821840966665285931690154576630639422810594035603280884353483887777229379108874722014230749565287001912491676095129186113886821100552325159723351306592043227496271461412638237916116247153990730463752045978853515898038056912347008802482380047067618381210247113738445958155819234497875442078116254666311386187142282480110582578608539043945276520675741619493999169969504935142958657985016469661471741130818095677498466339438059170536399150192967075912272935744518881719274348919835310474888489334876009277497541488081884455610829368684596213106495036791403746497158568381968540807555508961337083142806622877211777026719851488004275503334827544619914708014096413183124000012381954727129284907644286550926198968581451657755541229078755575222153614084044490034176882526922120946431337606163949404445962597563423515212514682994623722632389288487330575328262223007752240594160043678923867465169031629550992620480961548660362254598125834365434469699900130883164823291173930448217795492654500744339790707151608532014071270081330880749420096830982011710234918578156193426704642222196911556322098191624869966521319027797496412095464930146568547344269057066642571690069838175720941676412846798017108626575568127849552118664779767905753879546678203624672510493764331770464751762738595823178372510782386221635566406604989421516217263250745240504636703069468188407440546325170688483709860458261249688872450625378276413858279571965386556116441893957347855538391185544156574493217791011245622381025072440249916711279338075010342478266486135125148944454399540654527218755500217791950926542010604032833389282094897875509617525256730544158366120895956874524693115099901159257999716141645843947669108548443579009445410289213235893866047605194432731590104664459742971305714310076344169778267989965562066171994260872146556863713338507566452734977369378600010313421998587073527810528852717109313667243228943589092341439523178606684783794532975778093958592158162330163675475481214018703299644009697516731576804289650665287280344587493035050958499101701267797866628931655976489700931279557636387428584831302305715620105865775460018951004449003717285100413206873169934986316251067938077866276581742200445615408070325066199905190207384128419503891804104268746053856117081186478657411400735868128429131270781092126395570644020951509158807379928688791306909763034195900606743679376600768807399327007280489073487425437489140155005409954610356655247502936418645651398250242494303425629739928269905956827098010513310044526649674284676968445736687210601558904174448669972464295122641141547871154408683844480463041922186295921658244928711154843801474964299204808)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [6394106309758168519711404703367032908790741137100324736617207905929828741915211641688597601784352440354022160930520957414673905690253638582577242112,8151566181430924388969848834,4763516429157148893986868321192870499500807991941702909953535151068163788573234587589969625506705723416266215087302405990515843075,11630811622595808366370701520949356397597041244990259177242868412102421287560866976316939307477949362515271721432468476927286846148419588,587088682211901167749257054349792169804953972910670191309382917958989283468699311415206105750910673851540929159849288214355973,2447661063330045853777791576620619288329800848875526,547204605563699885962787461979283463,7989550346296547512709914632,24309178991265429505331058824830807132926222345,228084388384394621017673605873413983458717350993696694768612221836712364905499119634132518834380810,229552879471590307444776533906380199306234013790562856636210932402139147933485159946985600257728523,3022383279190562389678627354049945959899558691411217189771191608526595508386177395175229693640740160583498166089377484748404138549261,3105563370014186835465979779574238471002651803672491687026305995945034147620346163866428925823864347926419902418219591903273363283983,3039019297603364857435462456257645019466877541839951317774469406362002610868339231182332634718996822288780545047871088091854958338067,8153984328218058826672087061,229552879471590671695193826230580996705341543200357852087493258665983370003059604702960257075355670,4763516429167239501511226219853640084926454145539597549432330911552429778996315943563397286705064574105936830643946476788070326295,7562678109189880977342836911332732135983941269388126394042544130465817,11630811622595808366370701520949356397597041244990259177257691609659548219580742198867997084854960250996822131893225566209409809459027994,95279608812304862137308786859617127609114961878960203179973444626788381530960246166702725794340215947824456140421898533027763363924385308699,2447661063330052499917770501199983807378297463873564,95279608812304862137308786859617127609114961878960203180216426464858673698036572439450598866762666176346067889548867317311652033331040722973,7454838322521278418164168850984653613289392691697964104118129689468960,52380593887728737132154796654850928681968923670487047258303970004696600208790572362424537866873391711408650792250268426021558233529773511897439677816865,11630811622595808366370701520949356397597041244990259177242861173992443180555632163931082089974492095280670999457455895987298108860112930,2497274244606488543072576429647015155041632352575523,11630811622595808366370701520949356397597041244990259177257691609659683025896497597085827538340904934886410155562197994697055710056914980,11630811622595808366370701520949356397597041244990259177242868410998020542438535425720644679811972807795630326919190434142043705597599781,1030516187818583178111141081902182089142283111271215140857862763323493453292183237945719511289307219439616923751888567235016186399824751076941862,11630811622595808366370701520949356397597041244990259177257691609659683025896498283661789143932483575905964144271116350851969803178057767,313496047049559420199289213235481640459866432537886702570384137575222658763000896569141541640676653340907140183972934882179364488153767976,95279608812304862137308786859617127609114961878960203180216426464858673711523131607733058703366698008746081938648551462276582827469224124457,300704195707453404433353687552607483337723977773,8497327381918758137208840202573997355277184965646859597676474063452232635228969567083383422158737078335840233967427632,95279608889946384769443981039625688289281522204955145565406482633100607677960428478021669797906040868380815872700477417995681143732735942718,95279608812304862137308786859617127609114961878960203179973578022895784216261553660678306282535933345618534918017213721135878574915931185216,729711289000214429730652064488822990224452849581475871344536632818009219167,11419032453905901507459752503605641772677210209,2568168384949836728527880831169177008533950985436335606055621363116267808921428201248889683847921653027549680287548702122167789143152597770350,1676260544810931056515026775153643837512777406735622269,38268560430854290268852990683536328610053191080983426444162810786326058793623964895014754419277199801213834732816714080042472580423825,38268723569303904388145546428382746021694165892667236173491053907510466171193631227776088550206515874576252153430627476379097087713428,95279654372829524934611471654438142990899329440143252377440924998295308142166912757992164304037626196604194288519616577250231668690481422489,570245987636663201479427688378248094608813835226705414841844026154895383852677463702017673312794591417903030384631179420737690,8665781239388323525772045307327514532842016643772578887628127062380435881045031497340367722346593356882699166895153320,429101415929464693418644400813283550701315905515473977769486578877511748530279691841838295771507020944610659588497748434721753920808887166666833690001252537,1425931225547657753261341124710913234166536197740125450110125808537918536759327486973757000324832858660167775056117768384459801620105897472299368230002927,11630811622595808366370701520949356397597041244990259177242852127293732785792980928325359760275339099238195885523585773559698617819832590,37901322496429588942705208921401027493704954229789142227600121769928743811795531176671392574762828508141947451809519736124054073090329,271182714410914497495021633079165591911,174044505707772589285417437589010561861605217519625184044684170648676088896957447745275354325949567893105748270083933130184788250114191908705979703730,36643775990099492761140040118437032089245795712939575868085801410370888795638285114887073070257616554341285035921559539493940131635638,95279608812304862137308786859617127609114961878960203179973578022895784283643317367674027113100393984944072500729691642530252161619742269886,36643775990099492761140039953280492631918866861926630768696214225713370793903619290012618702204790999740885018633183162069688231502330,37971176645551333146332832226484733,13536395519041589336044035644384080793324147282560967352831]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 149322656643833929961558245565700937965033624033625249870972876184032339006781842339340465502575459794721992124777283273661939664099600824503539401141666984641366723149902217338563467378515170725162675838831233622700878099638297905382132847789882751386437079799670990748962401742847223580029093986707906864349453481868089445999624440356021378081263452411433658824059615185496480537714517921695136624370767882454196116958269868727582188117213488952915442674357778153499131502198057393159495604631279405765986019995247604949290627046830327481616320465687904349108233373947031456204406388271288164055573022684265445264906855123776183843162633360812838365300023063200695730785498271675790305400846686066163398674184117273593826892327837195528157517752876912147252217268195557853406584985045722405354268357211564647181331841230832377670431369761114762677384867181851255490260229669979894116861684245264743079967686085611331844863393907778101318369266546833953623121185412220838143843373595494621985073534687682005048634667811159459162245277963043512614576122403424657004339972555967785252301709119429862715036104247140143217233969722082285557167672442186134577709428833279616845661264261048007723887334799006040324212899576385159322193244707656991365148211747104579914841582736086376031553484030892726777552745112806767888370014041232085119515910803791471399215011052450195319642141747221254680364690536168256636880434450302292105541175395659379418077319823113936192329707592836706961828146379677893047812253125171684848560032433004392127902257737877763290215617990100114040004737808569637899463779974732529046908633424635940601642980319518917557954638946119635245980057964634226307795909888121666708894287971373215434313994586761580952542075485234819097995314405206282505610998614181468424896465999461604837628912910725173721020260708057368201107165772647599942686857739395003900839631580219162765456002600677368219480515205713838537421839216782651605298441525688004224987137018766822373648286890102597796995191390292058394290893012713666781656585751953850212099941431189012541497023570170094649186354276350316824167714602055456228937512609602746928445742321198997790197275758320127986469465419102942530298462833952704659556767888615224900593541000855597056451921665214900034206639231660641306008963627324239040214631311543545680216529656749843872077567029181536652408571689567508291698271672127911177463868806830854982660959724362095310546429421431018473069302915301440631858883013042467576692785175447446280916439810231610465200498896451703816220473832620650862838161040018803403595297653860460766498428921924207263484736288828823109620260801582862655569782966467040475427437148489745974002595537019213317149185817411548194438435159673591524963108096747705156456448104821257927777001703182357997079568666182405250434183609959010651044905110175610892021868475178562212315662438216229561593532553646323482615018254218540910060849995329608668225211121825924829549163941323759729740404588179376132352995711519929715920597149027793568186028520403327040164610451289415907555168073485391179114880241376087789991853426426)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [546034812779717039482892151943399547601595278154375064780201999909789439647771957492931953183329697010458087556209483031094126,553306428436409774071363220331760029039707729666982158192333136657807903351371382297009034498166565143781590888484739972440943,4671455130719517855084593562420017454574064432479779753463826530604765608171458158675083106256927133653936628541454678671558288264,3005544026357473566374923560528971338458011,38268560430854290268852990683536328610053239970841626494850324256928458263933600964429058571791268343905655480944911545249899225392096,570248489197389462400556266140700945525130648398906341638529852351376206922544849390525395937434345985387252924044657463239650,313496047049558841704704429869669590737403678915505329556534922403105893046273560050990831283034352873615785597415850226690384742976693233,38272921158359861843199595830566349904102687368631242999190807859659253230510460185179239359651922551577081249077550715571493744518135,1412022686952533492221423221992335719582720567648851915080458156169763817826794612601724371978854425961559031834837189474009110566230482701832957508822015]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 21485909132782895549847830654476955551035254478318244148007305395508688650914393561712070995339394658920738069675452780368825264459185637002912216911924490794996577939442350232522337530739046285523373939381565031976210947996518702404676151911357467496961416669987510214750045529037930508578910849428223693483416506848169049648738708343542073986853821265762657877375281148719088996955280303330336188511695293258078064003632047670757720563536483976649290273415943415353910390645849757582587861742465374829571917310114586690972207380354963510573737581719521037488354587321333284320113643018892643550574803314131616095876743910914023684264261181189551656174439172159314007465211285698368214190544297423497910949479722099270908593878507990447525811212565585269145865118649678849404737896750361588659055111276892545279813919404038064869683643800609833867375077427541661208835594431405734441783995709647435823040616789147707125274942026894377407932854842002615337541981695126290179125148842006904070657784376843684430890988444758836283504077514167618481095172221729103649876927673559156685663263615379330360358712996039565758444848995024226173965573430456088234837418067747928137031147291249198903811220092152146781493081854229828883602152819097590889956547970696661029246795575472344006995847644550823933256085012520673040293487162667663902140392474200563252985495749312077839896128191228646293703003039565234643729514167508014778895231380921767853023735042909525331900159256686428695162077127422665867590449948778687301187238538297208179813725801408686483054769712664667299408424722929670635096612142068860979950213651461644447883750870326794832500155660164816969790182859411666628386297272715951541442825981429366583539287127949786350376420314002614297098866457641397061118481203006306231935735517323377982182100912111757661253368317337773170083292169648027439986839095921412309440709216057546088446413188140102751962638387996788610511226279241403005023909763856938276631337228307650538956787902894239111170843212513074319436514280738265903860502062941941056836425668880317340905459153145807531020317881994242389972121042757889367171912565837907264783127678650357531043556400557825653621336547176978238509846847875630839720748695657474515023343721608245959918059676747992261723721300127840738164939527365754680217106410213126385028394669550117182028003293532962656016544375120105823028032728988074578531781119321353818273939008865671581397887464541024987272958992160960636937480107650209208491019014569279070086518134435571176341918872054492983394005952364565407855223550966553351120091741344143869987038992072370667861880796403919950672908577665139283907112161310389679663527316156455683994563661247111130335951705087291838213716630077015387369297386411692671386148420322655307218245889869816873385915124426025742999999876656265069060967037077933917448)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2582558971696748610107508330668703333010025878777651082095013130256086578785841325665360124871726347746423540189071779072]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 257 s10 9216 (Replay.Compact.unpack 257 9216 577219582456871701836648378592976815411732564566777369315622617588566253107975144470836315207442381397044116035929264257229049000891697573136352944522171186389134597269792114976753218411869008477725629823922475307510912351920589306709887772799404024257711407528325023958949540948396491715702618594737286093994709534720596985025940276770232684359458832184353047611083978287092297585926917567524557236806956103174635762949216791192715585439684346459178051360724053204560109129158934532903417863924179496955813824980664726934511704607816221378777429026095879402824055497756753760356906410500520480818060370054751202639280177019834061385213098772037535582598380070344539258997450572407138771997588516734633110471309584275879331362823101826369505918790226926234098177295503906118382350202924679636142672512978916331447796318405395633401775339653765969356444469236481702729317737510555098256331958029891667593019979618326583938429195844229980162866598738337961681976821733678814556698842462390776738450789644420450715476128178517500569213075019531616855525535166935346528066008092926280541816314501565914286060900980545995087237408064932452213060215438891609045056309638146685252400359319767655966782572680767016167497741571770220352379459129133299694939093732873722127791779224753353545267216860819355770286071538634915096589047040009492091011287458938820940068023174309607577259538036589633057351835679944859553996361533998439420689451667412043548349112582951566991713966642539068933116813672609)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 119410592268621897956933853639087106580639056497119832599082220333298320671336 := by
  have h := step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))) 9472
  rw [show get s11 9472 = 119410592268621897956933853639087106580639056497119832599082220333298320671336 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 119410592268621897956933853639087106580639056497119832599082220333298320671336)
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
    (b61 : f 61 = true)
    (b64 : f 64 = false)
    (b65 : f 65 = true)
    (b67 : f 67 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b78 : f 78 = true)
    (b86 : f 86 = true)
    (b87 : f 87 = false)
    (b90 : f 90 = true)
    (b102 : f 102 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b128 : f 128 = false)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 119410592268621897956933853639087106580639056497119832599082220333298320671336 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (119410592268621897956933853639087106580639056497119832599082220333298320671336 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=31 ∨ z.val=40 ∨ z.val=45 ∨ z.val=53 ∨ z.val=57 ∨ z.val=58 ∨ z.val=64 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=128 ∨ z.val=131 ∨ z.val=135 ∨ z.val=153 ∨ z.val=155 ∨ z.val=157 ∨ z.val=173 ∨ z.val=174 ∨ z.val=181 ∨ z.val=205 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=256 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b15,b20,b22,b26,b28,b29,b32,b49,b51,b61,b64,b65,b67,b76,b77,b78,b86,b87,b90,b102,b112,b113,b125,b128] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun a => j16.mp (eq.mp a))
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j15.mpr trivial)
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
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j14.mpr trivial)
  have b86 : plus l z d 86 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 1) (portPin (p:=z) (d:=d) (t:=l) hp 21 1 ins (by decide))
  have b87 : plus l z d 87 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j17.mp (eq.mp a))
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
  have b128 : plus l z d 128 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b15 b20 b22 b26 b28 b29 b32 b49 b51 b61 b64 b65 b67 b76 b77 b78 b86 b87 b90 b102 b112 b113 b125 b128
