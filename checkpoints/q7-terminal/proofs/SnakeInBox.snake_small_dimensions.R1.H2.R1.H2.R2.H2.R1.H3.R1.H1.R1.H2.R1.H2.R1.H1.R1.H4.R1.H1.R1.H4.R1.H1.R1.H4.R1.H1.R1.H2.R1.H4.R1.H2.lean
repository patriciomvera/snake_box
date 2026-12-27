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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4211067))) (.fork (leaf 4522433) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (leaf 4489617) (.fork (leaf 39729766433) (leaf 83022725570691))) (.fork (leaf 466329117457) (.fork (leaf 85214231748627) (leaf 128108474212521))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 23 47 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 119307817394327) (.fork (leaf 56007327) (leaf 136902151184565))) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 68723570810925)))) (.fork (.fork (leaf 57842559) (.fork (leaf 52615184480) (leaf 42548682827))) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 97318524526761) (leaf 136903762043033))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 28 10 (by decide)),⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 107211444477955) (.fork (leaf 1129071441495734758279360872520) (leaf 69826572574799))) (.fork (leaf 139104396091565) (.fork (leaf 86322065858587) (leaf 54516201)))) (.fork (.fork (leaf 931005867666333557036501762136) (.fork (leaf 72018749857795) (leaf 138005018271867))) (.fork (leaf 130303738617901) (.fork (leaf 125908377247941) (leaf 51004375112))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (missingC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 41206341687) (leaf 114912724033677))) (.fork (leaf 4292977) (.fork (leaf 87421576536091) (leaf 59930162339885)))) (.fork (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 103915996946589))) (.fork (leaf 62127843434513) (.fork (leaf 140204310192311) (leaf 124806583574659))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 475457037097) (.fork (leaf 4588029) (leaf 54225993848))) (.fork (leaf 55794309) (.fork (leaf 4407735) (leaf 43219853397)))) (.fork (.fork (leaf 66528440279127) (.fork (leaf 138005018599635) (leaf 106113677893777))) (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 38118957065) (leaf 34636831121435))))) :=
  ⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 17 6 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538825) (.fork (leaf 56728311) (leaf 4399639))) (.fork (leaf 125909316427875) (.fork (leaf 54860307) (leaf 95119231787051)))) (.fork (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 58384713) (leaf 53332555800661))) (.fork (leaf 139105066770555) (.fork (leaf 4407763) (leaf 4391291))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),⟨(monoC true 22 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(endC h 35 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452503003883) (.fork (leaf 69825498701911) (leaf 109412615250051))) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 4489629) (leaf 467537224469)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 673) (leaf 44535523155985))) (.fork (leaf 4506029) (.fork (leaf 113812943986823) (leaf 455724622579))))) :=
  ⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 42817151055) (leaf 4506097))) (.fork (leaf 470893077275) (.fork (leaf 132503030833321) (leaf 67626072629275)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 107213323526147) (leaf 4563499))) (.fork (leaf 54696447) (.fork (leaf 132505178579145) (leaf 4489723))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 26 52 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 11 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4374829) (.fork (leaf 1158785629363652716748094996564) (leaf 51809779796))) (.fork (leaf 56630687899719) (.fork (leaf 4588005) (leaf 55450203)))) (.fork (.fork (leaf 42145980485) (.fork (leaf 110511187370119) (leaf 57285435))) (.fork (leaf 62125695672337) (.fork (leaf 119311441764505) (leaf 4456857))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56367819) (.fork (leaf 124801751244899) (leaf 62127843418129))) (.fork (leaf 100616656707719) (.fork (leaf 476933612333) (leaf 118211661586583)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 106115288719541) (leaf 43756789853))) (.fork (leaf 53926305) (.fork (leaf 139104664330421) (leaf 52228882915343))))) :=
  ⟨⟨⟨(monoC true 20 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 7 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440523) (.fork (leaf 48453926946) (leaf 55530505183301))) (.fork (leaf 129207851573347) (.fork (leaf 990414902064831194602836918288) (leaf 450892194535)))) (.fork (.fork (leaf 4374827) (.fork (leaf 1049843277505555235159850156072) (leaf 4571561))) (.fork (leaf 139105067229307) (.fork (leaf 1153833264669805403740172337234) (leaf 4571585))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 13 26 4 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 49796268086) (.fork (leaf 4538769) (leaf 4227337))) (.fork (leaf 134702591025205) (.fork (leaf 138003407790235) (leaf 112706183635021)))) (.fork (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 1163737993836125587323841855574) (leaf 136905372803241))) (.fork (leaf 136901614280873) (.fork (leaf 871577491081897872010833952800) (leaf 44535523156041))))) :=
  ⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440533) (.fork (leaf 42682916941) (leaf 53565813))) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 57465681) (leaf 132503030849709)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (leaf 817101480593356629586108497930) (.fork (leaf 130307497500845) (leaf 120407060602907))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56548065) (.fork (leaf 4374801) (leaf 54663675))) (.fork (leaf 4276601) (.fork (leaf 72022507954179) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 4292909) (.fork (leaf 4243837) (leaf 51407077454))) (.fork (leaf 4473317) (.fork (leaf 453979579121) (leaf 42334217707533))))) :=
  ⟨⟨⟨(monoC true 21 8 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(monoC true 11 3 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 92918464454791) (.fork (leaf 121510062301325) (leaf 4358513))) (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 461496689413) (leaf 106115691372719)))) (.fork (.fork (leaf 42686259806) (.fork (leaf 113811198697607) (leaf 444985893593))) (.fork (leaf 100617059377319) (.fork (leaf 58203051) (leaf 457201197817))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(incC true 9 19 4 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),⟨(monoC true 30 10 (by decide)),(incC true 17 35 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522423) (.fork (leaf 647) (leaf 55528894341157))) (.fork (leaf 69826975162455) (.fork (leaf 136905641205941) (leaf 106113677861009)))) (.fork (.fork (leaf 57662313) (.fork (leaf 4530727) (leaf 140203907735727))) (.fork (leaf 464852542219) (.fork (leaf 54430859288579) (leaf 990414902064898750246514917392))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 27 10 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 22 44 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4292907) (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584))) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 58384725) (leaf 4276565)))) (.fork (.fork (leaf 140204578660475) (.fork (leaf 4522451) (leaf 117111747322053))) (.fork (leaf 61029808365639) (.fork (leaf 50601672770) (leaf 99516339658901))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 53332689936415) (leaf 911196409186092210184164016208))) (.fork (leaf 4571549) (.fork (leaf 57105189) (leaf 4407767)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 15940171481205268579) (leaf 56187573))) (.fork (leaf 138001260109979) (.fork (leaf 4325729) (leaf 45636067449))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69823216672815) (.fork (leaf 58022805) (leaf 4235779))) (.fork (leaf 4489725) (.fork (leaf 4211071) (leaf 127007083520135)))) (.fork (.fork (leaf 53823291506) (.fork (leaf 641) (leaf 128106594902153))) (.fork (leaf 69827109511271) (.fork (leaf 4588017) (leaf 88521223381137))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),⟨(monoC true 29 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57613155) (.fork (leaf 132503030833297) (leaf 4432411))) (.fork (leaf 4456905) (.fork (leaf 464449839883) (leaf 129207986053219)))) (.fork (.fork (leaf 137997098901619) (.fork (leaf 1158785629363652716749034520660) (leaf 52212482138))) (.fork (leaf 631) (.fork (leaf 110511187435657) (leaf 437334549187))))) :=
  ⟨⟨⟨(monoC true 27 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 121509793800269) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072))) (.fork (leaf 76425118900227) (.fork (leaf 69826572574823) (leaf 4260169)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 4538777) (leaf 124801482776611))) (.fork (leaf 132505178595533) (.fork (leaf 100617059360903) (leaf 58399683))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 11545476112387) (.fork (leaf 53332287348809) (leaf 140204578824383))) (.fork (leaf 132506789388457) (.fork (leaf 112711552868493) (leaf 4211023)))) (.fork (.fork (leaf 473577759523) (.fork (leaf 99517816021045) (leaf 583))) (.fork (leaf 101716972740661) (.fork (leaf 83022322917507) (leaf 88521223397517))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 28 56 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56908557) (.fork (leaf 4424129) (leaf 48856629288))) (.fork (leaf 46734143692805) (.fork (leaf 935920755438411884356153589818) (leaf 4497955)))) (.fork (.fork (leaf 4424105) (.fork (leaf 58384761) (leaf 4555177))) (.fork (leaf 140204713140347) (.fork (leaf 4555201) (leaf 4506001))))) :=
  ⟨⟨⟨(monoC true 23 8 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 101716973494325) (.fork (leaf 593) (leaf 138003407855771))) (.fork (leaf 105015105871919) (.fork (leaf 4432411) (leaf 136905372803273)))) (.fork (.fork (leaf 101716973658265) (.fork (leaf 871577492225609516479488393248) (leaf 665))) (.fork (leaf 473846227747) (.fork (leaf 1059748007188411278803332268172) (leaf 66527500755017))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(incC true 28 56 10 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 52883652708) (.fork (leaf 455456154355) (leaf 635))) (.fork (leaf 68727329169461) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 69826572574767) (leaf 132507057627309))) (.fork (leaf 86322065793051) (.fork (leaf 56531679) (leaf 4309265))))) :=
  ⟨⟨⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),⟨(incC true 16 32 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72019286728707) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (leaf 55401045) (.fork (leaf 24740152582149) (leaf 4522421)))) (.fork (.fork (leaf 615) (.fork (leaf 139103053652125) (leaf 114912724033613))) (.fork (leaf 4309361) (.fork (leaf 68726792233005) (leaf 1010224360840251973481320841240))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 15 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139100905971885) (.fork (leaf 124801482793059) (leaf 5014110))) (.fork (leaf 54303183) (.fork (leaf 53331750395977) (leaf 99517413531813)))) (.fork (.fork (leaf 58186665) (.fork (leaf 4325759) (leaf 54494462076))) (.fork (leaf 4456887) (.fork (leaf 645) (leaf 138005018599603))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(monoC true 9 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 30 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57645927) (.fork (leaf 68725718556749) (leaf 569))) (.fork (leaf 99509627953173) (.fork (leaf 52229017165851) (leaf 4587977)))) (.fork (.fork (leaf 464718308107) (.fork (leaf 46732801122309) (leaf 129208120270947))) (.fork (leaf 54876693) (.fork (leaf 4210987) (leaf 137997233119347))))) :=
  ⟨⟨⟨(monoC true 27 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 22 44 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 12 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384717) (.fork (leaf 140204578857083) (leaf 4440531))) (.fork (leaf 124808194449539) (.fork (leaf 98416693764227) (leaf 4342025)))) (.fork (.fork (leaf 53332690001951) (.fork (leaf 40669405231) (leaf 965653078595662189055595044870))) (.fork (leaf 57088803) (.fork (leaf 66526426865737) (leaf 67627146567723))))) :=
  ⟨⟨⟨(endC h 37 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 24 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56171187) (.fork (leaf 45501833335) (leaf 443509318355))) (.fork (leaf 53331750412361) (.fork (leaf 58006419) (leaf 4440573)))) (.fork (.fork (leaf 4587989) (.fork (leaf 43432789811215) (leaf 1084509830362490931464203714614))) (.fork (leaf 53332690018385) (.fork (leaf 639) (leaf 4530727))))) :=
  ⟨⟨⟨(monoC true 19 7 (by decide)),⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel)),⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106114751766673) (.fork (leaf 53332555767885) (leaf 16480616639220310139))) (.fork (leaf 46843117578) (.fork (leaf 114912724066449) (leaf 4522491)))) (.fork (.fork (leaf 1158785629363639204299945443412) (.fork (leaf 4358525) (leaf 51944013910))) (.fork (leaf 454248047345) (.fork (leaf 629) (leaf 110512261111943))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 15 31 7 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 822024830477183337389646970892) (.fork (leaf 138004616012003) (leaf 4473241))) (.fork (leaf 461765157637) (.fork (leaf 140200686117039) (leaf 124802288115811)))) (.fork (.fork (leaf 114912858317001) (.fork (leaf 62128917192777) (leaf 58383297))) (.fork (leaf 136905372803301) (.fork (leaf 55958169) (leaf 101717107974313))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 20 41 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 653) (.fork (leaf 111610833232003) (leaf 53942691))) (.fork (leaf 134705544077493) (.fork (leaf 653673446877058986333161201670) (leaf 99513654485013)))) (.fork (.fork (leaf 4596271) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760))) (.fork (leaf 42336097181701) (.fork (leaf 129207851311203) (leaf 55056939))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137996964552795) (.fork (leaf 4456953) (leaf 1049843277800734667185996464168))) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 139105067163771) (leaf 95115071070253)))) (.fork (.fork (leaf 4596271) (.fork (leaf 61029942616163) (leaf 4571537))) (.fork (leaf 452368769771) (.fork (leaf 4260105) (leaf 911196409186092209084383756336))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 14 28 4 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53332287332425) (.fork (leaf 85218258313243) (leaf 132506789159081))) (.fork (leaf 56138415) (.fork (leaf 136901614280857) (leaf 871577492225609516479488393296)))) (.fork (.fork (leaf 473980461859) (.fork (leaf 4440493) (leaf 4473301))) (.fork (leaf 455590388467) (.fork (leaf 1084509830362490931463398277174) (leaf 5218380))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 19 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 28 56 11 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 16 32 6 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53582199) (.fork (leaf 1138976170883411369896696709196) (leaf 4456945))) (.fork (leaf 470758843163) (.fork (leaf 106114751766697) (leaf 67626341195803)))) (.fork (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 69826438291503) (leaf 16476099295160590435))) (.fork (leaf 139104127393965) (.fork (leaf 463241732871) (leaf 125909315919971))))) :=
  ⟨⟨⟨(monoC true 5 3 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 26 52 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),⟨(incC true 21 42 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54680061) (.fork (leaf 4301323) (leaf 4268551))) (.fork (leaf 56630151028807) (.fork (leaf 4506085) (leaf 55433817)))) (.fork (.fork (leaf 110510650499207) (.fork (leaf 435857973953) (leaf 121510062301261))) (.fork (leaf 4391281) (.fork (leaf 57269049) (leaf 851768033450220264447797690392))))) :=
  ⟨⟨⟨(monoC true 11 4 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel)),⟨(incC true 3 7 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (.fork (leaf 56351433) (leaf 5218911))) (.fork (leaf 62128917192781) (.fork (leaf 96218610196615) (leaf 476799378221)))) (.fork (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 136905641074869))) (.fork (leaf 472369652513) (.fork (leaf 4522419) (leaf 38655893521))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel)),⟨(monoC true 20 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 17 8 (by decide)),⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 27 55 10 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99513654550581) (.fork (leaf 1168690358751333830316596461656) (leaf 114912858317003))) (.fork (leaf 132507191861423) (.fork (leaf 1109271653573446052925511303232) (leaf 54431396159491)))) (.fork (.fork (leaf 55024167) (.fork (leaf 1247920940039705221737177612408) (leaf 140204578398331))) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 125907840344261) (leaf 117110136316053))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 13 3 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452771472107) (.fork (leaf 69825498701855) (leaf 139103053717709))) (.fork (leaf 53002939) (.fork (leaf 121510062301381) (leaf 4227441)))) (.fork (.fork (leaf 467805692693) (.fork (leaf 66526963769417) (leaf 26941189365777))) (.fork (leaf 62129722466349) (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208))))) :=
  ⟨⟨⟨(incC true 14 28 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 2 4 1 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 24 49 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 460288582399) (.fork (leaf 681) (leaf 62128917192783))) (.fork (leaf 475322802985) (.fork (leaf 4522493) (leaf 4235779)))) (.fork (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 53746059))) (.fork (leaf 54428711542787) (.fork (leaf 138005152948451) (leaf 106113677893785))))) :=
  ⟨⟨⟨(incC true 19 38 8 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 29 59 10 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 17 5 (by decide)),⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 40133315338245) (.fork (leaf 68725987057741) (leaf 136903761928345))) (.fork (leaf 4473289) (.fork (leaf 56711925) (leaf 47245819920)))) (.fork (.fork (leaf 133606032564323) (.fork (leaf 132505178579089) (leaf 137997098901611))) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 66528037642343) (leaf 100615582834823))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42414448713) (.fork (leaf 66528306044981) (leaf 4243789))) (.fork (leaf 80823165411331) (.fork (leaf 138004481728683) (leaf 4571545)))) (.fork (.fork (leaf 56498907) (.fork (leaf 4227345) (leaf 124802288148579))) (.fork (leaf 54483429) (.fork (leaf 62128917192721) (leaf 478410187567))))) :=
  ⟨⟨⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 21 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 10 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 37933755179011) (.fork (leaf 131403384971311) (leaf 66526963769431))) (.fork (leaf 136904835899593) (.fork (leaf 55990941) (leaf 106115288703145)))) (.fork (.fork (leaf 871577492225609515379708264480) (.fork (leaf 112711552966797) (leaf 57826173))) (.fork (leaf 134702322065461) (.fork (leaf 91818415939715) (leaf 121506840682651))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 466194883345) (.fork (leaf 4456897) (leaf 4243813))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 451160662759) (leaf 139105066262651)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4456873) (leaf 58384765))) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 470624609051) (leaf 97318524526737))))) :=
  ⟨⟨⟨(incC true 23 47 8 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706))) (.fork (leaf 102814874558491) (.fork (leaf 463107498759) (leaf 4260217)))) (.fork (.fork (leaf 58384657) (.fork (leaf 72020360470531) (leaf 138004481400955))) (.fork (leaf 4243757) (.fork (leaf 4440549) (leaf 55417431))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)),⟨(incC true 21 42 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 7 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 84122371432583) (.fork (leaf 53188935) (leaf 4334095))) (.fork (leaf 57252663) (.fork (leaf 4587991) (leaf 1010224359954776731096469012504)))) (.fork (.fork (leaf 56335047) (.fork (leaf 124801751228515) (leaf 5014111))) (.fork (leaf 54319569) (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel)),⟨(monoC true 3 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 25 7 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 20 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(monoC true 9 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125906229502117) (.fork (leaf 476665144109) (leaf 54628696190))) (.fork (leaf 55810695) (.fork (leaf 4473271) (leaf 43354087511)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 827006209981051255601953849358) (leaf 139104933028021))) (.fork (leaf 472235418401) (.fork (leaf 4440499) (leaf 99513654517813))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),⟨(incC true 30 61 9 (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 17 7 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 27 55 9 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 133606166782051) (leaf 137997233119339))) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 140204578791547) (leaf 124808731320451)))) (.fork (.fork (leaf 50467438656) (.fork (leaf 116008879808643) (leaf 452637237995))) (.fork (leaf 4374793) (.fork (leaf 134702322327605) (leaf 4972590))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407687) (.fork (leaf 53328528793617) (leaf 911196409186092210184164016176))) (.fork (leaf 4538781) (.fork (leaf 467671458581) (leaf 131404458745903)))) (.fork (.fork (leaf 136905775325399) (.fork (leaf 62129722662957) (leaf 460154348287))) (.fork (leaf 138001528610971) (.fork (leaf 4292961) (leaf 679))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel)),⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 34638307647519) (.fork (leaf 96216999387271) (leaf 4465183))) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 53689057392) (leaf 455858856691)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (leaf 119310501748873) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel)),⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132504104607917) (.fork (leaf 16476112489837125755) (leaf 127008962797667))) (.fork (leaf 137997233135739) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293)))) (.fork (.fork (leaf 42280214599) (.fork (leaf 92919001391241) (leaf 53332555735117))) (.fork (leaf 138004750229731) (.fork (leaf 4522393) (leaf 124801482776643))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53331750363153) (.fork (leaf 4456951) (leaf 478275953455))) (.fork (leaf 132506789388489) (.fork (leaf 55974555) (leaf 101717107974297)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 57809787) (leaf 39058595863))) (.fork (leaf 4473305) (.fork (leaf 78624276406403) (leaf 708149458509379421723259224078))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel)),⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 88521223397525) (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708))) (.fork (leaf 133605898084451) (.fork (leaf 990405230067978467210733617168) (leaf 451026428647)))) (.fork (.fork (leaf 4473337) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 139105067032699) (leaf 65427989127267))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 50064736314) (.fork (leaf 4588003) (leaf 4276489))) (.fork (leaf 109411541508227) (.fork (leaf 911196409186092210183895384112) (leaf 4440477)))) (.fork (.fork (leaf 57072417) (.fork (leaf 66526963769429) (leaf 136904835670185))) (.fork (leaf 88520954912905) (.fork (leaf 56154801) (leaf 45099130993))))) :=
  ⟨⟨⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 24 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel)),⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 443375084243) (.fork (leaf 57990033) (leaf 4489645))) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4522453) (leaf 53286355050)))) (.fork (.fork (leaf 118209782145159) (.fork (leaf 55630449) (leaf 1084509830141125496230477217846))) (.fork (leaf 66524279136309) (.fork (leaf 4489713) (leaf 97318390276241))))) :=
  ⟨⟨⟨(incC true 8 16 3 (by decide +kernel)),⟨(monoC true 29 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel)),⟨(monoC true 16 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 67626072694811) (.fork (leaf 119311307448473) (leaf 4211019))) (.fork (leaf 4325753) (.fork (leaf 58384671) (leaf 4440571)))) (.fork (.fork (leaf 4555237) (.fork (leaf 454113813233) (leaf 42334217674757))) (.fork (leaf 92919001325703) (.fork (leaf 4424089) (leaf 461630923525))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel)),⟨(endC h 14 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),⟨(incC true 15 31 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 140200686117047) (leaf 445120127705))) (.fork (leaf 53331750395921) (.fork (leaf 58219437) (leaf 53332287348821)))) (.fork (.fork (leaf 457335431929) (.fork (leaf 649) (leaf 139104664461493))) (.fork (leaf 577) (.fork (leaf 4563499) (leaf 34636696870927))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel)),⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 17 35 8 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56875785) (.fork (leaf 1109271653573455062323789299776) (leaf 46734412161093))) (.fork (leaf 133606435217507) (.fork (leaf 990414902064898750246649167888) (leaf 55040553)))) (.fork (.fork (leaf 137996964618331) (.fork (leaf 1049843277800703140339202981928) (leaf 58384737))) (.fork (leaf 4342101) (.fork (leaf 138005018534011) (leaf 97318389293101))))) :=
  ⟨⟨⟨(monoC true 23 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125908377215173) (.fork (leaf 65427854876743) (leaf 117110136348821))) (.fork (leaf 4440501) (.fork (leaf 121510330736797) (leaf 4260209)))) (.fork (.fork (leaf 62125695688749) (.fork (leaf 86322064891931) (leaf 1010224360840251973481320742936))) (.fork (leaf 106115557138605) (.fork (leaf 4366867) (leaf 69823216607263))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53331750412305) (.fork (leaf 58039191) (leaf 4268551))) (.fork (leaf 643) (.fork (leaf 53762445) (leaf 4440525)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 138005287166179) (leaf 57629541))) (.fork (leaf 99509896421429) (.fork (leaf 4465183) (leaf 464584073995))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel)),⟨(monoC true 29 11 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 6 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 47380054034) (.fork (leaf 125909316690019) (leaf 54843921))) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 137997098901595) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 62129454243913) (.fork (leaf 118207768879239) (leaf 633))) (.fork (leaf 110512261243017) (.fork (leaf 437468783299) (leaf 66528305913909))))) :=
  ⟨⟨⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel)),⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 57432909) (leaf 4276569))) (.fork (leaf 99517815234611) (.fork (leaf 119311441666201) (leaf 89619258433539)))) (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 62129856897071) (leaf 132507057823917))) (.fork (leaf 56515293) (.fork (leaf 54499815) (leaf 7129))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(monoC true 26 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 21 6 (by decide)),⟨(monoC true 10 4 (by decide)),(limitC h true)⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136904835899561) (.fork (leaf 106115288703129) (leaf 871577492225609516479219892256))) (.fork (leaf 473711993635) (.fork (leaf 109410601984131) (leaf 56924943)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4456849) (leaf 140204577906811))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4555257)) (.fork (leaf 4473257) (leaf 58384767))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 28 56 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4211067))) (.fork (leaf 4522433) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (leaf 4489617) (.fork (leaf 39729766433) (leaf 83022725570691))) (.fork (leaf 466329117457) (.fork (leaf 85214231748627) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 119307817394327) (.fork (leaf 56007327) (leaf 136902151184565))) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 68723570810925)))) (.fork (.fork (leaf 57842559) (.fork (leaf 52615184480) (leaf 42548682827))) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 97318524526761) (leaf 136903762043033)))))) (.fork (.fork (.fork (.fork (leaf 107211444477955) (.fork (leaf 1129071441495734758279360872520) (leaf 69826572574799))) (.fork (leaf 139104396091565) (.fork (leaf 86322065858587) (leaf 54516201)))) (.fork (.fork (leaf 931005867666333557036501762136) (.fork (leaf 72018749857795) (leaf 138005018271867))) (.fork (leaf 130303738617901) (.fork (leaf 125908377247941) (leaf 51004375112))))) (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 41206341687) (leaf 114912724033677))) (.fork (leaf 4292977) (.fork (leaf 87421576536091) (leaf 59930162339885)))) (.fork (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 103915996946589))) (.fork (leaf 62127843434513) (.fork (leaf 140204310192311) (leaf 124806583574659))))))) (.fork (.fork (.fork (.fork (.fork (leaf 475457037097) (.fork (leaf 4588029) (leaf 54225993848))) (.fork (leaf 55794309) (.fork (leaf 4407735) (leaf 43219853397)))) (.fork (.fork (leaf 66528440279127) (.fork (leaf 138005018599635) (leaf 106113677893777))) (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 38118957065) (leaf 34636831121435))))) (.fork (.fork (.fork (leaf 4538825) (.fork (leaf 56728311) (leaf 4399639))) (.fork (leaf 125909316427875) (.fork (leaf 54860307) (leaf 95119231787051)))) (.fork (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 58384713) (leaf 53332555800661))) (.fork (leaf 139105066770555) (.fork (leaf 4407763) (leaf 4391291)))))) (.fork (.fork (.fork (.fork (leaf 452503003883) (.fork (leaf 69825498701911) (leaf 109412615250051))) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 4489629) (leaf 467537224469)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 673) (leaf 44535523155985))) (.fork (leaf 4506029) (.fork (leaf 113812943986823) (leaf 455724622579))))) (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 42817151055) (leaf 4506097))) (.fork (leaf 470893077275) (.fork (leaf 132503030833321) (leaf 67626072629275)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 107213323526147) (leaf 4563499))) (.fork (leaf 54696447) (.fork (leaf 132505178579145) (leaf 4489723)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4374829) (.fork (leaf 1158785629363652716748094996564) (leaf 51809779796))) (.fork (leaf 56630687899719) (.fork (leaf 4588005) (leaf 55450203)))) (.fork (.fork (leaf 42145980485) (.fork (leaf 110511187370119) (leaf 57285435))) (.fork (leaf 62125695672337) (.fork (leaf 119311441764505) (leaf 4456857))))) (.fork (.fork (.fork (leaf 56367819) (.fork (leaf 124801751244899) (leaf 62127843418129))) (.fork (leaf 100616656707719) (.fork (leaf 476933612333) (leaf 118211661586583)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 106115288719541) (leaf 43756789853))) (.fork (leaf 53926305) (.fork (leaf 139104664330421) (leaf 52228882915343)))))) (.fork (.fork (.fork (.fork (leaf 4440523) (.fork (leaf 48453926946) (leaf 55530505183301))) (.fork (leaf 129207851573347) (.fork (leaf 990414902064831194602836918288) (leaf 450892194535)))) (.fork (.fork (leaf 4374827) (.fork (leaf 1049843277505555235159850156072) (leaf 4571561))) (.fork (leaf 139105067229307) (.fork (leaf 1153833264669805403740172337234) (leaf 4571585))))) (.fork (.fork (.fork (leaf 49796268086) (.fork (leaf 4538769) (leaf 4227337))) (.fork (leaf 134702591025205) (.fork (leaf 138003407790235) (leaf 112706183635021)))) (.fork (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 1163737993836125587323841855574) (leaf 136905372803241))) (.fork (leaf 136901614280873) (.fork (leaf 871577491081897872010833952800) (leaf 44535523156041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440533) (.fork (leaf 42682916941) (leaf 53565813))) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 57465681) (leaf 132503030849709)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (leaf 817101480593356629586108497930) (.fork (leaf 130307497500845) (leaf 120407060602907))))) (.fork (.fork (.fork (leaf 56548065) (.fork (leaf 4374801) (leaf 54663675))) (.fork (leaf 4276601) (.fork (leaf 72022507954179) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 4292909) (.fork (leaf 4243837) (leaf 51407077454))) (.fork (leaf 4473317) (.fork (leaf 453979579121) (leaf 42334217707533)))))) (.fork (.fork (.fork (.fork (leaf 92918464454791) (.fork (leaf 121510062301325) (leaf 4358513))) (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 461496689413) (leaf 106115691372719)))) (.fork (.fork (leaf 42686259806) (.fork (leaf 113811198697607) (leaf 444985893593))) (.fork (leaf 100617059377319) (.fork (leaf 58203051) (leaf 457201197817))))) (.fork (.fork (.fork (leaf 4522423) (.fork (leaf 647) (leaf 55528894341157))) (.fork (leaf 69826975162455) (.fork (leaf 136905641205941) (leaf 106113677861009)))) (.fork (.fork (leaf 57662313) (.fork (leaf 4530727) (leaf 140203907735727))) (.fork (leaf 464852542219) (.fork (leaf 54430859288579) (leaf 990414902064898750246514917392))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292907) (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584))) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 58384725) (leaf 4276565)))) (.fork (.fork (leaf 140204578660475) (.fork (leaf 4522451) (leaf 117111747322053))) (.fork (leaf 61029808365639) (.fork (leaf 50601672770) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 53332689936415) (leaf 911196409186092210184164016208))) (.fork (leaf 4571549) (.fork (leaf 57105189) (leaf 4407767)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 15940171481205268579) (leaf 56187573))) (.fork (leaf 138001260109979) (.fork (leaf 4325729) (leaf 45636067449)))))) (.fork (.fork (.fork (.fork (leaf 69823216672815) (.fork (leaf 58022805) (leaf 4235779))) (.fork (leaf 4489725) (.fork (leaf 4211071) (leaf 127007083520135)))) (.fork (.fork (leaf 53823291506) (.fork (leaf 641) (leaf 128106594902153))) (.fork (leaf 69827109511271) (.fork (leaf 4588017) (leaf 88521223381137))))) (.fork (.fork (.fork (leaf 57613155) (.fork (leaf 132503030833297) (leaf 4432411))) (.fork (leaf 4456905) (.fork (leaf 464449839883) (leaf 129207986053219)))) (.fork (.fork (leaf 137997098901619) (.fork (leaf 1158785629363652716749034520660) (leaf 52212482138))) (.fork (leaf 631) (.fork (leaf 110511187435657) (leaf 437334549187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121509793800269) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072))) (.fork (leaf 76425118900227) (.fork (leaf 69826572574823) (leaf 4260169)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 4538777) (leaf 124801482776611))) (.fork (leaf 132505178595533) (.fork (leaf 100617059360903) (leaf 58399683))))) (.fork (.fork (.fork (leaf 11545476112387) (.fork (leaf 53332287348809) (leaf 140204578824383))) (.fork (leaf 132506789388457) (.fork (leaf 112711552868493) (leaf 4211023)))) (.fork (.fork (leaf 473577759523) (.fork (leaf 99517816021045) (leaf 583))) (.fork (leaf 101716972740661) (.fork (leaf 83022322917507) (leaf 88521223397517)))))) (.fork (.fork (.fork (.fork (leaf 56908557) (.fork (leaf 4424129) (leaf 48856629288))) (.fork (leaf 46734143692805) (.fork (leaf 935920755438411884356153589818) (leaf 4497955)))) (.fork (.fork (leaf 4424105) (.fork (leaf 58384761) (leaf 4555177))) (.fork (leaf 140204713140347) (.fork (leaf 4555201) (leaf 4506001))))) (.fork (.fork (.fork (leaf 101716973494325) (.fork (leaf 593) (leaf 138003407855771))) (.fork (leaf 105015105871919) (.fork (leaf 4432411) (leaf 136905372803273)))) (.fork (.fork (leaf 101716973658265) (.fork (leaf 871577492225609516479488393248) (leaf 665))) (.fork (leaf 473846227747) (.fork (leaf 1059748007188411278803332268172) (leaf 66527500755017)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52883652708) (.fork (leaf 455456154355) (leaf 635))) (.fork (leaf 68727329169461) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 69826572574767) (leaf 132507057627309))) (.fork (leaf 86322065793051) (.fork (leaf 56531679) (leaf 4309265))))) (.fork (.fork (.fork (leaf 72019286728707) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (leaf 55401045) (.fork (leaf 24740152582149) (leaf 4522421)))) (.fork (.fork (leaf 615) (.fork (leaf 139103053652125) (leaf 114912724033613))) (.fork (leaf 4309361) (.fork (leaf 68726792233005) (leaf 1010224360840251973481320841240)))))) (.fork (.fork (.fork (.fork (leaf 139100905971885) (.fork (leaf 124801482793059) (leaf 5014110))) (.fork (leaf 54303183) (.fork (leaf 53331750395977) (leaf 99517413531813)))) (.fork (.fork (leaf 58186665) (.fork (leaf 4325759) (leaf 54494462076))) (.fork (leaf 4456887) (.fork (leaf 645) (leaf 138005018599603))))) (.fork (.fork (.fork (leaf 57645927) (.fork (leaf 68725718556749) (leaf 569))) (.fork (leaf 99509627953173) (.fork (leaf 52229017165851) (leaf 4587977)))) (.fork (.fork (leaf 464718308107) (.fork (leaf 46732801122309) (leaf 129208120270947))) (.fork (leaf 54876693) (.fork (leaf 4210987) (leaf 137997233119347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384717) (.fork (leaf 140204578857083) (leaf 4440531))) (.fork (leaf 124808194449539) (.fork (leaf 98416693764227) (leaf 4342025)))) (.fork (.fork (leaf 53332690001951) (.fork (leaf 40669405231) (leaf 965653078595662189055595044870))) (.fork (leaf 57088803) (.fork (leaf 66526426865737) (leaf 67627146567723))))) (.fork (.fork (.fork (leaf 56171187) (.fork (leaf 45501833335) (leaf 443509318355))) (.fork (leaf 53331750412361) (.fork (leaf 58006419) (leaf 4440573)))) (.fork (.fork (leaf 4587989) (.fork (leaf 43432789811215) (leaf 1084509830362490931464203714614))) (.fork (leaf 53332690018385) (.fork (leaf 639) (leaf 4530727)))))) (.fork (.fork (.fork (.fork (leaf 106114751766673) (.fork (leaf 53332555767885) (leaf 16480616639220310139))) (.fork (leaf 46843117578) (.fork (leaf 114912724066449) (leaf 4522491)))) (.fork (.fork (leaf 1158785629363639204299945443412) (.fork (leaf 4358525) (leaf 51944013910))) (.fork (leaf 454248047345) (.fork (leaf 629) (leaf 110512261111943))))) (.fork (.fork (.fork (leaf 822024830477183337389646970892) (.fork (leaf 138004616012003) (leaf 4473241))) (.fork (leaf 461765157637) (.fork (leaf 140200686117039) (leaf 124802288115811)))) (.fork (.fork (leaf 114912858317001) (.fork (leaf 62128917192777) (leaf 58383297))) (.fork (leaf 136905372803301) (.fork (leaf 55958169) (leaf 101717107974313)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 653) (.fork (leaf 111610833232003) (leaf 53942691))) (.fork (leaf 134705544077493) (.fork (leaf 653673446877058986333161201670) (leaf 99513654485013)))) (.fork (.fork (leaf 4596271) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760))) (.fork (leaf 42336097181701) (.fork (leaf 129207851311203) (leaf 55056939))))) (.fork (.fork (.fork (leaf 137996964552795) (.fork (leaf 4456953) (leaf 1049843277800734667185996464168))) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 139105067163771) (leaf 95115071070253)))) (.fork (.fork (leaf 4596271) (.fork (leaf 61029942616163) (leaf 4571537))) (.fork (leaf 452368769771) (.fork (leaf 4260105) (leaf 911196409186092209084383756336)))))) (.fork (.fork (.fork (.fork (leaf 53332287332425) (.fork (leaf 85218258313243) (leaf 132506789159081))) (.fork (leaf 56138415) (.fork (leaf 136901614280857) (leaf 871577492225609516479488393296)))) (.fork (.fork (leaf 473980461859) (.fork (leaf 4440493) (leaf 4473301))) (.fork (leaf 455590388467) (.fork (leaf 1084509830362490931463398277174) (leaf 5218380))))) (.fork (.fork (.fork (leaf 53582199) (.fork (leaf 1138976170883411369896696709196) (leaf 4456945))) (.fork (leaf 470758843163) (.fork (leaf 106114751766697) (leaf 67626341195803)))) (.fork (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 69826438291503) (leaf 16476099295160590435))) (.fork (leaf 139104127393965) (.fork (leaf 463241732871) (leaf 125909315919971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54680061) (.fork (leaf 4301323) (leaf 4268551))) (.fork (leaf 56630151028807) (.fork (leaf 4506085) (leaf 55433817)))) (.fork (.fork (leaf 110510650499207) (.fork (leaf 435857973953) (leaf 121510062301261))) (.fork (leaf 4391281) (.fork (leaf 57269049) (leaf 851768033450220264447797690392))))) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (.fork (leaf 56351433) (leaf 5218911))) (.fork (leaf 62128917192781) (.fork (leaf 96218610196615) (leaf 476799378221)))) (.fork (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 136905641074869))) (.fork (leaf 472369652513) (.fork (leaf 4522419) (leaf 38655893521)))))) (.fork (.fork (.fork (.fork (leaf 99513654550581) (.fork (leaf 1168690358751333830316596461656) (leaf 114912858317003))) (.fork (leaf 132507191861423) (.fork (leaf 1109271653573446052925511303232) (leaf 54431396159491)))) (.fork (.fork (leaf 55024167) (.fork (leaf 1247920940039705221737177612408) (leaf 140204578398331))) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 125907840344261) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 452771472107) (.fork (leaf 69825498701855) (leaf 139103053717709))) (.fork (leaf 53002939) (.fork (leaf 121510062301381) (leaf 4227441)))) (.fork (.fork (leaf 467805692693) (.fork (leaf 66526963769417) (leaf 26941189365777))) (.fork (leaf 62129722466349) (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 460288582399) (.fork (leaf 681) (leaf 62128917192783))) (.fork (leaf 475322802985) (.fork (leaf 4522493) (leaf 4235779)))) (.fork (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 53746059))) (.fork (leaf 54428711542787) (.fork (leaf 138005152948451) (leaf 106113677893785))))) (.fork (.fork (.fork (leaf 40133315338245) (.fork (leaf 68725987057741) (leaf 136903761928345))) (.fork (leaf 4473289) (.fork (leaf 56711925) (leaf 47245819920)))) (.fork (.fork (leaf 133606032564323) (.fork (leaf 132505178579089) (leaf 137997098901611))) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 66528037642343) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (leaf 42414448713) (.fork (leaf 66528306044981) (leaf 4243789))) (.fork (leaf 80823165411331) (.fork (leaf 138004481728683) (leaf 4571545)))) (.fork (.fork (leaf 56498907) (.fork (leaf 4227345) (leaf 124802288148579))) (.fork (leaf 54483429) (.fork (leaf 62128917192721) (leaf 478410187567))))) (.fork (.fork (.fork (leaf 37933755179011) (.fork (leaf 131403384971311) (leaf 66526963769431))) (.fork (leaf 136904835899593) (.fork (leaf 55990941) (leaf 106115288703145)))) (.fork (.fork (leaf 871577492225609515379708264480) (.fork (leaf 112711552966797) (leaf 57826173))) (.fork (leaf 134702322065461) (.fork (leaf 91818415939715) (leaf 121506840682651))))))) (.fork (.fork (.fork (.fork (.fork (leaf 466194883345) (.fork (leaf 4456897) (leaf 4243813))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 451160662759) (leaf 139105066262651)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4456873) (leaf 58384765))) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 470624609051) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706))) (.fork (leaf 102814874558491) (.fork (leaf 463107498759) (leaf 4260217)))) (.fork (.fork (leaf 58384657) (.fork (leaf 72020360470531) (leaf 138004481400955))) (.fork (leaf 4243757) (.fork (leaf 4440549) (leaf 55417431)))))) (.fork (.fork (.fork (.fork (leaf 84122371432583) (.fork (leaf 53188935) (leaf 4334095))) (.fork (leaf 57252663) (.fork (leaf 4587991) (leaf 1010224359954776731096469012504)))) (.fork (.fork (leaf 56335047) (.fork (leaf 124801751228515) (leaf 5014111))) (.fork (leaf 54319569) (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (leaf 125906229502117) (.fork (leaf 476665144109) (leaf 54628696190))) (.fork (leaf 55810695) (.fork (leaf 4473271) (leaf 43354087511)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 827006209981051255601953849358) (leaf 139104933028021))) (.fork (leaf 472235418401) (.fork (leaf 4440499) (leaf 99513654517813))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 133606166782051) (leaf 137997233119339))) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 140204578791547) (leaf 124808731320451)))) (.fork (.fork (leaf 50467438656) (.fork (leaf 116008879808643) (leaf 452637237995))) (.fork (leaf 4374793) (.fork (leaf 134702322327605) (leaf 4972590))))) (.fork (.fork (.fork (leaf 4407687) (.fork (leaf 53328528793617) (leaf 911196409186092210184164016176))) (.fork (leaf 4538781) (.fork (leaf 467671458581) (leaf 131404458745903)))) (.fork (.fork (leaf 136905775325399) (.fork (leaf 62129722662957) (leaf 460154348287))) (.fork (leaf 138001528610971) (.fork (leaf 4292961) (leaf 679)))))) (.fork (.fork (.fork (.fork (leaf 34638307647519) (.fork (leaf 96216999387271) (leaf 4465183))) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 53689057392) (leaf 455858856691)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (leaf 119310501748873) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249))))) (.fork (.fork (.fork (leaf 132504104607917) (.fork (leaf 16476112489837125755) (leaf 127008962797667))) (.fork (leaf 137997233135739) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293)))) (.fork (.fork (leaf 42280214599) (.fork (leaf 92919001391241) (leaf 53332555735117))) (.fork (leaf 138004750229731) (.fork (leaf 4522393) (leaf 124801482776643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53331750363153) (.fork (leaf 4456951) (leaf 478275953455))) (.fork (leaf 132506789388489) (.fork (leaf 55974555) (leaf 101717107974297)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 57809787) (leaf 39058595863))) (.fork (leaf 4473305) (.fork (leaf 78624276406403) (leaf 708149458509379421723259224078))))) (.fork (.fork (.fork (leaf 88521223397525) (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708))) (.fork (leaf 133605898084451) (.fork (leaf 990405230067978467210733617168) (leaf 451026428647)))) (.fork (.fork (leaf 4473337) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 139105067032699) (leaf 65427989127267)))))) (.fork (.fork (.fork (.fork (leaf 50064736314) (.fork (leaf 4588003) (leaf 4276489))) (.fork (leaf 109411541508227) (.fork (leaf 911196409186092210183895384112) (leaf 4440477)))) (.fork (.fork (leaf 57072417) (.fork (leaf 66526963769429) (leaf 136904835670185))) (.fork (leaf 88520954912905) (.fork (leaf 56154801) (leaf 45099130993))))) (.fork (.fork (.fork (leaf 443375084243) (.fork (leaf 57990033) (leaf 4489645))) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4522453) (leaf 53286355050)))) (.fork (.fork (leaf 118209782145159) (.fork (leaf 55630449) (leaf 1084509830141125496230477217846))) (.fork (leaf 66524279136309) (.fork (leaf 4489713) (leaf 97318390276241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626072694811) (.fork (leaf 119311307448473) (leaf 4211019))) (.fork (leaf 4325753) (.fork (leaf 58384671) (leaf 4440571)))) (.fork (.fork (leaf 4555237) (.fork (leaf 454113813233) (leaf 42334217674757))) (.fork (leaf 92919001325703) (.fork (leaf 4424089) (leaf 461630923525))))) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 140200686117047) (leaf 445120127705))) (.fork (leaf 53331750395921) (.fork (leaf 58219437) (leaf 53332287348821)))) (.fork (.fork (leaf 457335431929) (.fork (leaf 649) (leaf 139104664461493))) (.fork (leaf 577) (.fork (leaf 4563499) (leaf 34636696870927)))))) (.fork (.fork (.fork (.fork (leaf 56875785) (.fork (leaf 1109271653573455062323789299776) (leaf 46734412161093))) (.fork (leaf 133606435217507) (.fork (leaf 990414902064898750246649167888) (leaf 55040553)))) (.fork (.fork (leaf 137996964618331) (.fork (leaf 1049843277800703140339202981928) (leaf 58384737))) (.fork (leaf 4342101) (.fork (leaf 138005018534011) (leaf 97318389293101))))) (.fork (.fork (.fork (leaf 125908377215173) (.fork (leaf 65427854876743) (leaf 117110136348821))) (.fork (leaf 4440501) (.fork (leaf 121510330736797) (leaf 4260209)))) (.fork (.fork (leaf 62125695688749) (.fork (leaf 86322064891931) (leaf 1010224360840251973481320742936))) (.fork (leaf 106115557138605) (.fork (leaf 4366867) (leaf 69823216607263))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53331750412305) (.fork (leaf 58039191) (leaf 4268551))) (.fork (leaf 643) (.fork (leaf 53762445) (leaf 4440525)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 138005287166179) (leaf 57629541))) (.fork (leaf 99509896421429) (.fork (leaf 4465183) (leaf 464584073995))))) (.fork (.fork (.fork (leaf 47380054034) (.fork (leaf 125909316690019) (leaf 54843921))) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 137997098901595) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 62129454243913) (.fork (leaf 118207768879239) (leaf 633))) (.fork (leaf 110512261243017) (.fork (leaf 437468783299) (leaf 66528305913909)))))) (.fork (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 57432909) (leaf 4276569))) (.fork (leaf 99517815234611) (.fork (leaf 119311441666201) (leaf 89619258433539)))) (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 62129856897071) (leaf 132507057823917))) (.fork (leaf 56515293) (.fork (leaf 54499815) (leaf 7129))))) (.fork (.fork (.fork (leaf 136904835899561) (.fork (leaf 106115288703129) (leaf 871577492225609516479219892256))) (.fork (leaf 473711993635) (.fork (leaf 109410601984131) (leaf 56924943)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4456849) (leaf 140204577906811))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4555257)) (.fork (leaf 4473257) (leaf 58384767)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281874,3961659608259595000986059673640,127596536630518583343,8451416384296690532723298357,147384471648,109803245665,36775956587,38923702380,40534511725,43219193966,49125494895,52884050032,53420986481,53957922930,54494859379,55568732276,56105668725,57179541623,57716478072,58253414521,59327287418,62548906107,64696651900,66307461245,66844397694,1901354979457,1907260625026,127989809984170758276,15624128417435791,15575371702440080,1038482444534174224814227,303476245283290184458277043,1761687081144,146312695994,150605435068,148996395197,146312433854,147384996031,281811264703101614960239757234191732929,117857095876,133426352325,37971087502987729356439623719227593,114098213066,103009051139467647226066,281815159004974887521045105129060307156,244597424051107799771622916636940865750,252573684006177816238196290913606439127,8153984033592630577723019482,4482700129461215894136961126892461297884,281815158975264327168581929053797486813,265865153430275555696232120871325012190,148461097183,150606221538,313717929374222723495298551660548100324,15324652449206515,1797660381430,15320253865824503,311057201673539447808240220712296157444,150605697285,148997968134,126769088193474859272,133427400970,1846523040011,1834710438158,15223485031092503,145239019802,281811021314183953288591506789509632283,337644682622688423273093138116352282911,121467801659600867616,15421421283807522,90882677945258400215863650326554063069792228908060639396839875500151080,123125328636371276073,15131114779873578,126764729727234609453,4721985020816235739213540194724495855923,3268289863133344097525284802868,70581075010332554258768285503801,1051739546661867618931005,147386044742,3693336544184602952,4615343940339763719919879950666,123954087878666981709,133428318542,148458738014,114098475359,1393964740100260887103775631151765384991078,311059716959742275538589418610991173992,122296565148254540138,135573836140,84776730019711454914702035512877163176652828840301,302758885973136479695930529581012920197516988785,127161046494980149619,1051739115552189626388852,8398524109233535368553402741,8345329897430965788102201718,8015285767888661174575796599,126372767029025149304,8371927150906203168004215161,8121673306050084797419721082,8148270264377416997968908667,38682441475266792854423040603865357403099525,1051738754028333201691029,128386126751916298648,8451413137669663191098036635,90989004122520579011121121537226811674958311461278,1041729071504341245628833,121503834854666342819,126764681347112178084,123918058929422537126,4971874301383395579727426818471,244591987919667144500475095206665294249,121936281575574475178,150607008171,3367337155829698736964179202476,20402606517,1870148243894,41945271053836209382297112546185656,3268289863133308068728265839033,70581075010332608579074835452349,225985960004830868458990729612585734590,15623750214062529,271179793743935201531046476141237637577,145237971403,120674974606304743885,69235813991036703948119510979026,303082726124846467286565897874597745107,140939792852,4736615763168766612058005986942802563542,4692738435204877347167925724912848835031,303082563865569638664074849975632400857,46935259005056291691348917409258768979621345560441043971487004086464418284,120540926445,133427139054,766340951912568504404834220653343413947835292019855859,135576195572,69235815202176403069772645077494,69235818830280045900932190638585,554669245434732541922979138516390399]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3630476228470664607552231586236360450769750209951111918506045820850688914711873530894480157440916678192666372468262559444427711152391366880326622243214129905431712726895002777815550559193027829579560980744868855952672595330664257030168708877326363330312953023305557386370080655936762603488721536035324733503656760695659285195762201813521554135778409652525173220345092660450936177732352306380316831007451666463108951102933104604384436685735594955110657168584977500010823758006441884711025679764180751070488033743118281849285946521194250471331106454137441643513340919993139949235510223166753755036423635580909728069061451657726903609881761055937188461256324736610809244408697055442174789270911362771920672759445586327160974996747569579059235696663951662281599604611433350459592210264643308172726124956770054713936323489695195348340374512969735002294646057190526947213949229602048763084828858696690775734209468205685488382851494160826944746650605937759203164049628384745811325059390237568007619685803574297185508148485709378066447253032684017834870571626234525220760179536776199552144276036687409955632821629611705280837318333967750172562092013431039660837675574970704707657854257878108447827800949103178467359442614846659468496864863002839350235694267538624979469490198821029995679832321354388902829646206224670682793875971710070345683974690764540112155313008636683358725257532869160405240956671238687118291007274087757410350068869307921974518445740856010198748880416677281173504609265536512901348090799182885036730602726994427075393483454707697555495099202267083862468176337182697550944156486031534660121601775608582338327328176515981712537309467640528459450690947246834996584454265808742815236790552124123390052311149927990081528890486743416747226312490276312362896595551318891235848322340189236148072792380653428508142616780783790309910935230546920987555377792718602552466476232266963408270577335844050738555322681260103820431077854155044077071374893896324607190318866679807235651492841063664895907353224294208293497118351000548897188630423411604872231118322982134271619375438334413405288741091432967614517228678965242395921788305979899560437502979324370379067123644816493103213509653091557767838207503082698438604665493129512958558117427029140519802517211852443743775156282439730685010955652236013528284877355579797509819977209229938342152370376357390065036919328117734771021954958207869400970430931378861300691818403123792171069890525202175620581377307804298032998860511853579446362137417418399516058678339312940090127290772527422694463594513382238097410469555981936223782815333835582516951370953542027052794427685225117973374944859753471287745446285168200328718687933399544658379044156693759579736549807722083777887875985578617281856140759221553742288690088147074563582637018843815859272842806765211461594938083178115945641896913857469053648999392296857527920554633203458635649935751889771707139592015739458682521747661385281149138292521919827965937462807870238082338688321370481136351455176748030645160549900601942118769668200122755939558679440101494469732166570967140185469280874183647727473422964667967540346163102239642247494350542204537742937679765231608584598882177339933300067614434100542045323150386987564329580747523127338735130472106263892248924830478545679736417957288692366242924440956688646718876053141447782856740186258066636957097173786314522571658707663008224945086163221974109381304349314850924151437995329433864410270737370793936903318027006345649554664066858)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [147387617797,297767842154857184562459473043582358022,121900248380509000200,148457951759,1038482426519775446143512,297762730957926503398663511738679300633,36997412994932236559293698757726751,142011306529,1038482372476579113144888,1845986103865,42269611266746657269405941041074747,271180036934751020713509114522490376771,11169770107251326285539671835150819650293544175906856366307442528845,67237149145334869059041965596307346540899144569435,233962301564917945434110957298710516317,4991683760158820886944415486558,128386078372599272035,11419359164859529434992665912137157039306674825,124314375698778886796,147385455245,2308597880853466532602515460541891543831184,4338039321449963725856814862993,4337971620718603565688125330069,123918058931033346711,4912455596463784758257938600600,297767842154853557047076794422966358682,38682441475266792854423040459743572257477275,29857420400348812579478538015904412,27585869709377320450984302746440351,249909548939914125583305533325630411424,37970849813664483375029323816407714,37971156855437289494456716139041443,244591987919674399236038446894653280932,297767842154857184562459473043582358181,3961659608259324778411347677862,2614616411533125878225601499815,4912437462133768681051288769192,4516285764802221305012859179689,2693854246634682870958395888302,3644650234838908665829292249776,3248480404358026903089244672689,3644650234838872628229737812658,3644650234838908665822849798835,4991683760158784831759117456052,4991683760158820886948710453941,4516285765982939033117443494583,4654951975344502349295367426744,4635142517454610866992379990713,4635142516864261006841076126394,4991675297235325671585865274043,4635142517454556817199781778109,4338039321449963725853593113278,4338039320564501984921908875967,3406956072347351475513652417216,3961620920271913868842934473409,3961659608259595000986596676290,4912455596463820795857493037763,4912455596463820795851050586820,29856974738307892383682901658997446,36997383284371293782235699459920583,1834173502153,1881960846026,1894310384331,44461379309302662587322272380752588,44785977091124784314196519618745037,45434994447018386152554990564086478,44786076203709068153779755927016143,44461557650050641426996599906439888,4736716539004507844794726368940751524561,42513000181990477314493308056507090,43486734183713736334517103643923155,38803245693227757678421519636638503999541972,2918428407213271075427887035313955492238037,4736724327786593931330864671223300690646,350936555694264008684753275828303762135,146312368856,146312631001,44217990394058842542234905365320411,44218069622222537542325996582736605,44218168734806821381909232891007713,139865789157,2836760639152245844196677129530331121488615,138791981800,138792112873,343625801717446971383782336996761866987,43893095480028267547037878207058669,142551323374,2891205817859595998350817066719414035321584,144158528241,144158790386,43567685481380364176538565123379956,147386569461,44867027501375695995801217406472951,148998230776,140937302777,140939924218,140940972795,142014452476,547221897164575450549104420306555645,125539552712201343743,126332283006326477568,69235813992955435547764557419267,124314472455802131204,558093268712135992523297119877665542,127989809983096886023,8615846824533484254498001672,123125280256248845066,20317609429279793727313143730333442799907540036141290253,36843219267795729181776880734129774940721937,554523564621892117937061686239761171,554523564621893003380777224298435349,306681002312338699365871049618577502850099811095,37202557447264359055945085551459665806037786,124710789224084607773,125539504332078912287,4586521565243464228630873813984763253538,125539552713275216676,4601143073207005451210001295472451392295,4586521565253371375722615702271308927786,127125013299914674988,127989761602974454573,119053577583770800943,66314175143901789397270967456562,4480842665706300445919923415261466694452,36472992052585609469737219363277668569781048,3049092192575986951805936803254530428998458,2967424424514961720574726897470906058249021,2989202495997901782236382872346539223782208,3010980567480841843898038847222172389315395,3021869603222311874728866834659988972081990,304413576891686011279253352534727824201,3961699507091521096030601089867,281815159004980933183323050765439996748,281815159004980933183323050757386933069,2308629782568803804637782431802339120911182,281811264752620426047860531181550572367,297767842154864438117377160818630595408,297767842154864438560189097180766671697,26773998937976215624573411356119890,26773998937976510772478590708945747,40729594281769217737377141439009620,1393964742615279677956582763721224544424790,220661827365028850651958753277446886232,2983742022928502843902371371431153978151770,366887292624202845604939561667837629278,3005544026357473576047363135114132470993760,3049100169323353699370675084865398802060130,2983765954874533514385707160238499305460580,348271771372936963457483504523099312998,2967408469316297797656129390274429104001897,362234994638955640049776236956856423276,2967432401262328468139465179081774431310703,2836744687442572381413774947629590805648242,343619473387689757902320179812118106997,356911753345538916631358250414921552763,4516284557057119418480484127613,11419370053895838624311003396709908043408610175,90989004122527890414204376580424069034048866063235,84776730019711454914702050021020106358311085151109,699389860109333570172621569175403847986777805692569076581723280263,281811994919366157507995793282596869003,528804409456555926211287964400587667,69909253375505328485190044750742,8533844406189608695457747864,69691375927705657841269740213146,362234264541587750314951799998160933788,271180036964486970131713954655714939805,1051738321682768973370277,121467608145554379688,4601143073207005451210001302069521159081,8615847119681389467405226922,29856974733472189069246165476152236,37676168022460406878449888427387776514757549,2308641084900990620323822835560223750755246,2308641084900990619114897015945594576049071,1051739150345117590459313,2967408471263488363485682428203099401065394,233962301564954213651421278132505646003,8073822667487398333969157073432521316628173754,70580908382810644895949970019261,40242836246231324307301269463536575,40242687687381390667784776989447105,559878120758468183801602772959040455,1393962083591657975272665940582864705295305,36472992052585668895694808339989382037312458,559878120776602071095822210579633099,2439314167962716772951626198374783740023756,8425041082045989695397925837,565394975812547989158280073147683792,3010980567156293577258751758876491555902418,2308629782568823617723482925987616550818771,8424816769656296485252338644,8478009210553350222332924887,658560318515705160008296009703722559315198462221194201,22068053987224314990913578076607451,766340221607835545585900110838484698430331395510211549,1041729107541934894617566,1048517509358860717888479,69909257002875335211928843457505,38803245693227757678420338630653635521319907,4446978044907077190044716045284,372869223916712185379254196086606140389,27585225986601521151303505958015974,329669314529093158654852810641228862439,297767842154853557047076814216054707176,297767842154857184562441458645072876521,13756446302973850463474716114629110561622202650696199541740,225978901399467791160198382917081764845,317876188718921790901635134230184412847604667376,38803245693227757678422257506401452381606897,38803245693227757678422257308210083428471796,2444734753725736317776385993259233131205621,2553625111140436626084665867637398958871542,2967432401262328474184094277154920304841719,2967432401262328474184832146917868686906360,364890610667323539171432352405479232505,2439272291520546181833897151003737662166010,613662988083073577086339528817298108046023111469798395,11419293827322253826093745420911149172354454525,27098418441924980053444575648846847]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 16778569941515140849234563388988119587636102489943287994203361092606427749845166869960798212115464109867402591555277444689161324655064574537321056765519573879338870372245211300259448753752772506304445869647384042168999055333195199514050486903649703790718640037784429752703400511573677283670243679967630212857747783142580320322378436985651666189660249853736605913896578985527952742118098718897179014582673496342611531062837795885700241363885236558855743624790801000717061763346506511540625906353728889160103433686595846197315865154629396699474004332907249914580334993911557817531848751567422761650558138113595217521245501806993330561958824493846547153425430817699502599502607508236971135312980377144381850274805265304195651266234296971796030882555953770139531630994195713150229841051632824644442002693147305129021364964897864627962275379647018596800017224438067895701418726735368211259132021060622926065189307064490269083460429003908359153361586385877296526698244286649375154612773474688089031695075886948988527704695988508131818895062319935028979596090116526537030336900022829349238143965658437711747128216035437801068005464758153016304294133243756318048731713469472408698406654021014895819568070564208474986846461997398630427876595989305829256695424583160483653546293896068295914739861035347157764896227467690062402868158898561541123451349731918863007357475677737418471947272731289745263928507409163603895926397206909547394638376875042601879301759258403968854427424214450129085464235679830738302900379599474404776999655798783083852938522952780959847255452340863053619381357509341064462744277068523771791193222652018144442139519734714659597434037980001493120146157271281966781504318721158113972382478098663280811882354667616285880140628252271375561766841321962827574874986009248159703947453295058830108404303909905289638654201108082638161848839645028502358852343381834668797926187507611814992206970527975327648339442078430989108139264096639883038924506780559581991738506385257023533431449648176804156454580448268224225379976510686861427065073043496259586361121984847856097704506857571267405449628322896542054674050912917538650335465550610680522445392091695652637516012552616486851047872699788592605355350953785916039717341647675254840229819260109347604579678989722795958944535257089811397910367622202887461348943685042059823889146289049809040001849924768911412429033410055282050694513651887362839907768715887328910827154037897433760613826659722296647670762390513325296689404283149605262055643276053851506369016181115643918721075799098397839053348157631007792108872903401848900610885553993906840653734993627217305337583393680171268912748044094510238014182931949513659552741433090393947558349056944272531716096791381745605361917707319604956645539608044494202611519637864603949479941128430771375082186549840326442021838540987042956168599930366856892889026794122919966848481922004683093805763237142239681514611811690081983596228539689888152050583366943609580027699432080548067560619457960028651033096418146672613128842890653495911576726208387594240525124227672437828596667081674159245771284823697605943727348113512713632393208268695274304083641705918553007246115310667428703006893358833725814667203784317631496640843375359715301460176564926933681792725913326458372425599817729772453534786693505977230226207393499045930789350994178136579245439741362914373117182684126590609903939878883419713320201003460776650291142822722790029256251760407621795103477185856160173496960447807591941764905210855172751691565059213769841804650270211808787346271370614244720585969475727530375561065637416554234978103869490830139643243906356296097058501511134967698156433151037139074319878472617235097790597086886282671567874459428925416130905232436243618377214899601440283512931598580637234729240440326794341138954850160112846795359459242134483635239789792648)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [6277760300089924404782685617646218941519150269384574735360,64551319513739737081937863480325,40242836246230734011486512979809289,40242836246230733993472114470327308,362234994718233369408034506071582577678,281811021314183953288591506789241197584,34400759436557670040780546606634003,366887292782708737477606301156369896474,11419032453906063925212251329823241649951872034,70525617059532784101078759544995407638872422356008,362231911494812392124038972763471189059,330331980851130362544312008465672574022,8615833542823565050775147609,1631436289504751168270377260731622077106806908810007646,658573107011887293368511523666604914882548658544055394,2308597880853466532602515460522100334531683,2521395088601176248318687021396449200154801662071916,6101535240999477123354075722644039354787181838289545839909660454893032099812470,173086936721102476723399191274286866193139825902307137590400,173086936721102476723399191274286866193139825959482280023172,2308629783298970550369242567064440167208074,6106099851810110820508804674604603281848791119935264527510,2221485593217756065636497792787388205634711,271177359656683338692977124710313366687,302790409756199321482582093226342298154254308517,22068222383337875112896821497042100,1676255429109109260498482363024176711849967727086376120,233962301257902770029094813657891574970,281812643976286560061907439098766038204,34482156471229982899761371091801279,29856974723800339592255804840252609,24309146319506475017446964848461298367667737794,9833215819299001724662858401017272291538630223804027376839,126446507208,637617001167834145900159624583708732914246935519171789,27585225986602111447105068570645710,2967430406040942752696154964602677319800016,11419370027307789866744047077395905948480181462,90989004122527889765097938574527782651182913262813,120309333018770788673439553267944396000,4480842665567651161519960793686439204065,11419293806716704634923194378511836055615050982,297767842154853556899502841833289946343,8631829106262572350326595003270679236843475187073389303018,38803245693227777485462886108519046370006252,74910032724984567515392592784740554929069934613741,4736724327786591513478630894235364529390,37212286064288032692953225855205247503406322,367550121552175152984178522314863154420,6277859095411165738428906736566172373154893040637814347004,13364112482025311994312601148992771479673917780395671000325,427146220021092266730465790753367476969230408187968929504091070637455827800582137156877,4601143073355558255924246935057416066333,89075981407006541631097665012867183860522635447034844484097647201850658,2497266305552110165917420495691206671010538245428520,1400966981459685726234782632186998931136631591185061161,297767842768886324823196555219233150250,2047259024915835941527102356384795412043052,2472506591164687157612164326887615296999139970192687,32453915510862602248077800548439345,27585275504202649700521749582058803,3367343201196612512266693285173,32454242362094036470997618780247351,317876188718921790901635134230508689612961387835,2439314162932590058354257566241443509441855,38803245693227757678422257596473444929017152,745381921771748464978691547244665941583890739371447618,218001829662727834747757170540064904515,1785882288252054406883970969004665204741445,367550365178822037176870511019734177094,24309140885626566414948164072607541318466508103,8424813521750158885031613769,2967431071953203042390838193902156728079690,2983764625565408088637080175058881602229579,3005542697048348150298736149934514767762764,29031964064707108121502860267984834340312271523599093039698039880849073493329831550122044003661,3499181834509168480746087118645334624127492991770069158601683566316672421809520208607548750,307796251955655624590785868737170799366794745167,37572784662474458887204366086505833429833043,568411793384138112089402574144179093892514440084589538566299278796318154863422743050650084297370392452261960347743996830913876,38312214258677607993025849657743033727030613,29856974723800044570451415052883288,28272963882778205114601128186436469010245908616942985019945319237927408986,27585315107403574456169878897956187,34401264525766285732600836907079005,281815889340086509986270030249277527390,93308796700536303314836657327443550137094066019157168900187953698018655,93901915527213617390319331659357982011914083196453061494772233123501408,29856974738309073029397391865189729,300704163040346180023261195068537083496918783330,2521466940747445184735869475533181681845990113252720,2967430403525418814597585341019595368928626,547040583436076213825591838753265011,34400878286054996355003299541554548,36348613544293647046421249882330485,281811264752619217122040870372619064694,4912455596463226243725028267383,281812644075321763057163908501019563384,136262178536884356192017247419265717625,2047259024915835941528430521958102499759482,22068044119972218252357406558819707,9813313462074177831624325170201833363219518844,20771574463036098655009667813741949,1393962083348150193603015755314243566998910,11419293808046257238404333462596076967984895359,20652850137244423377534848086632346714016516336043267456,126764632968600556929,69017936546041208619382311556482,4536115777825355249546074101124,362234994638950804198923845641690584454,26773998929513734887185240662578568,26773998929514030035090420015404426,3005540701177430095905482099562093550933388,2814930727371564408624263551956179493164432,2923821084786264716932543426334345320830354,34401264523347253393620483181909396,4912455596463262281318677255574,1339479681550923615211037370300354762118552,3262538640393583822119065928824977484735790309027052734366388337087897,230320520194921423397440300035626740681376344770714146330140657829421938975928118998380792992863649,1418091169582039409928548639903269593411019219286009037665965475,199140794345482287699634967885259408577796373583270,32453915541088109462127916481746343,8533844848983805534306932137,93025709043655674522577036281909196762384581065792955616323770612815276,1948302128079476601214873703107454250960993355666569770305685093232827722727239082986776588247996929455,3510534548800295212599418373209809604326944304678394333779796409169870755100764657753888181,29031964064707167448665994438172965974977396337522898440593335794910704589364483861674679440826,29031964064707108121502860267984834340312271523599093061478770468817812303585067606187811378623,1948302128071327463513365982652254333129727251191612855402597012976648653572482263061508916193748161990,2221506862813077259319000716537446445880776,12848960475441717924639210811975569468245895325683843962313,1905377332597456377738124894902133439707570277911843498013882227698285976297678357891077974554455414225,1948302128083551171948121651574620014354142388923747923587197037282508389096143281071280352909368333779,237829849618579410310327725944203779246115063396541361558072335226064855676992765155521704006620629,28665297587934865229286777327677764008186853715326532924722447383893938873697761586523368691158,126620045034866934699828333821519914500585895187475734859066919190083351931310776522020155079735483266018416089,313898260708782545712209878884870376852080661985,8544970849147240610640122146011962277169942386876471214098755291619834917925553336326734391383522,428481804898071920690415283339695040123390512608981977917534614564136586571945326253539,69691375927707477293315879179752,8544970856607878388256469614342466552097531164607215261714176360246287039504550147071582729770476,29035268777916771066412766132327181259089687594225464633241922094170331727809860043563161720301,71880021013649047886561135237621916982101693410507420875153842732867517825032074997210053212371331705231101007493792372216,1923695557376770399503227735240035786842357891746969185064378507469905856266960519560172483717630105081,1948302128071319505491428601905020690641936534596242840717217323437067212393049809324266229066687944189,1057568302900681832594151925212916011049828626896440842357934963340122670965384994922375561609653255545278051751423]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 141086747462936859990171992508158827462709259002654006544552031752469792068634373708273621800882369259694304623300262250341279799157669115713324164136826437091282938411077466006166818487171021702949651426396736869155474044477701371871586427773809752100811045670933428608602613183969133940247812053309377612512007123665176703639524102041473021184479795581339064110835228066983450462667234445188147312469509049626053042754163806306488440810197619651172801690666602542767618659353797356832991208953705547483804371252519743732621683409801440216891392567349845454764187915815092720694263472048050211800886698945904163870047296381430571026370967519179663627671680039649690175101056612446006165288354069759031488050603567641705202802006698057163667441809465689882051448129450230811411830187194105197311724226470146419203251227820667741102050825601861646918517261529443785252551222504345585751001163539362585543651382791414780716557452985992936143193585172164528475882264954829025755680721163826259094727969759495154501219506509117836108740496568807410140071314645717531373146969049677142145986369510082792190140927859587734573939992736904084427321621890814354812726993843644080492303263605204046962483955699425064956285076179529121753296915507173096800977941709448288180426699415766344575114475736568907799609373781912425578948477875671357663821492305506447258215962657554467833944097102151282227569185286059722614476275713103205482017108537665471881655535737032196831169127267968806375128588365303244830844461288199520656008125318125688115546508369518315468911783225042955520344807492173898158681308644059683170196684190869505625754587150764205167931089616789618642718385040881682852157340497775257290889932480446445803060899436070914158405300483579644524517954516467004565632630657991051819785147093347675594792681028035988439557701592157244329251899627470324998101936016982888354292508396909614218263162242840878511770098796969319327965109087855378426398114650638593085091136397682786681954844929362105931177615603642775170283290332615668900052027203365392425259498433913267000517340235922409616344602438247040030646832354938929341837785108179294151120679798730500516654650051067401549252984365260891790880538729605041474962877651132127094208784314635370307860420268156191357945138022695296360337495663146261121106108873927573337396821863497121426011137160769754959927730290178978534705673418198676226862217944176498279940133519786718208004127249042703514789615945545589627068572358372947955509767555743593828606813423994198717250213632618340331721569209734503015420036168023676422549720700389043519620388777430042839400629849161662471635136295699869139153000867818726866916361576809814129828677531051334925387782018690407415771912225744383386716448332409513712915081506673527550559143095977044764355860229140535680509077017410391981409832829086376819842038211132946816043195439997487618284368133073773281186461415730577138822668323869198517466554382611992886060266649909316704601220830611419107874286787651456396635070934254521315622950137544350687697537468752370503573405363138488915554046886152019659089445066069984763723797146567870968099117092930198363942950578464665280935903509813786006399969864755391696179074364442599602076602413847959532921394408221234866474678197853751149985683156116838125468262780583727628657444876588740855794477679734677491091632499957395305687833483335604756375439385873867429005651621476528295519622534458230348723633991324863415555889075679153228831406147154628990110607610430505337275686071329609233185282476968928487303336820021545578)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [11419370053895838861995490939502920824040461835,1948302128071327463027654253820110271704490813378148699689749204577306045949956584122052150524393920015,2967427747260402916223941404964564476466705,766335836433808604888663175645287968881095198696019477,2967430405716394486055687212578685037155863,24309140885626566414948165253199162035877811736,2308629783948007657686096020698923003024921,1318096325729566054259238953730192214886096858634772890458887822,1948302128071323484441762993620149566592981753247912659046441986062297008362883293123725954376305579666,1631361387635002802742304345586505555779840617553237659,588838186758885636265028668138554847227920745596349695943041908655597881924404996370766917342436454676627979320815731840489221,2967432401262328468137103725624361966475015,89161948669902673846062434583161526142198214661899,2480176842891590819779808888967119020128072613598988,8207183557138646914501285645,2480176842891590819779808888967119020128072613598990,2472506591164683164654126553410762443638145026201359,6303460130483168634055979039860689171680176412835907739571326370272605699675920,8262797686615782008771680017,6303460130429248740721677760271355141506137151164114897067818498527242458601234,13731884475261823062003567517894025399295959209873103755028,302790409734931267882000147081514529262862964501,37212286064125713933346909993214386425141014,2497266305541217140544584393113713969313226487338775,659895943099985282075585363685380271445130847971345923118039406360,165927108565574592062702088982112045791522059105354054211353,8544970856607089156786921778342695999372254988383313476058971053226794571322945791514735024379674,237829849618081965657115794359364766229742027657418979343095001078527278876899676280753288592332581,44866601641539258293760081205139238,3451289536471875285792967158278383979812665387727286564490105255630650,40242836246231324685605836648912712,39516261793208656955663276846211410399159310319004030641482951636250342964545077184447128605012915295038096686640395128034867206526825,323717216609965317780793563924163873989913070133281019015028336185438922370222442947657617717561365497204245522189510864895187327628973947,297767842768954025997260547760104413052,135573313409,3961619713264771834852264875906,233962301564917945138891001122389858181,2496984468690719038062409585368878395443673909270408,588838186758885636265028668138554847227920745596349695943041908655597881888484939834643378414057217001062822173628512746968971,1318096325729565688794539526595018076862191582042385765955114892,1948302128071327463027654253820110271684744356906689426870395120876353519726965237635931326229306775442,372202663164069242732033835730715383699,1948302128071323484441762975526973028646505638811427896040542825795566522238141438846076050257389655958,329669314529127012267150881179784615831,766328161632070850193198898222350370908311257701259160,11169736361552393853588130775953764023676803874859246883770512545693,8153971047084771899872647070,1886785701436805252654677646775603708750409037570761862921173566538756603972215990559040746539536455592,230320520194921241272231653873526341981822580065816648604499496691341821618514705976104055004567474,1886785701449028961575145026436936913453584498679876323812722179085538040914813889867332426223969212347,244591987919657472651088220817162934204,28115297875356596834989215560733196042702951668190508862853942385728543327473346798810071930813,4671455130729634323783558246409673135872487655844112785635158146977194793063999079129606991250579444841706104598719544064578000834,28115297875356596834989215560733196042702951668190508862853942385728543327473346798810071930819,28115297875356707995394883384280802670848560008582048002039221400670021206753994395414526269380,297767842768886324380366606657610848199,329669314529127011824483075406943393736,230320520194922455440289294954195666645514344765133300108866463076187092940706640040214339633911758,762068185670480891868164426596061123648048096508855248203719225346335021011,28272963882778205114637059206242097507114417593229452390200580731978225626,6277679481607007854838195223125228572061437874644267571171,766318296094605451030053127822903878407445277968177124,22068222383337875347114789251258342,297767842154857184562405385863562270695,8163058316718297840106512482122558394690443240,271180036964486969688920021700193294315,297767842154857184857697454617018767340,2967432401262328468134889683972356111701997,40891873363220765341764092290701295,2439314162932590055935668003166453462210544,282478474928658755051396314668097869809,37971087513869094894774399753918450,22068222383337875347116988274513907,237829849619574117669448443795729982220964647085418447703515256029071107839674863849974790329833460,52304907822814630794277700147589851949842407880383309698345624046180224136919488502,27585315118283906832701541470312439,362233777476504391001411351854187452408,233962301564954213651349196349211908091,36348613544293942338454814940207100,297767842154864438560189094981743417341,69691372300930018442830211553278,3532999814644319522102159003576186785578772218845206591679408965656932862568175266850510847]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 108832847119900636905293419948245020137638786182150647730868071855757636427818508451273344983762630267387913099202184800503036802563174038918970826413376952366303277370451808875746860509029633297386045882982286485424367458781108885221295781518945156615355708240157068313187018441068258137139965947232191454168296869973742412215546004619812419793267985149633835987453056015842195225152855470085003404673149520693904243807257673801599544525460717892028296541536009009189288446533060507212848007919135773097403312614694989018657719143373853754373110751257296328063213907642973444868503821195716661133881600701791186050809303371941598379342549968592092230457234889890654889391977605780213634595573727952672185211111393397324326503255998554059021630852750101967648023326954730815944975044122732154959283148035027095091264109735770834055122440467056653288188092125477517524468281619809113556275962569528192280075198769773356078733351905590448746329950159934892639319619887650103995870037683658916246321683200674936774340332859558820424937851857960917594253692827765010022937080125942250023353288043047553688892853379674012009661543775011442989420347077517661318576560275938575654519407107070644581579004555034383688279085535180805476254402651704871602874665506481109060936683699820979464299023805261899319215736824914391129829599085780986234387781490537110224812562786985070762164625067164713948957138280058394601089181919443370114176616301077791397029159281572012885562269470405944731069895250342712407502617441767296726329909772642111737916658877431722752353102396608969310201836400046565000343388155332559083550594757256251463648487702142220062713924934350324896098286692837018122351279455232858989841366442467650826497882838613301064728310077533553444807111561641764305566825206850505497260718545195808500164509951510077191563613368738810582063708419072950895459365808457286992105324163749824658433526886617558459686436951609073710244387957176372086128806201586016090809396115066137988344705084157338168171554862114496832416058661209360800746316523649341393231576919803313467907064353578592600757114190992840171118583031079932196130140091952999529578311557469153212344356962827334670989889613649414097430864457480158521835116057524242880052326513318866972733564759229218415285490859711901347516660950037540993211768825735960835265987133875393774603419598329101839945223951588358842676511383252125792388115676880924508538788622728560873525188578143756619925137869243409994191840057896994941049312760708370729028414407550175980532584240505369879497522903192210105027562104539343786515692976057482926421490371394558682732433201636107520683557658249940343996069475122910340276288472132680024853661733351756269456479228134680440029721035530129351900830615359687127133772238430113186401070944287813643523863952099952907182402504341057809772599937750423290614255823429877050792235737185965915487524326819114374273134029003021436959253050856393275394245752105952924516919195042063980983779399765204914304619813465973022880445068710284598635716161215792712075891243508015711610252207765967109829590712879198081616583975430016309)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [70000401277695631525237534169258985682796476126147513208332532300727843426266465101424275062089947136,2814966616771087183193542832953711172327425,2918412456315052476086408713612968708610050,29031964064707108126931277045619598036767139074099106362214316778929240124750976807679450781699,3543940925889798990496706832078068102304318410778436582681929559832226567723803092642273284,8589247504806682855256201221,3532999814673962296946911949604620957740996323255665485825295890112695660049076661203867654,1043087760396198448381685787312286266417030495306844819455322233516831730604274578887240947719,69691377136633296910143003400200,70000501418396167954095726415056310524019345579934548632627317338618148620653437070460901276906526729,2582562669392993099503505863184879682178094809511500102097065130887805745133627502834550298288607699980017218061766596618,128624276910164540265896841927230940761327327909901,237829849619076733546737512586359161494261884236641817664268192546444073370814488107237514370193422,570911791224741243513593725497481232,24309206231140994810961018652428933074285664273,8544970852628502946843371084750903049823320793311686398073498196377330768973786915445353604028436,1785870989814090243561679597899646721169429,44137058832095888489216994376161310,291121297022968532131775440974873073985,8163058316718297840106513072508440745943505233,21156323115841218981039385845171628566416650147436997868961659072899277905657864124320730084773141385136933978875388762364289,271180037053622282836773182719180675458,91720067140719802919069472802616245098867533814158,546117444775818225520452430257977903455556055121355523086934411979842031560229389924527790753972216893228042077455411058940339,173312599025512448864703634474532372645110592086305536166335742286340943919284976261811448716030245426681993096752364498301589950,173312598964971265892674648843645981216085198007803886542533911141647136115597099815979379554927987522118762434158366241117542877,10924063891514618715615795877449921113084530690414179656344709069905514287789641983661455238656948356910948472831435352745799260455035428263169588891601705458,52380593887728738131663410780470273823231983931519205211148017655374845990971518148136068902555239460975435272813374496293265904268206768098768318470655]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1409053975414570233616355327740454037221961494322918429976707163077930035769087403448874368712412599178185459790393043244924569771564244763640365563378993403540558633361240656344154837343062264073475088248016809325600988880052044978497183755547217487861519399913515296222203721583863457317759903236685272414192930669377595972277342291569508802945798952175923094748257525509763603948533579404175782197206936722950302853250732522732915719310950570736728904868425881405199913897073547379009918073709839051251655697409709384548136852322165700668216331716876809345156185381659224717112181161097156628500696935633545382981227755207327360301865853914752916774152589608826267850680509108411807078792238103927025607979199283170098540888829781894916578313222806650482272062793637267629198388224202868032666722163383223559248229082864099783581642750846441816882471424149430512457967566178399227022896769881315947477346523010653681664306713579117565616199242654115299204413500633850719936975390760156271213700862142428282612474971284689872382321562838391145866790989353413527755167388547371390713818753346170747723047393138158929059357130457342974639623712716058687703894410007354750140528296483963467356012770443886033847142531459051640680947077066697469227854496262699269105834668024696374606196436643006766414140936707821436102302458283004589324594620230639202828305316719905444258148121648895642501263314399570706654181817707862097083230060202369887600179877728747348884176629693145918819057982233737949790820723124344780282160319749796180101545905300988618219583551566817096881233327698808376455146163083232672133759382786608482641465928112203869935049566112072210309576770736668218147825796742846988154452597409395575329141527036629196679511602645670331560606482306285833576727610719325950361648992710234344088371547061607850314269641552967231991164144807515698249482499193421041332434934316330041435692146692222369646320459169590127529625079635617541477184534107231969905468104542557373014526836309395922832934091732528251105417130437053643925591005721935899640416000020304588196282051198575160909448872535883027440334828482537028117081442333427771596992876943122727220301911162474300748770229630234234038400333705758524751168914645165228482468822258717900835142693947924765200015715519333865656295594193191867745898887939934480611546253854742409687211931074472648267839938221553287274817103664663786203855573444464821511527694978630911803638742967445385341545155055898654318824596355066716715460334256253177790853670516255930172656542774097131708841624876167788285282978343544513336765521529298396083911520213354513562267902489822354316455961067639813825981403129181435925751590190376008859524771720389883838369103249054795689156688404093419593517501070436985693741954704175506767403029630550635751326447195904513691016762339320565498903374395123819480934811534071919978066570726105050)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [36348613544293647046386061483710994,33103031866896808168636154989255317,2582558974101711301396409404928177315236407488700805403925983773547275131679354693354279462427198511752043282989179837119,5729409966761756082274849038948816406609812878175636348347414140852938,28115297875356596834989215560733196042702951668190508862853942385728543327473346798810071931595,421299992244994196849624447757333476943741885115718206174490630870,15960491033160224941072258062478449294839848371771254375202885436178343054446074075950840967529937850440418,2308629783948007657686391240668293463546602,372869223916701303866141886731736062754,588838186758887740614269361988942562050950318722782692795838580109507055285631654525725428808758053823031830904178557501676388,237829849618080629812874490113656947753691032635866787031420596541818130153397781520848806494706537,4823762425928791132283114849391041308491126747925296709165399315706657848651165944307759921670033027138727531600005107760609991656,21726742610469722996276615359456567158857601620790250464990998416132606737500486782539986280403932917351377401173874924945587092119787005074840555,11944375243133717401855870862027669385039487828856143766044976222262638489190153871406600343570104016540683461088133191456038387294254209005895523222755056639]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 54867218008708419676875348046384995590140948786965381021089511835391154148736929840117493236260969241624412535094931322687531250151288941640469829001103438163001360066203915107237502113435588802568263958525723728336081395161186740409563646885807439507240724804764077249358337037468286275677735159024670349121818913084495439323417216778285804200571546359317115096742856755295709477505587943656278122857115038230172992790725043274362310234010246863018088693410476168633386474305712097220304087964628371155319466037319161879806742679720238232930971530018651621245138518453447625632653931314384075950419405121162782350333002029232953384093570130641302313117586414332289137814489384319385739334863403262889306311705413978421993007488114306561525045828230270132199961115070087594088440126259859559309506677551161689983041333514609700373438459351917930912465737754119689258303073320361028078594697544030114430380584214153238243588898502795626101779773617141168531586489439984867532643549216604546947048125504835381645633009921743272691992267035759623226271197818389412618564070911323696118874782533561704173367568803117933961349991110788719518155108746597335772706468045485323727841826657694118178973330351403080799549513119305986708881745724184851338773749789487809049973475112699878379423220934185794418035218689414745133246527571994562611065264429241922483373659951839880811794729257998353365301746297958305876210828366782755425139713101413150184746912635741242002294986809815083975723043556048541316804637943012341422200225488593052462709489838939346275556686242129319826826171842135539527583488755626902862894567653184088533112299425108151550095180458855543215498727943144052772949819155734604279089003298728069992976832795708398395145193817538944974098005637047449351296982841345453424864445558797071656450166108563269063115061636105051602132176120627996870828874158191802518254495201250488122074251312039501501910464012203113717516160686622863239662816142450323937676936111742544688388020010370005353535603937059021359755054351744758553367839605712084781252676123646243436401378857505939070791935539233720173974002774490794411709433929995989555339543294389066459576589594732167638142546207266365773525541044811020585681342985280512857344657889120490888870899447683962694912326765016973118738423191321309121303157058231351756670814435833244637842491662390157269976077969062256184162720980519144156933446684465362709776357972287489544678430308746705378552498616975520134286078221936047458277423829109931224553950234490824453210701720005863419492554927136609894935216943467802710800508574202347340574238736830938306518813351677762369283247152407835483332458392171030256337792385459941394271557942102616121329983647833262736102758856051836778353333677966575314070829021097824332216846180360919320348124539199545173752)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [588838186758885636265028668138554847227920745596349695943041908655597881888484939834643377084423483887554941043423854263901635,22561117493938930187844217394982355234913584052072296473329634403660020970679733217140669691502378004987119042488219956518340,27188509275470670380507624551211752513712416832822265008322175970580861509333912637916994164580384998920257526663383464648133,27519037259865794679983582205228138033626619174304405617964500368218064404952068310829588769800242641344053132675895143800262,28180093228656043278935497513260909073455023857268686837249149163492470196188379656654777980239957926191644344700918502104519,29171677181841416177363370475310065633197630881715108666176122356404078883042846675392561795899530853463031162738453539560904,30493789119421913375267201091375607712854440247643671104745419946952890465515469367042940216778961423158213586788500256169417,31154845088212161974219116399408378752682844930607952324030068742227296256751780712868129427218676708005804798813523614473674,38645643509254852231948710866577839322649269367847373146621952355972909961932541653099173680948754426062708497430958705742503198432717,4676909069105394925903251599885962681807,362234183124696464034819830799213174224,37970938950183015200887424464592338,11419032453905901507459752503605641772677209556,1886785701449028462794743923075522774312543890729262283582767851447948903844878429106188096186307681757,44866482792041931979537328270220766,908368939305986477824219035950902507252092736020338773506533367272,78929162243982092404671444259808732314178819988971,28115297875356648709845193878388745802504235560373227127807072592701233004470982343892150623724,780530555390401430628833592040897095650856446055876250087107653221126522178380449471792994872108461944855224070017238099069483277643622314515950,4717485779938346303544648554463932619830273953321754117514520645054868155185125917780169580827892590923941959134084573613856497146,38645643509254852233180023560215166798032989370976861078030694208174955170305925821981852486308042257669404317896112319517710323129855]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 29076950108751122131486452613462263290983155448076333091348464273099453886423875790306927193601060586089530077289067439176577070707364114646374336112970645705347901622140806456058783969052840746253984656909671444953153767614605754955669500153077649562987561085864447261575844874074025224104073598332258791753693941708353474076075185732062922190351328764632513392569852222747162628849721809367417543970911156522562090508675749509011140920788163886049302359142943589085597944061420551430178252913536678867072596885711954151771305254618011030505141735749984352037474680094565406799640271257884891818884258743526813383803501575139832528736894820703252135273672202326044717036012586208507563235709763326529015350385062606221364703443319063067323574011134945195877839754056062288417559668411813950215521355530646090100136071549054995976908523327587297016421923874427719919678950464941934852659386061909740896027157564497620593352871580563914246752553550913474128895622957630723622509467802747536108178586096929477203448573272477910954940511962160808158460084112848353774329672135112267051293691419774129482840168992117357356783285286201438283377075278039445375672254882317513823443549867431941362914363723236359570866719673723470166813933598073073866493908447812798308400755321742244244425972029786194422725244376519601679568794730461956123695724455135916504366101978930251299321224819165003960752345872535248300914630507980148486700982853005515792819702457371529027434951264815802265265424804998267979519185667836813233827135836275133075135716996479774711736494800962626398017001797908897260534756392051060085231060200061684480304334959621344520724836530062825951827845281854220461516060611494119411009276538929409285552012077743315529782963306110825094025041924327236238344088734085863520773524644043263134178114268184283417044237027737709250928375757512653496110362932115308396234736626209401617001284793349684073100189541627279378849453212521666386451616190908726183450770143426521949028339692168225148368970352059623517065922316581521589455169142029847355637952714686195947842303834906552666810361367792396655887171404470986717784510440888294049204262739126853468540079848963193654208079827812516824451222205312518227636057425984751300421819433474628569682431242573593425387153450039735454324134334402457977075841060890430346214101518631086888026526224967217846735216671705743359002429521124443454715006062404073774939565942729422077262646024438319013678078069948645406209201708158283975751192598294219991452949986445663523528140940735759517203626518101550294843684522996572808779569792205679213956827787346384808525145937755819665231957307064191809482743263357919778248526235970179917697655835506451308427315693275235082415029777114071663697337160012936491101490458639240345124944496693925994575094822997448483199362276175741732492)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [4717485779938336453043099455844129550070248917418302847579703028693199561173730597359451164563147396194775715702180589164023619072,38645643509254721089755654792390482116280269077336024236879420937522893590190480026299676617356772465683084397565547029891923354689027,95279608812304862137308788090929821246442437262680206309461376035532111183261308138225516039219758669579858030455956331071659415644577832457,20251759279686958130449629493872028379538087189653069322,11630811622595808366370701671256081695122367829917017371760421879337348534163553365112182037315056104756621944178079418709751809322360333,1400966981459696619923146606018695069179750586423287310,3039019297438090766011938626786200721820147821685761989353660095673068814667733043689370880144442628542539361088115753495144939232786,28115297875356596834989215560733196042702951668190508862853942385728543327473346798810071932435,780530555390401430628833592040897095650856446055876250087107592483063674740780683592391865714068476402085594957940788440467073838723707305041428,11630811622595808366370701671256081695122367829917017371760430926809189340891843757657358586466532715714094771470483373017722609528315413,95279608812304862137308788090929821246442437262680206309461450150611627686252918509235784899573087463259398269886437956277289150533406400023,95279608812304862137308788090929821246442437262680206309461450152421320792352178658811477364709021753095698651261290674133344302207372205592,95279608812304862137308788090929821246442437262680206309461376035531559191867831979238670376831012076523682400970227765990721597523653402137,780530555390401430628833592040897095650856446055876250087107592483079056690929131218473822795244188476809575212884241833688137166271348715134491,95279608812304862137308788090929821246442437262680206309461376035532111412460351337632939420766845253752145720764141612372744723710282407452,780530555390401430628833592040897095650856446055876250087108381721961107268601663414304713801156743612325919012051945903982267756817504473816605,11630811622595808366370701671256081695122367829917017371760438164698190205543250091794999610666006672870297797683120821376133844246306334,11630811622595808366370701671256081695122367829917017371760430926036126330434158797749493956256865593385875175941948716273674412393340447,8151566181430924388969848352,11630811622595808366370701671256081695122367829917017371775261361151159048419057029334144185473981597968131715313164971632962100292328994,2447661063330045853777791576620619288329800848875044,547204605563699885962787461979282981,7989550346296547512709914150,754668003745778074784157618140183203970704292716859787178706547569678458407,759526833183791659034438922520156044984573976522585276393040696998482779688,95279608812304862137308788090929821246442437262680206309461376035531779724193717845569918092422112089359120836809591673869232901104204881449,95279608812304862137308788090929821246442437262680206309704357878123875241797544806750796689750884862118525428300231779681293281165066739242,3022383279438639968277991971152786517246262993459649087295619065769691701777827580380880120154873257101094906544702193334293480185388,8153984328218058826672086573,759526833193664686378366158773085860079918079611902813472540429373732396590,95279608812304862137308788090929821246442437262680206309461376035532111412466932753260457647814111802246590413678840486334865998015327477296,11630811622595808366370701671256081695122367829917017371775261361703231349713213924134619262916337858331762513569961462834606803502865970,95279608812304862137308788090929821246442437262680206309461376035530233733005454540086894677019021307112287747117718998181377139131510005299,2447661063330052499917770501199983807378297463873076,1661647208045489205351388089442373733111284953432879442923311394835127106617540537122449751585884905813234701147683927416261800840832416655449653,95279608812304862137308788090929821246442437262680206309461376035530123480313432455854734829531422886250217049618136399973259582125115547190,780530555390401430628833592040897095650856446055876250087107592483079056470005843317994233034227206881319663985713146914971819069128224482106935,95279608851124270189206542342397062097397276507104117258393162008344262780644720642774993744873778922345889196139222503345155746185936477752,2497274244606488543072576429647015155041632352575033,11630811622595808366370701671256081695122367829917017371775261361703366156028969322352449716402282542221350537238933891322252704100752954,11630811622595808366370701671256081695122367829917017371790082749125742629043186996929808758782192806343896780525115066630875858065268284,95279608812304862137308788090929821246442437262680206309461450152420768598721250467690793985700346150419341886323286780570396509788237307453,11630811622595808366370701671256081695122367829917017371760438163041703672571007150987266857873350415130570708595926330767240699641437758,1419776809398902388472986043854502160049117166737917159640534833949642878284071751182770553822472351117544768132343862445577794068031,313496047049559420199289213235481640460139838878484579060930700353612361433670042748003193195229874666708384308872856872582303635281649216,761956247911025973946185604920917311404295570999879301899790882025592954433,21038363586031972818552175619107015536821782896471054141291406322174089216895785266749813411574308442603649798984030638113497108363764757963054658,21038363585986412293889874108400044714949250136315159078720999149551705755979331707903407306098405403077530958871736646079349438638718928755465795,780530555390401430628833592040897095650856446055876250088103453153600855483245946203102727869220484082408429701440596513419782492910581086002757,1037271408925628288188922919124139161918489645069115063473010117870558980919865880629260180766827642509662821129825,1886785701436797295118451976767337589741378644352371240942742525131787284290567361483604920962914557538,95279608812304862137308788090929821246442437262680206309461376035532111223701228138951475730854905890776578311360751756408299477206657244771,1886785701436801274068786350389289927745947748567556296266068027490286594135658991005414742153616268900,2967419107278430314271948121839390065532534,38268560430854290268852990463347022732612913635084913182656235382992361505829867463043276487742638653798986743774769304820074112196272,1037275812454173814666652101810698194885779496185188350255082125789705522459528828359763447710879325982734032150210,1886785701436805253140389357514571232229169360947741255628122214671368725469999815220847608089974775491,95279608812304862137308788090929821246442437262680206309461509431637636485693462254730159613905664251779576158940460315280766676416912793294,11419032453905901507459752503605641772677209808,95279608812304862137308788090929821246442437262680206309461450150611627686252918509235784899573087457814880399151422540863295431625115016915,172346274496401643504020368332939114843867594047430317610985595419241961756469489329394515735418144674793460078511169820657409252916090466243025411803,171796846751546074298717476687752223406414448729620670844994083142879260147753896879364261493861807533985084390045532931912706536646176928525761748701,2568168384949836728527880831169177008536190730178513410266178805396836253199549846746124333382821642128513472158728863067548666636424204885735,1676260544810931056515026775153643837512777406735621893,8497363605931319427565628068107877115643276061735466442100046200983928084916554789794006870991488993594612879494061937,38268560430854290268852990683536328883459531678859916990725589176028729462770143756666308972498525602457959632738704482981619708305268,95279654372829524934611471654438142993139074182321056587998367278863752420288558255226813838937615297567986159699777522631109161962088537977,1037271408925631842938724163792809301745157041106135852494363285538659885706900697248584355447146213551733704073083,21038363585986484390072952707686937384136421868278134142297246083455323871177062064501974557255000662614382198697441445778375393207984918353780607,20455293843708208994450347458415428817987450979318079362,2593764091277325974354596301063293960371418345417909846325692108182333747789459203500398230776947782446125268076965633713622073012425102303214,2593764091277325974354596301063293960371418345417909846325692108182333747789459203499907832203870698011450597028277534774864076493326349606910,316837683128029420250488468763866229700402581440105562400272411133934638350038386710724061474565011267936473805363601748934107135]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1048378186149078281929823324263212146158405687182089854682785066547927758374584399549399544223875645215866108728927843033190908766417933407214909957130871022677325807360932835942437899852622664139524380414525443061465962167504154483150830291308738856568070653654224865804231495521176783789956105065113657599648626499689387656580083600410742641905617249330362393144211629606751270601185090250143544976900402770169970995716383281876321675122784158245927962866773401730876778049957783400702559388169685692823201886516221484723294277184694681037585842888167485694658994758221717872031642832421797259687735917354174506200655027226814230594631925091805291261544662178443653977957105110089158484397549196380608995456076072075925366966822969905863348733176925495138830692155419901316805876978196855088356006045007902973881203098532337965069123823359250703302227828841008338842060723972989828697841691751109993736484688407671356050717214728906295805194964961254533098438055824431050608957690325633185522310384528650051452392149409058948668957943367992279178508394187296029586811371637488715551381773548031024507931838362930133545208172103598501087845719331499630466241482163174134898454073408839351109374696302358142921453694049842639148713634534659791723433938839028072353110381331000141963735810409786571538185986439949777968530441304135356441459396281567970016989593840453306783562011274360707370523495106811368046667715349835379991779683895507733605547791199916392438922751470374656627071231616682857657176350029735318056256880330345183319215320352799197316318757236266843269808128914568349932359383317528730338825920582308772371477498826199221192400796775397014705024762375514535492268088230014541883859763824323802871299587485988771198663643124637399125418970155912849630465591419534589016726465278363326987573840234001871237407673032606309764757748767808929810475710435757821095154134912370234223357820302719952710823268424596551625216575467741888334983114302906201052624342369038015874123188524504581734100793386981307896480920794917579642739425313124877586449498139382350573560334209804003388247219310853770634107028461628027148333006395661824094279400270460843412957958197264039739034325062644150289827734815217833483492657262647974417667427326061334835258551004773767432401299886551715463858856894891191089608953139093583317937969173276472829750546649778747724749366116524548312040241101303156752458177471918742825850799025169023633604395621542065029517254170368408548210198641426116152358153177235037498650310747716798635563776539457577921672956108800648153387601760266240415763587104635343878340386572558962195271520036510171090781990147448712578806094062510202075623496949002653731240504248805490036929268836519806970573995264467087002494832016390638189956314186486208201126906863634335148466468494369475196043362427712138843069151738869688553523994391319406974649981528349199972238511348305278119990381672166297619479551320621736048718158777413737578539998370832417250721973535741444483217753519638844744594536410422127662760742071329164413827728240708171673274582588327386332217317042839089074101364153170877928223556029898786855932181642985319953358679204004214623844839487285)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1670807841408572219719089828066535543385435963638026370621353407330088680746128130978870045334031732355249846964966151841495759120326400621518896,37901322496429588942705208921401027493738329027225406447637543984087643063586198434833215274293251033264169635024842244718162855698562,6394106309758168519711404785999029007571816006089738240713585397621383632411649690735625570951729363025850496247508432815256133895759132522553909379,2543598283258584821423606660829411347429157420724455487398654588320948791047788720588167953480015380852120918730664679121035983650950452715824,36643775990099492761140040118437032089279170510375840088123223624529788047428952373048895769788039079463507219136882048088048914243892,36643775990099492761140039953280492905325207459803121315258992615416041463049871711450134818091318001642313133395987264486700172288349,95279608812304862137308788090929821246442437262680206309461509431637636485688525741058195995779199344231904107425512107683865936826866966885,36643775990099492761140039953280492905325207459803121315258992615416041463049798151664173255426116800985009918555173565008835359383969,36643775990099492761140039953280492905325207459803121315258992615416071082935936473647427392407460951827975437682241861812600430502374,36643775990099633981627041978335120016397451414428145771627065464766333769580441721787987258424805281712617904292629118635296350642682,45515757583846328063986837045355007]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 25851722331390110046111700177921984241793282441034136392242172991559923950396205279658460370128585860250198361356439799449983361896441555284487413447647297350503327000930579566639400111012002665048849323483269737307190519185811144709033670428015445005127771617085874159901625373810400410251143626233999245499808118134127520033601950322458324457268190896048664821693972457093742021840696966588878697632147817696924739112773113816214486286468881384073495302945280096548561369365676375657107070417065150016849135217778009625541934685580736826768268811202313833473974854674877493547841061448076789735016185603377876034945648070068610274341184433616242335612229085631320109809213491352034669832571545863563360380199616721250965410169135310806992309895786872028103813474799456777694999358416678174243407163607690312360860226100900117767026794744358058026972964350578809310018120658832856900712551234531972493582957760160628931695112448786773272207605398464855145449264405433502688498214026949279514412926713566214991615425369798365749704020242826380913655580172022599838334764333801287813906493108490900516738860406620434980257007490690629133245360759154070026704405569641497604836289625971309479890956031763019147595686150257383551572078143393609721035538917303699652943873661866544004644949289008249213840864799178182772573090295086440492477544787326927802458932842318829869553796662360984410168244883268329656065164397951783914680952430246218998089230610674871431375609220987989033448400068056522359112442459944828382428515080239930937499511599650756688292740608988175221332270812778732924857065342151670346532234189965146050182618129098408883727119414344590915680804414686074367212254187935087746201755552973022829216790251281916781776456747276997613098363053521747929013369699368064973187393627375293402178289878542947413232641048369403298448490895135492335116403364642021827537857996305332473953013791090497099868579614535742050416267435705536706935135002091084290027282332204322711696558244831244736532145690170295564891494757747214213385270590900743285813722295992932509778008127997784216231885104226627038079115544093895639487342381277522035315708374915978702271331993805592720041959521896217542925432056954440954508860960899909148977695152582960397479375807699885417580016987209841912688021249173096313821872734159087071226195418040068987616264221504886984266703280044754415337032138543922026624584514299848349294776957501206661617180398145880388401053871861695335276557176281196828086980333996739409451455939705855310108849507730899707906294770595090401582559212204788457410783765185174174366826354851168758397400829779886666027696035302800632447836224489114906277176885516429994716557975476732879294199085011090571668460078180801905731576869407700496147171380120900157481559197180265199022976796092)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [546034812779717039482892151943432922399031542374412486994360899161580106905933780192462375708451919193673410064803591813702376,553306428436409774071363220331793403837143993887019580406492035909598570609533204996539457023288787326996913397078848755049193,4671455130719517855084593562420290860914662308970326316242216233275434754350319810229636327582728377778836550531857617818686169979,21038363585986412293889874219363482341064977338363304081316137713025569894682398635297837177224143660680282226891647967141441683889179367435248567,21038363585986412293889874108400044714949250136315159078720999088828474248393011097722957963124416157435756173112249989211489122508342966389679033,2967432401262328450003216431404924345885658,38268560430854290268852990683536328883459580568718117041413102646631128933079779826080613125012594145149780380866901948189046353273844,126620600492930326908104513825725958568597053407116281447101928962730282303418267704153618595178510861820077046,21038452900156123932969468595737595946575485730496381972221665869743996459230414104638059403363024626483083587100977433533483935282492755327165435,165338630277881823088593958390328505313080791357882525393916,49970691283558418433422645409518225292952503351485986820504594669161674246642050047]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 32369916605099104735876010387767735379584163979608384875435459709872653715919805054882621442544573201834940348599033697868097217543050197091061858669377391890494898779290009165706982453863858410632799886600052964443391502563523654862968969720194952663986285171430125423399401524195890430923998408083296849576801508144573092003382434977276212612603121507563667674330766429344564158255236877256527472988066519099178533336791725259593163145788201021411579636025438288417816477801844614767912429253755613935451409405845488270736314580088084359154035040435364920850214111229729710140300450132044651993154753822463962597799880097657334493013958461887999251218131108564372244697332627443966198291989726270657233219017940057167999120584898169185652002809428585658130561133905153838818008450942061572205840614210570157716705220369454889523327390886935277078679532333348932600722684403052321696288309413834311722620909801389895549395899817847458766606576508412067970943218735576219643578142166552217222912723102243161435418610304000836686270429798413152897047878197886542963296382485471310651280335597673964163967043889401681008941143314453426333733161751772454988368046724295781380132337460228314265495274016642584038050956911795520978932725126045307404260236919223050308006119330120193103412388466766314893501389720680700598696989169863994349621048775151580592113419109000891683029844193397075731163910533507067882111224584285427715295212813889126737791459144628002293847996517647307131068038378633794245016708107974627942865385646012342373327957934834147586438509462956433147545605740738294184337078694365052457650372225047407899916913524100414863747580871530839649165919115184448011236267827965398261552074965067473106316891268548300746316955562096561999656251206001139039210097335177656604969310022002242711593041916946420424606240852162138380801738369835007848585785046740658405542738692659760692781624755700579174951591283274229884370883100255916538373256244834073708072011497874112687334783666287612550242549705377745016217184553519557891912219794964885673384025298121838910344965916346177727436310395469796276013957742672637872542228393168934568620820270699192397668500174872344101886400055533392850353444026607526950769135376849851909816829711328269043120486544518586686344361344993959031248436440651392304524913387614766924636441161989954015564326866611103300560537133313544428599073976902930036923450461395549238408034238908984807661924730459613457609793317147105485683772422479659065772951402421161135326224709918390657479100001933752679031161442977971375927759538168226414798102593397587088279201962557478806412969727679749355843104256069570141487618444701815674500340531564735739228825661722360187768542378942528187197195795965514540957853084412996441828326419666900586886272598786135471772805432752391696166926359928609349239556080271369933116618590960919549812139334669861390)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2582558971696748610107508364043500769274245916199865240994264920923344740608540856087885247093909563068932134297854387375]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 176 s10 9216 (Replay.Compact.unpack 176 9216 98648798101837258864433632342551929098383102849695784207043972809220292475410252365449112940727299351464983044893665327881843838738599558828694351080271245852179838435334724515435980367742686001027852185898574719079697342259416033147100977737152434425232400286859764970059739446258554844562593640943593168868049973096347197737480181035443341115804840356041676822102669080045417453617057618110835344801546641367550448326338138957040920763734819103961016814012173749189521747196293815868670392173466437759885115649498737209429696872317897524850381260934280975461274953728906545242087110069957659241501969646377094034598294751169369254739073650174916737742770391622108905706613654108688474676452891832553773365264856705649575563036263457259989962209318542636083506833954306554931272322545818970906485478121762472969820876752567079714184707768740594442628008049478357055321026297407788199487447749692958931338998805292657121127447920082143224647652676554619888170265532912192856407239536888341600783088226252)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 119410592268621897956933877584329932610152468346292131822663214376097104790120 := by
  have h := step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))) 9391
  rw [show get s11 9391 = 119410592268621897956933877584329932610152468346292131822663214376097104790120 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 119410592268621897956933877584329932610152468346292131822663214376097104790120)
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
    (b87 : f 87 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 119410592268621897956933877584329932610152468346292131822663214376097104790120 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (119410592268621897956933877584329932610152468346292131822663214376097104790120 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=31 ∨ z.val=40 ∨ z.val=45 ∨ z.val=53 ∨ z.val=57 ∨ z.val=58 ∨ z.val=64 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=128 ∨ z.val=131 ∨ z.val=135 ∨ z.val=153 ∨ z.val=155 ∨ z.val=157 ∨ z.val=173 ∨ z.val=175 ∨ z.val=181 ∨ z.val=205 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=256 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b15,b20,b22,b26,b28,b29,b32,b49,b51,b61,b64,b65,b67,b76,b77,b78,b86,b87,b90,b102,b112,b113,b125,b128] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j17.mpr trivial)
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
