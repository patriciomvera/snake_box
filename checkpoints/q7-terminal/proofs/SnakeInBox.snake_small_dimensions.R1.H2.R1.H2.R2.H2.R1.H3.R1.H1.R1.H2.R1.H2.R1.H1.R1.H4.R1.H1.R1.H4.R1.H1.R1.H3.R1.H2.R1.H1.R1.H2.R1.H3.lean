import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4588025) (leaf 4211067))) (.fork (leaf 4522433) (.fork (leaf 4489617) (leaf 101716973625397)))) (.fork (.fork (leaf 39729766433) (.fork (leaf 466329117457) (leaf 4407807))) (.fork (leaf 16084282273381965851) (.fork (leaf 56007327) (leaf 136902151184565))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (leaf 57842559) (.fork (leaf 130303738880045) (leaf 62129454243881)))) (.fork (.fork (leaf 52615184480) (.fork (leaf 55597677) (leaf 42548682827))) (.fork (leaf 16404059292234702979) (.fork (leaf 139104396091565) (leaf 54516201))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 28 10 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),⟨(monoC true 16 5 (by decide)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72018749857795) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (leaf 51004375112) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687)))) (.fork (.fork (leaf 434381398715) (.fork (leaf 114912724033677) (leaf 4292977))) (.fork (leaf 105014166282395) (.fork (leaf 141304358904001) (leaf 56318661))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 2 4 2 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 689) (.fork (leaf 113811198713999) (leaf 124806583574659))) (.fork (leaf 475457037097) (.fork (leaf 4588029) (leaf 54225993848)))) (.fork (.fork (leaf 55794309) (.fork (leaf 43219853397) (leaf 440421933773))) (.fork (leaf 138005018599635) (.fork (leaf 68725987057693) (leaf 38118957065))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 29 59 11 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 17 6 (by decide)),⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 46732801187861))) (.fork (leaf 4399639) (.fork (leaf 125909316427875) (leaf 54860307)))) (.fork (.fork (leaf 95119231787051) (.fork (leaf 1247920940039696207939779362936) (leaf 4440491))) (.fork (leaf 139105066770555) (.fork (leaf 124807926014083) (leaf 57731273482311))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452503003883) (.fork (leaf 601) (leaf 911196409186092210184163819568))) (.fork (leaf 4506095) (.fork (leaf 467537224469) (leaf 85218258280467)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 460020114175) (leaf 673))) (.fork (leaf 54139323) (.fork (leaf 89618989211651) (leaf 4506029))))) :=
  ⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),⟨(incC true 19 38 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(monoC true 8 4 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 455724622579) (.fork (leaf 1084509830362490931464203583542) (leaf 42817151055))) (.fork (leaf 53598585) (.fork (leaf 1138971334737397541162416439372) (leaf 4506097)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 470893077275) (leaf 67626072629275))) (.fork (leaf 136903762026649) (.fork (leaf 107213323526147) (leaf 4243787))))) :=
  ⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 5 4 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 102815008776219) (.fork (leaf 141304358510783) (leaf 4563499))) (.fork (leaf 54696447) (.fork (leaf 132505178579145) (leaf 136905775456473)))) (.fork (.fork (leaf 58384681) (.fork (leaf 4374829) (leaf 4325757))) (.fork (.fork (leaf 51809779796) (leaf 55450203)) (.fork (leaf 42334217805837) (leaf 435992208065))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 11 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 19 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(incC true 3 7 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 114912723574861) (.fork (leaf 57285435) (leaf 4407727))) (.fork (leaf 141304224686273) (.fork (leaf 62125695672337) (leaf 4456857)))) (.fork (.fork (leaf 56367819) (.fork (leaf 106115691307167) (leaf 124801751244899))) (.fork (leaf 54352341) (.fork (leaf 4587983) (leaf 62127843418129))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 20 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 9 6 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (.fork (leaf 476933612333) (leaf 140204578889951))) (.fork (leaf 15976165094388424707) (.fork (leaf 106115288719541) (leaf 43756789853)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 53926305) (leaf 4571523))) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 48453926946) (leaf 129207851573347))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 4374827) (leaf 58384741))) (.fork (leaf 139105067229307) (.fork (leaf 1153833264669805403740172337234) (leaf 4571585)))) (.fork (.fork (leaf 49796268086) (.fork (leaf 4538769) (leaf 134702591025205))) (.fork (leaf 40132468775) (.fork (leaf 15940131898786537499) (leaf 871577491081897872010833952800))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(endC h 49 true (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44964896879) (.fork (leaf 4424109) (leaf 96210421899303))) (.fork (leaf 4440533) (.fork (leaf 55614063) (leaf 42682916941)))) (.fork (.fork (leaf 31339772813353) (.fork (leaf 53565813) (leaf 57465681))) (.fork (.fork (leaf 132503030849709) (leaf 67626206978075)) (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524))))) :=
  ⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 16 6 (by decide)),(carry (bothC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),⟨(monoC true 5 2 (by decide)),(monoC true 26 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 16480603444543774819) (leaf 130307497500845))) (.fork (leaf 56548065) (.fork (leaf 54663675) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 130303739125805) (.fork (leaf 1252872095844639916863203786938) (leaf 4243837))) (.fork (leaf 51407077454) (.fork (leaf 4473317) (leaf 42334217707533))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 21 8 (by decide)),⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53205321) (.fork (leaf 121510062301325) (leaf 4358513))) (.fork (leaf 105014032031895) (.fork (leaf 1064685864255900868649226977326) (leaf 62125695672361)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4473321) (leaf 1010214688548219814063071363096))) (.fork (leaf 461496689413) (.fork (leaf 106115691372719) (leaf 42686259806))))) :=
  ⟨⟨⟨(monoC true 3 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 20 41 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58203051) (.fork (leaf 457201197817) (leaf 668530540958528860065840054278))) (.fork (leaf 4522423) (.fork (leaf 55528894341157) (leaf 4587981)))) (.fork (.fork (leaf 69826975162455) (.fork (leaf 136905641205941) (leaf 106113677861009))) (.fork (leaf 57662313) (.fork (leaf 575) (leaf 4530727))))) :=
  ⟨⟨⟨(monoC true 30 10 (by decide)),⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 27 10 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 464852542219) (leaf 99515801968661))) (.fork (leaf 64328477483107) (.fork (leaf 48051224604) (leaf 127008828317795)))) (.fork (.fork (leaf 990414902064898750246514917392) (.fork (leaf 137997233119323) (leaf 4243795))) (.fork (.fork (leaf 140204578660475) (leaf 4522451)) (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),⟨(incC true 22 44 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4972718) (.fork (leaf 53008689) (leaf 911196409186092210184164016208))) (.fork (leaf 57105189) (.fork (leaf 131403384741935) (leaf 68727060930605)))) (.fork (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 4325729))) (.fork (leaf 443643552467) (.fork (leaf 124805644050563) (leaf 58022805))))) :=
  ⟨⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 24 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 8 16 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 4489725) (leaf 4211071))) (.fork (leaf 53823291506) (.fork (leaf 641) (leaf 122609976598687)))) (.fork (.fork (leaf 4588017) (.fork (leaf 22541129293829) (leaf 132503030833297))) (.fork (leaf 4432411) (.fork (leaf 4374813) (leaf 16228415060087103611))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 464449839883) (.fork (leaf 129207986053219) (leaf 448207512287))) (.fork (leaf 137997098901619) (.fork (leaf 4588027) (leaf 1158785629363652716749034520660)))) (.fork (.fork (leaf 52212482138) (.fork (leaf 56630687948871) (leaf 118208171548823))) (.fork (leaf 110511187435657) (.fork (leaf 437334549187) (leaf 121509793800269))))) :=
  ⟨⟨⟨(incC true 22 44 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 11 22 6 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 4407711) (leaf 4506031))) (.fork (leaf 141303956250817) (.fork (leaf 18143888236565) (leaf 16516663028424859803)))) (.fork (.fork (leaf 105015642808479) (.fork (leaf 124801482776611) (leaf 132505178595533))) (.fork (leaf 4473335) (.fork (leaf 58399683) (leaf 96218744217647))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (.fork (leaf 85214097530891) (leaf 655))) (.fork (leaf 112711552868493) (.fork (leaf 53959077) (leaf 4211023)))) (.fork (.fork (leaf 99517816021045) (.fork (leaf 1223161534422098876556561989742) (leaf 56908557))) (.fork (leaf 4424129) (.fork (leaf 133605897822307) (leaf 55073325))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 4497955) (leaf 140204713140347))) (.fork (leaf 4243835) (.fork (leaf 4555201) (leaf 4506001)))) (.fork (.fork (leaf 57729259741193) (.fork (leaf 101716973494325) (leaf 593))) (.fork (leaf 138003407855771) (.fork (leaf 1223161534459014884902752075886) (leaf 4432411))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70926889525345) (.fork (leaf 16079778123998781467) (leaf 136905372803273))) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 665) (leaf 473846227747)))) (.fork (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 52883652708) (leaf 455456154355))) (.fork (leaf 635) (.fork (leaf 437603017411) (leaf 121509793341517))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68727329169461) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))) (.fork (leaf 106114751783085) (.fork (leaf 80823433846787) (leaf 1129071441495703231432567619656)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 132507057627309) (leaf 56531679))) (.fork (.fork (leaf 54532587) (leaf 72019286728707)) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55401045) (.fork (leaf 4522421) (leaf 615))) (.fork (leaf 4309361) (.fork (leaf 68726792233005) (leaf 16516627844052246619)))) (.fork (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (leaf 5014110) (.fork (leaf 54303183) (leaf 4407759))))) :=
  ⟨⟨⟨(monoC true 15 4 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53331750395977) (.fork (leaf 99517413531813) (leaf 58186665))) (.fork (leaf 4325759) (.fork (leaf 62129453998121) (leaf 54494462076)))) (.fork (.fork (leaf 457066963705) (.fork (leaf 645) (leaf 53778831))) (.fork (leaf 29140078370853) (.fork (leaf 4506061) (leaf 827006209981051255601953816590))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 17 35 6 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005018599603) (.fork (leaf 57645927) (leaf 40134925950981))) (.fork (leaf 68725718556749) (.fork (leaf 569) (leaf 4587977)))) (.fork (.fork (leaf 464718308107) (.fork (leaf 129208120270947) (leaf 54876693))) (.fork (leaf 137997233119347) (.fork (leaf 58384717) (leaf 140204578857083))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 22 44 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124808194449539) (.fork (leaf 98416693764227) (leaf 55253571))) (.fork (leaf 40669405231) (.fork (leaf 52822711) (leaf 911196408632676376074215096368)))) (.fork (.fork (leaf 57088803) (.fork (leaf 105015105675311) (leaf 4588031))) (.fork (.fork (leaf 67627146567723) (leaf 16408510665058967587)) (.fork (leaf 56171187) (leaf 45501833335))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 24 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 443509318355) (.fork (leaf 1143928535060736335292688089166) (leaf 53331750412361))) (.fork (leaf 58006419) (.fork (leaf 4555181) (leaf 4440573)))) (.fork (.fork (leaf 4587989) (.fork (leaf 62129454227497) (leaf 639))) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4530727) (leaf 106114751766673))))) :=
  ⟨⟨⟨(incC true 8 16 4 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 29 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 136904835801289) (leaf 16480616639220310139))) (.fork (leaf 120407194820635) (.fork (leaf 45631544647683) (leaf 46843117578)))) (.fork (.fork (leaf 448073278175) (.fork (leaf 4276521) (leaf 114912724066449))) (.fork (leaf 4407719) (.fork (leaf 58384685) (leaf 4522491))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 11 22 5 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel)),⟨(endC h 21 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 121510330736837) (.fork (leaf 51944013910) (leaf 67627683438675))) (.fork (leaf 822024830477183337389646970892) (.fork (leaf 16228362279233740827) (leaf 138004616012003)))) (.fork (.fork (leaf 4473241) (.fork (leaf 140200686117039) (leaf 124802288115811))) (.fork (leaf 62128917192777) (.fork (leaf 58383297) (leaf 140204578889919))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel)),⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70927023743073) (.fork (leaf 15971660945005240323) (leaf 136905372803301))) (.fork (leaf 55958169) (.fork (leaf 4210959) (leaf 653)))) (.fork (.fork (leaf 53942691) (.fork (leaf 56628003282983) (leaf 99513654485013))) (.fork (.fork (leaf 4596271) (leaf 56892171)) (.fork (leaf 1109271653573455062324326301760) (leaf 129207851311203))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 18 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 7 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55056939) (.fork (leaf 137996964552795) (leaf 4456953))) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 139105067163771) (leaf 95115071070253)))) (.fork (.fork (leaf 4596271) (.fork (leaf 61029942616163) (leaf 452368769771))) (.fork (leaf 599) (.fork (leaf 911196409186092209084383756336) (leaf 4456943))))) :=
  ⟨⟨⟨(monoC true 13 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 96218475782191) (.fork (leaf 53332287332425) (leaf 4210991))) (.fork (leaf 15935627749403353115) (.fork (leaf 56138415) (leaf 136901614280857)))) (.fork (.fork (leaf 871577492225609516479488393296) (.fork (leaf 671) (leaf 54122937))) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 53331750412365) (leaf 473980461859))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440493) (.fork (leaf 34637770743823) (leaf 4473301))) (.fork (leaf 69827243728959) (.fork (leaf 455590388467) (leaf 5218380)))) (.fork (.fork (leaf 53582199) (.fork (leaf 4456945) (leaf 106113677910169))) (.fork (leaf 470758843163) (.fork (leaf 89620063739907) (leaf 1129071441495734758279361364040))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel)),⟨(incC true 16 32 6 (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 5 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 26 52 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16476099295160590435) (.fork (leaf 139104127393965) (leaf 87421577486363))) (.fork (leaf 125909315919971) (.fork (leaf 54680061) (leaf 4301323)))) (.fork (.fork (leaf 58384669) (.fork (leaf 4407803) (leaf 4268551))) (.fork (leaf 4211047) (.fork (leaf 56630151028807) (leaf 55433817))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),⟨(monoC true 11 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 13 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 24740957888517) (.fork (leaf 1178595087991454503742496538716) (leaf 121510062301261))) (.fork (leaf 4391281) (.fork (leaf 122606218076311) (leaf 57269049)))) (.fork (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 851768033450220264447797690392) (leaf 141304224751809))) (.fork (leaf 4243739) (.fork (leaf 4506089) (leaf 56351433))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115691372703) (.fork (leaf 5218911) (leaf 113811198828687))) (.fork (leaf 54335955) (.fork (leaf 4506063) (leaf 62128917192781)))) (.fork (.fork (leaf 476799378221) (.fork (leaf 55827081) (leaf 43488321625))) (.fork (leaf 85221614641283) (.fork (leaf 440690401997) (leaf 136905641074869))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 9 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 30 61 10 (by decide +kernel)),⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel)),⟨(incC true 6 13 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 472369652513) (.fork (leaf 40134926016521) (leaf 68725718491165))) (.fork (leaf 38655893521) (.fork (leaf 99513654550581) (leaf 132507191861423)))) (.fork (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 127008828055651) (leaf 990414902064898750246649135120))) (.fork (leaf 55024167) (.fork (leaf 1247920940039705221737177612408) (leaf 140204578398331))))) :=
  ⟨⟨⟨(incC true 27 55 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 13 3 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (.fork (leaf 125907840344261) (leaf 117110136316053))) (.fork (leaf 452771472107) (.fork (leaf 14844413698051) (leaf 139103053717709)))) (.fork (.fork (leaf 121510062301381) (.fork (leaf 4227441) (leaf 467805692693))) (.fork (.fork (leaf 141304358969537) (leaf 26941189365777)) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 14 28 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15935667331822084195) (.fork (leaf 1208304440598833875863278518376) (leaf 1010224360840251973481186525208))) (.fork (leaf 4342113) (.fork (leaf 96217938927759) (leaf 62128917192783)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 475322802985) (leaf 4522493))) (.fork (leaf 4235779) (.fork (leaf 55777923) (leaf 43085619283))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),⟨(incC true 29 59 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53746059) (.fork (leaf 54428711542787) (leaf 138005152948451))) (.fork (leaf 68725987057741) (.fork (leaf 136903761928345) (leaf 4440451)))) (.fork (.fork (leaf 4473289) (.fork (leaf 16223910910703919227) (leaf 102814740209691))) (.fork (leaf 56711925) (.fork (leaf 47245819920) (leaf 133606032564323))))) :=
  ⟨⟨⟨(monoC true 6 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 22 7 (by decide)),⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4374825) (.fork (leaf 132505178579089) (leaf 137997098901611))) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 42414448713) (leaf 4243789)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 16512158879041675419) (leaf 138004481728683))) (.fork (leaf 4571545) (.fork (leaf 56498907) (leaf 124802288148579))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133) (.fork (leaf 54483429) (leaf 114912858316945))) (.fork (leaf 62128917192721) (.fork (leaf 478410187567) (leaf 37933755179011)))) (.fork (.fork (leaf 131403384971311) (.fork (leaf 136904835899593) (leaf 55990941))) (.fork (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480)) (.fork (leaf 57826173) (leaf 134702322065461))))) :=
  ⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),⟨(monoC true 10 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel)),⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 466194883345) (.fork (leaf 4456897) (leaf 4424081))) (.fork (leaf 451160662759) (.fork (leaf 139105066262651) (leaf 58384765)))) (.fork (.fork (leaf 470624609051) (.fork (leaf 97318524526737) (leaf 89619526868995))) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706))))) :=
  ⟨⟨⟨(incC true 23 47 8 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 13 26 6 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨(incC true 26 52 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 463107498759) (.fork (leaf 1044890913106860332580175134758) (leaf 58384657))) (.fork (leaf 72020360470531) (.fork (leaf 138004481400955) (leaf 4243757)))) (.fork (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4440549) (leaf 55417431))) (.fork (leaf 53188935) (.fork (leaf 53328528777233) (leaf 4334095))))) :=
  ⟨⟨⟨(incC true 21 42 7 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨(monoC true 3 1 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 87421577519247) (.fork (leaf 57252663) (leaf 1064700371882249584611865968686))) (.fork (leaf 141304224751857) (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504)))) (.fork (.fork (leaf 56335047) (.fork (leaf 124801751228515) (leaf 5014111))) (.fork (leaf 54319569) (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel)),⟨(monoC true 25 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 20 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(monoC true 9 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125906229502117) (.fork (leaf 476665144109) (leaf 141304358985967))) (.fork (leaf 54628696190) (.fork (leaf 55810695) (leaf 4473271)))) (.fork (.fork (leaf 440556167885) (.fork (leaf 29140078338053) (leaf 4538829))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 139104933028021)) (.fork (leaf 472235418401) (leaf 51132995575837))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),⟨(incC true 30 61 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),⟨(monoC true 17 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 6 13 4 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 38521659407) (.fork (leaf 99513654517813) (leaf 4505987))) (.fork (leaf 112705109844037) (.fork (leaf 133606166782051) (leaf 54893079)))) (.fork (.fork (leaf 137997233119339) (.fork (leaf 1247918824308831417896466317432) (leaf 4243797))) (.fork (leaf 140204578791547) (.fork (leaf 124808731320451) (leaf 116008879808643))))) :=
  ⟨⟨⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 69825498701903))) (.fork (leaf 4972590) (.fork (leaf 911196409186092210184164016176) (leaf 467671458581)))) (.fork (.fork (leaf 131404458745903) (.fork (leaf 141304358969585) (leaf 26941189365801))) (.fork (leaf 136905775325399) (.fork (leaf 62129722662957) (leaf 16404006515675783203))))) :=
  ⟨⟨⟨(incC true 14 28 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1208304440340565946931072008296) (.fork (leaf 460154348287) (leaf 138001528610971))) (.fork (leaf 679) (.fork (leaf 54155709) (leaf 1143923699357457876775989264462)))) (.fork (.fork (leaf 4465183) (.fork (leaf 945862961526514563876414799934) (leaf 53689057392))) (.fork (leaf 455858856691) (.fork (leaf 43433863553039) (leaf 1084492905179650891422031331382))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel)),⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 8 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 16 32 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42951385169) (.fork (leaf 119310501748873) (leaf 1138976170883411369896697168012))) (.fork (leaf 4555249) (.fork (leaf 132504104607917) (leaf 4407683)))) (.fork (.fork (leaf 16476112489837125755) (.fork (leaf 102814740275227) (leaf 56695539))) (.fork (leaf 127008962797667) (.fork (leaf 54712833) (leaf 137997233135739))))) :=
  ⟨⟨⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555259) (.fork (leaf 1158785629216065251710269030484) (leaf 100615985504407))) (.fork (leaf 4440541) (.fork (leaf 92919001391241) (leaf 53385567)))) (.fork (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 16223858129850556443) (leaf 138004750229731))) (.fork (leaf 4522393) (.fork (leaf 140200686117023) (leaf 53331750363153))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456951) (.fork (leaf 478275953455) (leaf 7147429601283))) (.fork (leaf 85214097530899) (.fork (leaf 132506789388489) (leaf 55974555)))) (.fork (.fork (leaf 101717107974297) (.fork (leaf 43891023967) (leaf 57809787))) (.fork (leaf 140203773255855) (.fork (leaf 466060649233) (leaf 1109252612881106658073752371264))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel)),⟨(incC true 23 47 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (leaf 451026428647) (.fork (leaf 4473337) (leaf 58384753)))) (.fork (.fork (leaf 4407723) (.fork (leaf 139105067032699) (leaf 124807791796355))) (.fork (leaf 65427989127267) (.fork (leaf 50064736314) (leaf 85222151577731))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 13 26 5 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53332690001999) (.fork (leaf 40266702889) (leaf 911196409186092210183895384112))) (.fork (leaf 57072417) (.fork (leaf 56154801) (leaf 45099130993)))) (.fork (.fork (leaf 443375084243) (.fork (leaf 140204444672215) (leaf 57990033))) (.fork (.fork (leaf 4489645) (leaf 1257824460501553204927940493436)) (.fork (leaf 4522453) (leaf 53286355050))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel)),⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 24 7 (by decide)),⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 8 16 3 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55630449) (.fork (leaf 1138976170440675999679115264076) (leaf 4489713))) (.fork (leaf 67626072694811) (.fork (leaf 107212249784323) (leaf 4243741)))) (.fork (.fork (leaf 87421577420827) (.fork (leaf 127008827564131) (leaf 46574649350))) (.fork (leaf 447939044063) (.fork (leaf 4227369) (leaf 4440571))))) :=
  ⟨⟨⟨(monoC true 16 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 11 22 4 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42334217674757) (.fork (leaf 130306155323469) (leaf 461630923525))) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 53331750395921) (leaf 58219437)))) (.fork (.fork (leaf 53332287348821) (.fork (leaf 140204578889967) (leaf 457335431929))) (.fork (leaf 649) (.fork (leaf 30239724216359) (leaf 827006209981051255601953849414))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139104664461493) (.fork (leaf 577) (leaf 4563499))) (.fork (leaf 56875785) (.fork (leaf 1109271653573455062323789299776) (leaf 64328745918563)))) (.fork (.fork (leaf 133606435217507) (.fork (leaf 990414902064898750246649167888) (leaf 55040553))) (.fork (leaf 137996964618331) (.fork (leaf 58384737) (leaf 138005018534011))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 23 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 65427854876743) (.fork (leaf 4440501) (leaf 4260209))) (.fork (leaf 88521357615247) (.fork (leaf 62125695688749) (leaf 1010224360840251973481320742936)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 4366867) (leaf 46173003905))) (.fork (.fork (leaf 113810124972175) (leaf 443777786579)) (.fork (leaf 53331750412305) (leaf 124806046703747))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58039191) (.fork (leaf 4268551) (leaf 643))) (.fork (leaf 140202699514015) (.fork (leaf 53762445) (leaf 4440525)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 57629541) (leaf 53332555702301))) (.fork (leaf 4465183) (.fork (leaf 4506057) (leaf 464584073995))))) :=
  ⟨⟨⟨(monoC true 29 11 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel)),⟨(monoC true 6 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 29139004465157) (.fork (leaf 47380054034) (leaf 125909316690019))) (.fork (leaf 54843921) (.fork (leaf 737863646672391243276268879882) (leaf 137997098901595)))) (.fork (.fork (leaf 836910939368709853920291733522) (.fork (leaf 141304224768237) (leaf 1158785629363652716749034913876))) (.fork (leaf 70927023824991) (.fork (leaf 62129454243913) (leaf 135805726941411))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 12 3 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 633) (.fork (leaf 437468783299) (leaf 112713163448397))) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 4276569) (leaf 119311441666201)))) (.fork (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 132507057823917))) (.fork (leaf 56515293) (.fork (leaf 140200551833759) (leaf 54499815))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 21 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 7129) (.fork (leaf 1262776220732490710621275799678) (leaf 85218258296859))) (.fork (leaf 106115288703129) (.fork (leaf 33538661785629) (leaf 53975463)))) (.fork (.fork (leaf 473711993635) (.fork (leaf 138003542139035) (leaf 56924943))) (.fork (.fork (leaf 4489665) (leaf 49259331630)) (.fork (leaf 4456849) (leaf 140204577906811))))) :=
  ⟨⟨⟨(limitC h true),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩⟩,⟨⟨(incC true 28 56 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4588025) (leaf 4211067))) (.fork (leaf 4522433) (.fork (leaf 4489617) (leaf 101716973625397)))) (.fork (.fork (leaf 39729766433) (.fork (leaf 466329117457) (leaf 4407807))) (.fork (leaf 16084282273381965851) (.fork (leaf 56007327) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (leaf 57842559) (.fork (leaf 130303738880045) (leaf 62129454243881)))) (.fork (.fork (leaf 52615184480) (.fork (leaf 55597677) (leaf 42548682827))) (.fork (leaf 16404059292234702979) (.fork (leaf 139104396091565) (leaf 54516201)))))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (leaf 51004375112) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687)))) (.fork (.fork (leaf 434381398715) (.fork (leaf 114912724033677) (leaf 4292977))) (.fork (leaf 105014166282395) (.fork (leaf 141304358904001) (leaf 56318661))))) (.fork (.fork (.fork (leaf 689) (.fork (leaf 113811198713999) (leaf 124806583574659))) (.fork (leaf 475457037097) (.fork (leaf 4588029) (leaf 54225993848)))) (.fork (.fork (leaf 55794309) (.fork (leaf 43219853397) (leaf 440421933773))) (.fork (leaf 138005018599635) (.fork (leaf 68725987057693) (leaf 38118957065))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 46732801187861))) (.fork (leaf 4399639) (.fork (leaf 125909316427875) (leaf 54860307)))) (.fork (.fork (leaf 95119231787051) (.fork (leaf 1247920940039696207939779362936) (leaf 4440491))) (.fork (leaf 139105066770555) (.fork (leaf 124807926014083) (leaf 57731273482311))))) (.fork (.fork (.fork (leaf 452503003883) (.fork (leaf 601) (leaf 911196409186092210184163819568))) (.fork (leaf 4506095) (.fork (leaf 467537224469) (leaf 85218258280467)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 460020114175) (leaf 673))) (.fork (leaf 54139323) (.fork (leaf 89618989211651) (leaf 4506029)))))) (.fork (.fork (.fork (.fork (leaf 455724622579) (.fork (leaf 1084509830362490931464203583542) (leaf 42817151055))) (.fork (leaf 53598585) (.fork (leaf 1138971334737397541162416439372) (leaf 4506097)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 470893077275) (leaf 67626072629275))) (.fork (leaf 136903762026649) (.fork (leaf 107213323526147) (leaf 4243787))))) (.fork (.fork (.fork (leaf 102815008776219) (.fork (leaf 141304358510783) (leaf 4563499))) (.fork (leaf 54696447) (.fork (leaf 132505178579145) (leaf 136905775456473)))) (.fork (.fork (leaf 58384681) (.fork (leaf 4374829) (leaf 4325757))) (.fork (.fork (leaf 51809779796) (leaf 55450203)) (.fork (leaf 42334217805837) (leaf 435992208065)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912723574861) (.fork (leaf 57285435) (leaf 4407727))) (.fork (leaf 141304224686273) (.fork (leaf 62125695672337) (leaf 4456857)))) (.fork (.fork (leaf 56367819) (.fork (leaf 106115691307167) (leaf 124801751244899))) (.fork (leaf 54352341) (.fork (leaf 4587983) (leaf 62127843418129))))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (.fork (leaf 476933612333) (leaf 140204578889951))) (.fork (leaf 15976165094388424707) (.fork (leaf 106115288719541) (leaf 43756789853)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 53926305) (leaf 4571523))) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 48453926946) (leaf 129207851573347)))))) (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 4374827) (leaf 58384741))) (.fork (leaf 139105067229307) (.fork (leaf 1153833264669805403740172337234) (leaf 4571585)))) (.fork (.fork (leaf 49796268086) (.fork (leaf 4538769) (leaf 134702591025205))) (.fork (leaf 40132468775) (.fork (leaf 15940131898786537499) (leaf 871577491081897872010833952800))))) (.fork (.fork (.fork (leaf 44964896879) (.fork (leaf 4424109) (leaf 96210421899303))) (.fork (leaf 4440533) (.fork (leaf 55614063) (leaf 42682916941)))) (.fork (.fork (leaf 31339772813353) (.fork (leaf 53565813) (leaf 57465681))) (.fork (.fork (leaf 132503030849709) (leaf 67626206978075)) (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 16480603444543774819) (leaf 130307497500845))) (.fork (leaf 56548065) (.fork (leaf 54663675) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 130303739125805) (.fork (leaf 1252872095844639916863203786938) (leaf 4243837))) (.fork (leaf 51407077454) (.fork (leaf 4473317) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 53205321) (.fork (leaf 121510062301325) (leaf 4358513))) (.fork (leaf 105014032031895) (.fork (leaf 1064685864255900868649226977326) (leaf 62125695672361)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4473321) (leaf 1010214688548219814063071363096))) (.fork (leaf 461496689413) (.fork (leaf 106115691372719) (leaf 42686259806)))))) (.fork (.fork (.fork (.fork (leaf 58203051) (.fork (leaf 457201197817) (leaf 668530540958528860065840054278))) (.fork (leaf 4522423) (.fork (leaf 55528894341157) (leaf 4587981)))) (.fork (.fork (leaf 69826975162455) (.fork (leaf 136905641205941) (leaf 106113677861009))) (.fork (leaf 57662313) (.fork (leaf 575) (leaf 4530727))))) (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 464852542219) (leaf 99515801968661))) (.fork (leaf 64328477483107) (.fork (leaf 48051224604) (leaf 127008828317795)))) (.fork (.fork (leaf 990414902064898750246514917392) (.fork (leaf 137997233119323) (leaf 4243795))) (.fork (.fork (leaf 140204578660475) (leaf 4522451)) (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4972718) (.fork (leaf 53008689) (leaf 911196409186092210184164016208))) (.fork (leaf 57105189) (.fork (leaf 131403384741935) (leaf 68727060930605)))) (.fork (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 4325729))) (.fork (leaf 443643552467) (.fork (leaf 124805644050563) (leaf 58022805))))) (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 4489725) (leaf 4211071))) (.fork (leaf 53823291506) (.fork (leaf 641) (leaf 122609976598687)))) (.fork (.fork (leaf 4588017) (.fork (leaf 22541129293829) (leaf 132503030833297))) (.fork (leaf 4432411) (.fork (leaf 4374813) (leaf 16228415060087103611)))))) (.fork (.fork (.fork (.fork (leaf 464449839883) (.fork (leaf 129207986053219) (leaf 448207512287))) (.fork (leaf 137997098901619) (.fork (leaf 4588027) (leaf 1158785629363652716749034520660)))) (.fork (.fork (leaf 52212482138) (.fork (leaf 56630687948871) (leaf 118208171548823))) (.fork (leaf 110511187435657) (.fork (leaf 437334549187) (leaf 121509793800269))))) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 4407711) (leaf 4506031))) (.fork (leaf 141303956250817) (.fork (leaf 18143888236565) (leaf 16516663028424859803)))) (.fork (.fork (leaf 105015642808479) (.fork (leaf 124801482776611) (leaf 132505178595533))) (.fork (leaf 4473335) (.fork (leaf 58399683) (leaf 96218744217647))))))) (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602570766) (.fork (leaf 85214097530891) (leaf 655))) (.fork (leaf 112711552868493) (.fork (leaf 53959077) (leaf 4211023)))) (.fork (.fork (leaf 99517816021045) (.fork (leaf 1223161534422098876556561989742) (leaf 56908557))) (.fork (leaf 4424129) (.fork (leaf 133605897822307) (leaf 55073325))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 4497955) (leaf 140204713140347))) (.fork (leaf 4243835) (.fork (leaf 4555201) (leaf 4506001)))) (.fork (.fork (leaf 57729259741193) (.fork (leaf 101716973494325) (leaf 593))) (.fork (leaf 138003407855771) (.fork (leaf 1223161534459014884902752075886) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (leaf 70926889525345) (.fork (leaf 16079778123998781467) (leaf 136905372803273))) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 665) (leaf 473846227747)))) (.fork (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 52883652708) (leaf 455456154355))) (.fork (leaf 635) (.fork (leaf 437603017411) (leaf 121509793341517))))) (.fork (.fork (.fork (leaf 68727329169461) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))) (.fork (leaf 106114751783085) (.fork (leaf 80823433846787) (leaf 1129071441495703231432567619656)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 132507057627309) (leaf 56531679))) (.fork (.fork (leaf 54532587) (leaf 72019286728707)) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55401045) (.fork (leaf 4522421) (leaf 615))) (.fork (leaf 4309361) (.fork (leaf 68726792233005) (leaf 16516627844052246619)))) (.fork (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (leaf 5014110) (.fork (leaf 54303183) (leaf 4407759))))) (.fork (.fork (.fork (leaf 53331750395977) (.fork (leaf 99517413531813) (leaf 58186665))) (.fork (leaf 4325759) (.fork (leaf 62129453998121) (leaf 54494462076)))) (.fork (.fork (leaf 457066963705) (.fork (leaf 645) (leaf 53778831))) (.fork (leaf 29140078370853) (.fork (leaf 4506061) (leaf 827006209981051255601953816590)))))) (.fork (.fork (.fork (.fork (leaf 138005018599603) (.fork (leaf 57645927) (leaf 40134925950981))) (.fork (leaf 68725718556749) (.fork (leaf 569) (leaf 4587977)))) (.fork (.fork (leaf 464718308107) (.fork (leaf 129208120270947) (leaf 54876693))) (.fork (leaf 137997233119347) (.fork (leaf 58384717) (leaf 140204578857083))))) (.fork (.fork (.fork (leaf 124808194449539) (.fork (leaf 98416693764227) (leaf 55253571))) (.fork (leaf 40669405231) (.fork (leaf 52822711) (leaf 911196408632676376074215096368)))) (.fork (.fork (leaf 57088803) (.fork (leaf 105015105675311) (leaf 4588031))) (.fork (.fork (leaf 67627146567723) (leaf 16408510665058967587)) (.fork (leaf 56171187) (leaf 45501833335))))))) (.fork (.fork (.fork (.fork (.fork (leaf 443509318355) (.fork (leaf 1143928535060736335292688089166) (leaf 53331750412361))) (.fork (leaf 58006419) (.fork (leaf 4555181) (leaf 4440573)))) (.fork (.fork (leaf 4587989) (.fork (leaf 62129454227497) (leaf 639))) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4530727) (leaf 106114751766673))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 136904835801289) (leaf 16480616639220310139))) (.fork (leaf 120407194820635) (.fork (leaf 45631544647683) (leaf 46843117578)))) (.fork (.fork (leaf 448073278175) (.fork (leaf 4276521) (leaf 114912724066449))) (.fork (leaf 4407719) (.fork (leaf 58384685) (leaf 4522491)))))) (.fork (.fork (.fork (.fork (leaf 121510330736837) (.fork (leaf 51944013910) (leaf 67627683438675))) (.fork (leaf 822024830477183337389646970892) (.fork (leaf 16228362279233740827) (leaf 138004616012003)))) (.fork (.fork (leaf 4473241) (.fork (leaf 140200686117039) (leaf 124802288115811))) (.fork (leaf 62128917192777) (.fork (leaf 58383297) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 70927023743073) (.fork (leaf 15971660945005240323) (leaf 136905372803301))) (.fork (leaf 55958169) (.fork (leaf 4210959) (leaf 653)))) (.fork (.fork (leaf 53942691) (.fork (leaf 56628003282983) (leaf 99513654485013))) (.fork (.fork (leaf 4596271) (leaf 56892171)) (.fork (leaf 1109271653573455062324326301760) (leaf 129207851311203)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55056939) (.fork (leaf 137996964552795) (leaf 4456953))) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 139105067163771) (leaf 95115071070253)))) (.fork (.fork (leaf 4596271) (.fork (leaf 61029942616163) (leaf 452368769771))) (.fork (leaf 599) (.fork (leaf 911196409186092209084383756336) (leaf 4456943))))) (.fork (.fork (.fork (leaf 96218475782191) (.fork (leaf 53332287332425) (leaf 4210991))) (.fork (leaf 15935627749403353115) (.fork (leaf 56138415) (leaf 136901614280857)))) (.fork (.fork (leaf 871577492225609516479488393296) (.fork (leaf 671) (leaf 54122937))) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 53331750412365) (leaf 473980461859)))))) (.fork (.fork (.fork (.fork (leaf 4440493) (.fork (leaf 34637770743823) (leaf 4473301))) (.fork (leaf 69827243728959) (.fork (leaf 455590388467) (leaf 5218380)))) (.fork (.fork (leaf 53582199) (.fork (leaf 4456945) (leaf 106113677910169))) (.fork (leaf 470758843163) (.fork (leaf 89620063739907) (leaf 1129071441495734758279361364040))))) (.fork (.fork (.fork (leaf 16476099295160590435) (.fork (leaf 139104127393965) (leaf 87421577486363))) (.fork (leaf 125909315919971) (.fork (leaf 54680061) (leaf 4301323)))) (.fork (.fork (leaf 58384669) (.fork (leaf 4407803) (leaf 4268551))) (.fork (leaf 4211047) (.fork (leaf 56630151028807) (leaf 55433817))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24740957888517) (.fork (leaf 1178595087991454503742496538716) (leaf 121510062301261))) (.fork (leaf 4391281) (.fork (leaf 122606218076311) (leaf 57269049)))) (.fork (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 851768033450220264447797690392) (leaf 141304224751809))) (.fork (leaf 4243739) (.fork (leaf 4506089) (leaf 56351433))))) (.fork (.fork (.fork (leaf 106115691372703) (.fork (leaf 5218911) (leaf 113811198828687))) (.fork (leaf 54335955) (.fork (leaf 4506063) (leaf 62128917192781)))) (.fork (.fork (leaf 476799378221) (.fork (leaf 55827081) (leaf 43488321625))) (.fork (leaf 85221614641283) (.fork (leaf 440690401997) (leaf 136905641074869)))))) (.fork (.fork (.fork (.fork (leaf 472369652513) (.fork (leaf 40134926016521) (leaf 68725718491165))) (.fork (leaf 38655893521) (.fork (leaf 99513654550581) (leaf 132507191861423)))) (.fork (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 127008828055651) (leaf 990414902064898750246649135120))) (.fork (leaf 55024167) (.fork (leaf 1247920940039705221737177612408) (leaf 140204578398331))))) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (.fork (leaf 125907840344261) (leaf 117110136316053))) (.fork (leaf 452771472107) (.fork (leaf 14844413698051) (leaf 139103053717709)))) (.fork (.fork (leaf 121510062301381) (.fork (leaf 4227441) (leaf 467805692693))) (.fork (.fork (leaf 141304358969537) (leaf 26941189365777)) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15935667331822084195) (.fork (leaf 1208304440598833875863278518376) (leaf 1010224360840251973481186525208))) (.fork (leaf 4342113) (.fork (leaf 96217938927759) (leaf 62128917192783)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 475322802985) (leaf 4522493))) (.fork (leaf 4235779) (.fork (leaf 55777923) (leaf 43085619283))))) (.fork (.fork (.fork (leaf 53746059) (.fork (leaf 54428711542787) (leaf 138005152948451))) (.fork (leaf 68725987057741) (.fork (leaf 136903761928345) (leaf 4440451)))) (.fork (.fork (leaf 4473289) (.fork (leaf 16223910910703919227) (leaf 102814740209691))) (.fork (leaf 56711925) (.fork (leaf 47245819920) (leaf 133606032564323)))))) (.fork (.fork (.fork (.fork (leaf 4374825) (.fork (leaf 132505178579089) (leaf 137997098901611))) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 42414448713) (leaf 4243789)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 16512158879041675419) (leaf 138004481728683))) (.fork (leaf 4571545) (.fork (leaf 56498907) (leaf 124802288148579))))) (.fork (.fork (.fork (leaf 133) (.fork (leaf 54483429) (leaf 114912858316945))) (.fork (leaf 62128917192721) (.fork (leaf 478410187567) (leaf 37933755179011)))) (.fork (.fork (leaf 131403384971311) (.fork (leaf 136904835899593) (leaf 55990941))) (.fork (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480)) (.fork (leaf 57826173) (leaf 134702322065461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 466194883345) (.fork (leaf 4456897) (leaf 4424081))) (.fork (leaf 451160662759) (.fork (leaf 139105066262651) (leaf 58384765)))) (.fork (.fork (leaf 470624609051) (.fork (leaf 97318524526737) (leaf 89619526868995))) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (leaf 463107498759) (.fork (leaf 1044890913106860332580175134758) (leaf 58384657))) (.fork (leaf 72020360470531) (.fork (leaf 138004481400955) (leaf 4243757)))) (.fork (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4440549) (leaf 55417431))) (.fork (leaf 53188935) (.fork (leaf 53328528777233) (leaf 4334095)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (.fork (leaf 57252663) (leaf 1064700371882249584611865968686))) (.fork (leaf 141304224751857) (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504)))) (.fork (.fork (leaf 56335047) (.fork (leaf 124801751228515) (leaf 5014111))) (.fork (leaf 54319569) (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (leaf 125906229502117) (.fork (leaf 476665144109) (leaf 141304358985967))) (.fork (leaf 54628696190) (.fork (leaf 55810695) (leaf 4473271)))) (.fork (.fork (leaf 440556167885) (.fork (leaf 29140078338053) (leaf 4538829))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 139104933028021)) (.fork (leaf 472235418401) (leaf 51132995575837))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 38521659407) (.fork (leaf 99513654517813) (leaf 4505987))) (.fork (leaf 112705109844037) (.fork (leaf 133606166782051) (leaf 54893079)))) (.fork (.fork (leaf 137997233119339) (.fork (leaf 1247918824308831417896466317432) (leaf 4243797))) (.fork (leaf 140204578791547) (.fork (leaf 124808731320451) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 69825498701903))) (.fork (leaf 4972590) (.fork (leaf 911196409186092210184164016176) (leaf 467671458581)))) (.fork (.fork (leaf 131404458745903) (.fork (leaf 141304358969585) (leaf 26941189365801))) (.fork (leaf 136905775325399) (.fork (leaf 62129722662957) (leaf 16404006515675783203)))))) (.fork (.fork (.fork (.fork (leaf 1208304440340565946931072008296) (.fork (leaf 460154348287) (leaf 138001528610971))) (.fork (leaf 679) (.fork (leaf 54155709) (leaf 1143923699357457876775989264462)))) (.fork (.fork (leaf 4465183) (.fork (leaf 945862961526514563876414799934) (leaf 53689057392))) (.fork (leaf 455858856691) (.fork (leaf 43433863553039) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (leaf 42951385169) (.fork (leaf 119310501748873) (leaf 1138976170883411369896697168012))) (.fork (leaf 4555249) (.fork (leaf 132504104607917) (leaf 4407683)))) (.fork (.fork (leaf 16476112489837125755) (.fork (leaf 102814740275227) (leaf 56695539))) (.fork (leaf 127008962797667) (.fork (leaf 54712833) (leaf 137997233135739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555259) (.fork (leaf 1158785629216065251710269030484) (leaf 100615985504407))) (.fork (leaf 4440541) (.fork (leaf 92919001391241) (leaf 53385567)))) (.fork (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 16223858129850556443) (leaf 138004750229731))) (.fork (leaf 4522393) (.fork (leaf 140200686117023) (leaf 53331750363153))))) (.fork (.fork (.fork (leaf 4456951) (.fork (leaf 478275953455) (leaf 7147429601283))) (.fork (leaf 85214097530899) (.fork (leaf 132506789388489) (leaf 55974555)))) (.fork (.fork (leaf 101717107974297) (.fork (leaf 43891023967) (leaf 57809787))) (.fork (leaf 140203773255855) (.fork (leaf 466060649233) (leaf 1109252612881106658073752371264)))))) (.fork (.fork (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (leaf 451026428647) (.fork (leaf 4473337) (leaf 58384753)))) (.fork (.fork (leaf 4407723) (.fork (leaf 139105067032699) (leaf 124807791796355))) (.fork (leaf 65427989127267) (.fork (leaf 50064736314) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 53332690001999) (.fork (leaf 40266702889) (leaf 911196409186092210183895384112))) (.fork (leaf 57072417) (.fork (leaf 56154801) (leaf 45099130993)))) (.fork (.fork (leaf 443375084243) (.fork (leaf 140204444672215) (leaf 57990033))) (.fork (.fork (leaf 4489645) (leaf 1257824460501553204927940493436)) (.fork (leaf 4522453) (leaf 53286355050)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55630449) (.fork (leaf 1138976170440675999679115264076) (leaf 4489713))) (.fork (leaf 67626072694811) (.fork (leaf 107212249784323) (leaf 4243741)))) (.fork (.fork (leaf 87421577420827) (.fork (leaf 127008827564131) (leaf 46574649350))) (.fork (leaf 447939044063) (.fork (leaf 4227369) (leaf 4440571))))) (.fork (.fork (.fork (leaf 42334217674757) (.fork (leaf 130306155323469) (leaf 461630923525))) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 53331750395921) (leaf 58219437)))) (.fork (.fork (leaf 53332287348821) (.fork (leaf 140204578889967) (leaf 457335431929))) (.fork (leaf 649) (.fork (leaf 30239724216359) (leaf 827006209981051255601953849414)))))) (.fork (.fork (.fork (.fork (leaf 139104664461493) (.fork (leaf 577) (leaf 4563499))) (.fork (leaf 56875785) (.fork (leaf 1109271653573455062323789299776) (leaf 64328745918563)))) (.fork (.fork (leaf 133606435217507) (.fork (leaf 990414902064898750246649167888) (leaf 55040553))) (.fork (leaf 137996964618331) (.fork (leaf 58384737) (leaf 138005018534011))))) (.fork (.fork (.fork (leaf 65427854876743) (.fork (leaf 4440501) (leaf 4260209))) (.fork (leaf 88521357615247) (.fork (leaf 62125695688749) (leaf 1010224360840251973481320742936)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 4366867) (leaf 46173003905))) (.fork (.fork (leaf 113810124972175) (leaf 443777786579)) (.fork (leaf 53331750412305) (leaf 124806046703747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 58039191) (.fork (leaf 4268551) (leaf 643))) (.fork (leaf 140202699514015) (.fork (leaf 53762445) (leaf 4440525)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 57629541) (leaf 53332555702301))) (.fork (leaf 4465183) (.fork (leaf 4506057) (leaf 464584073995))))) (.fork (.fork (.fork (leaf 29139004465157) (.fork (leaf 47380054034) (leaf 125909316690019))) (.fork (leaf 54843921) (.fork (leaf 737863646672391243276268879882) (leaf 137997098901595)))) (.fork (.fork (leaf 836910939368709853920291733522) (.fork (leaf 141304224768237) (leaf 1158785629363652716749034913876))) (.fork (leaf 70927023824991) (.fork (leaf 62129454243913) (leaf 135805726941411)))))) (.fork (.fork (.fork (.fork (leaf 633) (.fork (leaf 437468783299) (leaf 112713163448397))) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 4276569) (leaf 119311441666201)))) (.fork (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 132507057823917))) (.fork (leaf 56515293) (.fork (leaf 140200551833759) (leaf 54499815))))) (.fork (.fork (.fork (leaf 7129) (.fork (leaf 1262776220732490710621275799678) (leaf 85218258296859))) (.fork (leaf 106115288703129) (.fork (leaf 33538661785629) (leaf 53975463)))) (.fork (.fork (leaf 473711993635) (.fork (leaf 138003542139035) (leaf 56924943))) (.fork (.fork (leaf 4489665) (leaf 49259331630)) (.fork (leaf 4456849) (leaf 140204577906811)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281878,293691324575685899065857497704298160646143447109,64095750325580225478420028559438,3961659608259595000986059673680,293746281537079174980167338860498580902307270747,127596536630518583394,8451416384296620163979120742,8451416384296690532723298408,559878120757257931113495510918467720,147384471705,122368679916897112225,8151540208451297402940133538,3822993396831870252159535780003,36775956644,38386765989,38923702438,43219194023,44830003368,45366939817,49125494954,53957922987,55568732333,56105668782,56642605231,57179541680,58253414577,59327287474,59864223923,62548906164,64159715509,64696651958,66307461303,68992143544,170744811705,64987767121915256146639552876730,1901354979516,1907260625085,127989809984170758335,15624128417435850,15575371702440139,1038482444534174224814286,8451416384314775299976958186,303476245283290184458277103,64095780548725715844149396214000,1761687081211,120540664061,122688147711,146312696064,170726461697,305741993610885359085577106872766697730,123761889540,148996395269,124298760455,86238722273439383881367815941645631050595296612624,149531693329,64095819234351943512282986811666,118260847290719539477,121467608145554379035,117432083801528930592,1344012992422486294958008871585589908982561201649193260,244597424051107799771622916636940865838,252573684006177816238196290913606439215,2463393257464575977720333305044820513088498160472383,8153984033592630577723019586,4482700129461215894136961126892461297988,106551312390378294972741,148461097286,146850484551,125910946120,1840079802697,3644632100508856551023087980882,328339924373105307060460657119346495827,43812342201985809133755960339599700,144701428053,15324652449206617,1797660381532,1803565961565,15320253865824606,1031704150026294503215461,145237709161,1798198038891,311057201673539447808240220712296157554,150605697395,148997968244,126769088193474859382,133427401080,1846523040121,1852427899259,121503641340619854204,1834710438269,15223485031092614,1786386157959,337644682622688423273093138116352283016,121467801659600867721,15421421283807627,148459786641,123125328636371276178,69235813989854400959545846600084,126764729727234609557,38682501290526603175637321275183071092642203,4721985020816235739213540194724495856031,3268289863133344097525284802976,70581075010332554258768285503908,1051739546661867618931112,567179788214572678761046820105851312,147386044849,3693336544184603059,4615343940339763719919879950772,15025548778312119,233962301555045857633859777429498761660,300614911058226606907760335218533840786827612607,147386438080,69927305056287634861903425376706,14928779943711171,122296565148254540228,127161046494980149702,1051739115552189626388935,8398524109233535368553402824,8345329897430965788102201801,126372767029025149386,8371927150906203168004215243,297674348736308031353250251433265023740255769036,305740289611161949215212099532488085966,4692738435204877347167925724912043528660,1051738754028333201691102,128386126751916298721,8451413137669663191098036708,15527370857255398,1041729071504341245628905,121503834854666342891,126764681347112178156,123918058929422537198,4971874301383395579727426818543,8451413137669733559842214384,150607008241,68800059097207241285037682954739,4736606528769869814110629977566932472315,303082807363423605350829432214898610685,297762730957931339544663797236202738174,291116347530664348959679488703600464383]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5967946682622153222927872291611960206246508960260129192247887500385629742515757759024007121402481538320437420427086107805805140962839597886384512801566951558407238028350130153720957117035426752629191504181721917118373014861577511988623297902595743268415090523348903599402241561555618883257671154926786294378347296500816764990090239981119531681276643858397159845542833075887298614775882890109501817311616065688993614527732811189590071017901376685151760414777080616006345721815474824678155187799742158003983524652812146195269679884501147749528263780987513765906744703911283556753159974263050806842959613883982886077227545496893153386827655041558537878190839357063191611064038987399728109702414676062190702982504985962150018031752202157644355745367668746679292704938748594153730492321913765250118879106425814404034884483338035331668055316419274807999880698847155112274893712619403377073816932904795958706709261797211371442832766960153208023766864782666212758995685693939621155205834941745023380739724468653715039488477308593916501648524457087292581753804906724425323541639727183703633092066996459711176770813806790105113537768004994053239843898871438466042614208997324861638988112398900735465439905030717259061313461596901124386463427655889910281311401196635267300135714229625002755387466865410487234781615484073758667556608644022023348745445992227677319193901722455470595689196668290292120880200808657927600860543542488284985156837180635625762971238892256926073445278858600249265662858501869093293223164333316015697128544325214058945261980708240721264720009862825890695156784839664986722722715191920657240831156993121883100213595878536861704282360578375238264971012745412538051332768999038925625472647722737988193522716412129689483402924894525217866772982397162480754918019210088685531015688166047028204734400300940830680284131665164772112917311057057040285364595897799264122288950810392961651103534764496678813131781358717747151630826764002602424955778284476553976501775205270651798451180921170617494084367937422414604326104081769691159177689127472209313823643395203930400888853363416728082788135645501434697761535651421712317220336452734852772370210596278601831818649205146809984456017578703469530229085184833644272419679297145022281246086969918840762504660359760866225478828022119643135551762696829785747386261679017490703759279336066848380236092952842312214271909136708356526062358915680027798103671060963100323511105823609050108269268985400134973383556380481867527547353878290955734454394143035966392993237885651184718884016331058997838971905820543703208246142811514159838845192016011636456347050707394133897553815269308109382636863269215357773015314136434099868944254065144641293767831632125495344365370094731048947812554759869319455795185551038430211006066060215269269357567923126559177192962116702397762220285729795845674548452680997881155975237632015232666442625364910989279793431653225984899458887274379934802999047719996745142470777473024190268736375232349127509307395836754960024293832130745247214202675704885034649561720417950613343275555907603381187801339854844886762073173350690270468701669735104208616840528276901440720329393666844894259182620212195910854872933339348550843827047837136906020470290869397196706571802113404456922780609890401347983836384491461872329793936185309259968675257959032915082138938044958469273373328475064384393730065105629975199125434371446014977987228599106492417280021662402506)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [20402606598,1870148243975,41945271053836209382297112546185737,70581075010332608579074835452432,35536663516926800410117125085893147,69235813991036703948119510979104,4736615763168766612058005986942802563619,120540926501,133427139110,93181479624075225660707078188822138465730928054828,135576195632,69235815202176403069772645077554,69235818830280045900932190638645,147387617857,297767761025218769955777777254577214023,4446932103659464068746516369994,124300333645,46710264399,285804709538530755002259443106014761552,148457951825,1038482426519775446143582,297762730957926503398663511738679300703,1798197318242,576495316749756603471949587488772726,1845984662158,1038482372476579113144975,1845986103953,1857798705813,140938351257,42269611266746657269405941041074843,271180036934751020713509114522490376861,244597423456874819511891398246761239198,1031694024579704590013089,36843219267795362675362925625846765180785328,244597423595527730689330853911855600305,532374232387833465962916436630409906,8451637450077511537241461430,37484250259842012506902998250787521,2504638410930206115896554092240310257160899,294727710330451792190243213064667229544119374535,64551381168808963453445864526540,2463369707877646329382295843326324596418747845153485,20317596639534802527948758015952011512898637859129496275,128386078372599272149,20317596639534802533265669999091675004513866100250874589,283144549279841255679351079270186554111,9833197860365142662722582444608522269206364668666198790920,147385455369,559878120757249813249022404493906705,305741993333568655955527711118776996626,2983761301602418129482976809121468408402711,3961699507091521129016755229466,4337971620718603565688125330203,274454940333379726998606626,37971137029051781328765050830295843,4833217761362263787724288037668,266528063735506930964549791254217921317,148459983654,123918058931033346856,4912455596463784758257938600745,297767842154853557047076794422966358827,303467979844908465599124272,165314110324380478365209578702401525725342689427210297774897,8451637449356935600889205554,36347989608005851935649620457165619,29857420400348812579478538015904564,37970849813664483375029323816407862,36997413008230420575052420924674871,297762730957922875883280830919040045880,24015403004543931401038843736167225,297767842154864438117323086832750039867,297767842154857184562459473043582358332,3961659608259324778411347678014,4516285764802221305012859179839,3307908780684086572792720855873,3307908780684086572792722690882,2693854246634682870958395888452,236621000826574076888484617188686304069,3644650234838908665829292249926,3644650234838872628229737812807,3644650234838908665822849798984,3307908780684086572791647114057,4516285765982939033117445460811,4516285765982812925730270483276,4635142517454610866996138087245,4635142516864261006841076126542,4338039321449963725856814338895,3406956072347351475513652417360,4833217762395335503453114078033,3961620920271913868842934473554,3961659608259595000986596545363,3961659608259595000986596676436,4575694797429831507103957062485,4575714140242945341170752361302,4912455596463820795857493037911,4912455596463820795851050586968,3367337155829644687171580990297,29856945013239396743135804331037530,10527187777519456040206032219439163946605876059,10125714474249002219938788087332641783094023004,1762224018270,1774036620127,1810548298592,1834173502305,1894310384482,44461379309302662587322272380752739,44785977091124784314196519618745188,44786076203709068153779755927016293,45435113311025921607346067968168806,372204610532911740553959383720701825895,4736716620114328340358944851130610750312,578212002633638396551788109022761833,38803245693227757678421519636638503999542122,2874872264247390952104575085562689161171819,350936555694264008684753275828303762284,146312958829,5397653126802873961831221793647,44217990394058842542234905365320561,44218069622222537542325996582736755,44218168734806821381909232891007861,7883151592712914041070687096,139865723769,139865789306,139865985915,139866051452,346276550036751212157670131024632615806,2836760639152245844196677129530331121488768,42269433000960491897992718200411010,42269789607494636109080268566762372,138791064453,138790015878,138792113031,41944914447302065171209562179834761,343623854507069263137482427995545342859,343625801717446971383782336996761867149,145237447566,43893333193531506056603218662593424,43893650181148394655126076870431634,359576944572955039761373216648038552468,5556109451831402637018309694358,142551323543,144159576984,356910374003030539140900587506875372442,43567685481380364176538565123380124,147387093917,147387552670,148459918239,148458935200,148460835745,148461032354,5476881289317138299424765744036,44867027501375695995801217406473126,45029286778204909359192795416761256,45029465118952888198867122942448554,140939924395,142014452652,125539552712201343918,126332283006326477743,69235813992955435547764557419442,167520751252304342383097597882519453640250911222424225813428,124314472455802131381,127989809983096886198,8615846824533484254498001847,123125280256248845241,36843219267795729181776880734129774940722109,168599646072006047661516933076571916845089947349735727797183,168599664030938167183651991963510562384661391135029973849025,169678558850639872462071327157563025589500427262341475832771,124710789224084607940,125539504332078912454,4586521565243464228630873813984763253705,125503519518209741770,125539552713275216843,4601143073207005451210001295472451392462,4586521565253371375722615702271308927953,8424816474508384708024341460,127989761602974454741,118296880485785015255,119053577583770801113,119089610778836276187,120710959421247787996,2446561502417042607536781523248149003030445252776926,120674974607915553760,120711007802981028834,4453598765664926688139461968050586981348,298786750894781312776087301023970678516867601384,2967424424514961720574726897470906058249195,2989202495997901782236382872346539223782382,27422946894268903300566948704785392,40080557174451183692190109838808050,40080557174451331428278888808518643,297767842154864438560189090580207244276,297767842154864438117377160818630595573,297767842154864438560189097180766671862,34238985495089327314007140776121336,38620203875945421084130078857466874,26773998937976510772478590708945915,21905774882800077508576728058008573,40729594281769365617581106337092607]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 275944954412705331664337200770272027359236388098988005028391474226024845226912853166109319916220086921838263333152595445519669354951065296100616677428403424789704299027053394368069148236028761479797566368029378800766472766732641439515409825779435051741059423080405488040711106637960989600183401705157730232152486786801005441367416203804246622081958880148816919482959602563155813108456191758430024224370797391287739778344930543709782136387573057737620760287890506476961299358650030010479896090500884454092524619965498597751304426170828407070033704347630642766394667547458852333409153704155143412703254096452405322307202954163617070456432699896927464662865243507474234262605898326500449060821646859699337582399065459652392497529891975915018175501377328495636313027106638304394184302116352167109733129580048749722536617960123139773123824030132013311985483439017830910679413173227284821394511129211963211693576253197467311082414553787103419607163986582025401226381023594035000839356895367387322485069782170517418484476420057873881660681528211102357918194613051435037773824898811088268216877359496421316197117841505270031510555285640444001815444095887407049513901012762512735934950830488660672962585680655705283676353725164346080591131568866142212354872439672750540808730013261935292790962882125099305644734778174843476147926949156498401686179368384191687187310049450307068086599178526308798854466022552335458963216945461172785583811485415837223115701094019689444565021355536132254822899959169999899243946840275546331269352570718121371229648993608648768110854243986429873183143040490878552622202280576978460479147518498700592799973686048029085953440056454074763552031322099794102989459256451568279447202043532842508522432816681111382037818194398193091077485616943576470506710478827511115929692293239424057613813930418767207130836689941405157507025277893140615912440587569327668617578038343757649471736965343854828439188335138283052320342387344732654921253724952756953197621369753355093980603025461734578356179631831898184370357582902508068855168446836487506523344569284927103439396726899466062556484215214575794616391843526633208679211809579946220955682919548715181593911924091054070794744257536168834209496902394876966140885633954450001442722901928019245962756499186224001385821245385517914551988286495104381224396484219723949863058219989222476278576428258361793330947038131653460330298531346685358890745251821503895578208630842095460131041678721445619306707380252184680530805524871537905329738794116844298537454984035756129607911010235057680237663771431322803108879476904751347219635780977653315542580591227155175844449046394000469924433620474956413704408577159308414624544744344684929158272542094763307270413816901606346033191103571946411930905575557944913863420723065277751606086668905650283043584332254376602829772910053764865248622767250966346909540040532020812379937806906512010596084713373254924747351959395075734537216809621481542165949696717484307158224284058710902815450720843690286456818974441716405582738610612520392797215786180951006420066364905554689651147191784374967351629778752280826931530626540191991672091279654029262561135460265898699150703803568107423501808515512678986965831315122312891281717232663789418837946156511980134585117518615261990602938320980942420403295941014558703680814094259369867826996497768663897435574752726179647505925132105459294282211677599009591613691756106929757102513299257799169062163228559032368466797177668393187505903623292314748359149476173073413668227270683158163246506703084654106483822580096894735230501679715921975884132135804709854349337912921616892799004716303872485732196182683947068100988777465519589974582525660843629599125362786192762893671850522620609386153533374506701421191172330517297099977934842)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [40729594281769217737377141439009792,3005544026357473576047363135114132470993922,3049100169323353699370675084865398802060292,2983765954874533514385707160238499305460742,38803229741518084215638617454737763683701768,2967429076082324593615180072895991424291851,2967432401262328468139465179081774431310862,356911753345538916631358250414921552913,1388512248159575844715641113946952346637331,29856826167367814509814035403674645,7991961705168306560635376665,294816913309251991351516008241359582953084130333,1860289489543361769576930435247636161269737347250854481732778209115815615563666475,2447661063330048512720323292452462393123468067574829,69909253375505328485190044750903,8533844406189608695457748025,1363652269184005186958997953219704622072777987831301340903085118,294727514325814522398394910464495108808570410053,1807661689774316348168214275873845123880008,1051738321682768973370448,64551342483182735785312273929301,4601143073207005451210001302069521159254,4601143073197098295116248308012542858327,8615847119681389467405227098,317876188716927786579346616863273541070505808987,68344497162750221343874805240926,20712693146164289495920955574467334211391008854438417503,1051739150345117590459489,8534839054684247048303481957,536331471165347983835383557687186535,1390408047256790813402182595393897836421571036110684956095779946,559878120758468183801602772959040624,11419337388782862133433679385254827665741583474,359576782283967649014792691971842217076,559878120776602071095822210579633269,2439314167962716772951626198374783740023926,8425041082045989695397926007,44217574414771062262949809348252793,8424816769656296485252338810,8478009210553350222332925053,1390007563369842101286682161082012124072068812092604191789388929,29856974723800044138097053927773315,51800976127325924550891058206672757627769683955050937775525572650504934763977086086,420225425039073637306765185820410010128832673988843569889408928484067889429070538183820,4601143073197098299838614790882188072077,558077341935084575824410840937567375,529029348126754341461529853155185808,4333299087964585534618404165182371763346,124710498953014875286,1041729107541934894617751,4736716620163874957330856627724289184921,29856974723800044570458011318129818,1048517509358860717888667,69909257002875335211928843457693,576495772315336434556851234006439070,8507248038050141200851735715,38803245693227757678420338756772017273738404,38803245693227757678420338630653635521320101,29856826167367962137818616701555878,52814989878483836185801756221075139416170021705616371925404861825633221240539944119,37451935260333885005961265056409640198902968,572696603652140093654513618131129530,567244099596145945448374876422083772,124710595710038119614,161562561265188049732697185686776405361685330871850929067215,300827955089699307344483615399050200603007489236,8369173125208409307160057049,68560266232999867395110442210523,329668746621658107806823773807790527710,558077341935084575716324449880413408,10730385641539330753436719771694415321632452550887938701101962990818,38067225435891838160488710591369944214869220,4446968376157265792581243442405,305741993521735540893473452034923828459,3971599401071679767019979740396,4677450348870318467740678905837886706931,2529427459355003072871142133728968144494813825045751,69909260629505039838295317288186,8533844848983537250785596668,93308788478035688453784327927036513864841904581366034910760124073219325,4722649634814009722271933780220229752063,69691380764739191543320626664704,317876188718921790901629089601302459705138779394,12359265342473867082544087313802213946421320527483727779076,2529505155020585054826094090443733931412587174958348,297767842154857184562441458645072876813,1393962083348219518245216042891801343300880,3054544682325617081271729772257355939976466,93545382950092633970288904407599118461799871026454,35498386128605884699597656324034126441190679,578212478032840907416926284342531352,313863236119338500108768643247173838238444492057,35498386128605884699597656324034126441190682,32535500803103459217715616150263067,37451935260334172221346349400827954895394164,20724127867405212724713028147752963461939242905115432309,9101709072308278997413176909689239131866787715579871112207876354473973016226658578304547380166991000605529473,314495450295464805356949020216209252348690960239628861080904252077203243716536543278238594490320351555864292169429076802051424033676826012,2967432401262328474184094277154920304842141,2967432401262328474184832146917868686906782,11097328336223081452984533035840377257583012970907548676113106572703,28949713168868801210534967220070250086305998422570759478468342350327098922867974840533268829617,21105432402497185076269732680360026335394593137586643920809567184272436492224442142839969996037405174275919408757070361656024911917515736738797047,11419293821338537216039977538843305991567021567]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 5646670999600228401989310317638871538934258270473636012136897157375994558996676605053344194691831925357836831794896948484258462406459599826804506021317362575197074747873879594810762461088827657134306518077485746438820044646472625732448878712862799662943574120540787647655673961719746743547527185042216238611334157416670246010701934590465466437046812867797650378621242533155473066977831790574896755575397708888444325469747610205738214385513463995004486080859170822871920327395841610810738986793452968304824902057485257038612932016470004674371422624752653038646551285958161853011996996760317771636867555778409673368521447966622148246942592264844008432275306526077922689786503896369234646179731834210173595818063742776097544265618463538396097380248830469193042154094722351581863410392097125896545767025514786567101785642440022957737661306102543939081105982807047270021525403681619566214688437023432246010537320129024871048383672666330410737799613428031358203606028899183582476789104106067936338795628638682159202015982917373905425388709529219812210483463419070351912335049203532442165675229356895843013096407467015012117533328077697366622027166263484653293568027145627496707134011251492103800803476743903288926998884136819589577503902887486760579075512277792208154227181432836657708327970115388059091166604111519574050401655816643405342714385229393683020273152613266593874044982314435979634440909035188806007986889889317912434774355991206115611928709805448260797289687993657362059140256127803467144506557514960335798860100830951144648664736884979658774111441476808033018218592929471297934032074075085835140921177350627082364657991077979833518855511823849536122776181256777973677160939538710667778136970098645547800015179346588924954028942892008813849435362009288299775565713261948100242103479624813802902485066423779246632153429822069977788340293203709812397475775114912614865289308105061852720709156872970008257779149627845739005265091136496608586766859580307812133206558426039259856695355678299551063195046392912567436107285996625514433581609945224537686350061790232212619962533087312959521374805459274037958577963645118197339429484734094179343618671383096348271745695283075100425889010078884277005546536580876356436481231067969928256412189515155941480363508620272983219562594357083346075004591219992720973144383781384043184166088354078274306671956198449041932178341428860824921618283455020353881194002750520078364375211469751818143544416398273533244894922045905451348275924415368401180792076416582052322583189989066067809240729417217581620375979382124214561704031138657790208807498246890790580292179684377640351141012911708139283328033792289840720512299099749445453850909266909402084911980159861443409412843671247240034610278934167611080348851004439690588667782953253313112646111101200432866284271715285984989782848056210667997002098107227165274771190870430303645444537573960761332866708005434023327160984499895582388205158545053362882330201162555481227275813021372710881328527830907953460822943705231021885741725424170858467132768271680886397559105103746347181018610063687019851943636357000396159219725532355301204038575733074903914058692965411812722653290337436807315916101133420478)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [11317821728814356526418962743048329291547200490170411981014531413582,93547211872566346766082694787761978230197593413267,51427927398615540102876607421557337810231817065482526676981477,38390557897395606122674440944361480999596064482376569956165069833642974086491277222718919774748768187215062566819879325577425063089908,314495450295464805356949020216209252348690960239628861080904252077203243716536543351798380451883016755735396869167615415753000974549096447]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 876276143961328505751558582448583928715718498604642355860859007900700210791445711083394436637735083410205105712055259348862059908077952221675382719697796850124916041077351570190426175307499158674479241818060044396818517826401229718549966778554298124351999710888014413135110940290428164873016158747641892993368753968880505446146553972307762367785958331276632186114085166145352976747837657550320004504973984283265278545012339112097503154667804359830167692055057382072056374834852529001086505768909215854033396361539308654538748412222584186375371027995021136314601018604251882165120801856388555712985937273043591194729754703092948277413219030519125160296783703562582950416144377167722921558969626067692409929341265970580435805549069862694633018183090761076966522343797825175555159430681459407256239675007608431107900103176972413649976518091445839487736580739135781910843879906278811081284477339606043269796527365216170823537098652568991702241009051259301311133328941448028578432796016921766367166560398145252190772505606977855077474303442280786797630204934222852407108008442892177522273229729034956623921128616844019893126681682461046521072478833668910259336024876544650709584610983023011867891713275887035807634911873666436073676246806590099863956715167256515905104120260432147101159110124006826507200424051420551237534032811971755988466350167869352995436254231037309268592089285379379320484904105259987580278704579025626711000499097440531517349436948058315149641814961730095790273249674885115871156882082393691710497178297930931626988273537526119195130392170347463871475128178895560831900815984435843021196980139573152027986232166557539301528928701008455830372656709320002876343250492823472882914605716141882085378783375284292662496568494423751189179668911508207577346071057620487830115695145271252477706676111418580787110101564838295344800208915713651465347584275891943746032160587282126548198021951471711503511572019019917195593784807042363459695661474733418759337215348902427527098816537911173782418949856587394006773943727719882103184387217500331950558400445510040519801889162608292078732298675663625854121440313791679741316501790331525257892305355359943652501673333761105608616547751315607249499234813561540072262883966418548601604350514004053876628406431815006690616359233298577795813527983558198875628141367504522820680354779357513958555614100894653225057946456779202924601236228979947961717757342828775495061292089246450757099870741160330020002373435832609681778325230814291291441964017084791291301412565127790797748897479375138357138589142407044147808086606626494183810453789024754966130512530733970171691864651672601898965594932455143836341984776004268184018672198555961465300226877678750406994912609107343805063387101)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [570911811031785120832488057880516673,570911811031784087796805531636144196,4686346986182354458751668139606233966233574120848267952915612055456189146601473555873481172035879093357167531310002799854955370573,93308788476830484920590085220380042295585973208352496967169834288781398,570977825789833797331625842996746332,346276549967455585358185401227994863711,169746999704830523150423430233179348896964738618812230899809,2571157996416705850811686707949459252914671842662499,29856964820279730161315023364266088,343615903852027070285589522295644035178,2603980011265027247874289103612081790124677924919406,169926009045180370942606009131693604531452335454844583885557544919814072892741232517321001576718630823148484768344128159253370994,93319105800649903660097072106906798498461944277562334463264214447396985,127019783509715960529432565898985736280899739439912336652818869959495969432549833284631917263658103010091964544,123917962174010103937,1392033866098157958729601304771206107322274349887962898724165250499871975484111876027324196204641330564565145260846535057859470793020,1392033866098117598761828426806834008321657532045479724922348397141708283803583007915205880384051020906370294568344924327147594684814,9278160914847124103613942338420394472792660370,1392033866098117598761828426806834008321657532045479724922348397141723094148631879258119059977550954937487754231808819434277715417569,2221506862812869284183179805160045389027811,127005341600621685531719676530028183914744067472146246117753122322588939200439574673034240313154630681710664173,753433854408540362463136468466724902655540206083839793663983626725766807794542365675223160363794118093685323148099364077583870581190889890937614416377849126181771775]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 420692763539077188546076028050259022950744869337813189371396123606615077110615477087332279252832893828509598768282444097244615767365734296746039495482093309030342507714953546502028969475115452091194202747773026993333081538729814508732776884812923654485841042059679428675807495225807421537405824903148633406233634687238144870336062606951325522571837091019421380400390277921820501153588841168703877074209876262851870764299708402166644990324861380559798593768294251807800308028921159740550538766271771474751087147281126358013127470661066907910399305626856756382798265293461769890997699892664694818226675313744809670663949699234072429536868176044357561348549753769492282282220934560507106125540415136977045193357818042519094474666522188627280834397990704648904800694782837844900639646115130182866766436732762566553593077334210047171330934007664836390177180739614573798866321041048062055460300485393928033204806555767111442621386514003119384402652373807385357928150933664505485453978449183804349301631383204606015835991890669175235918793284272090957557339877975149213476059136857232921565233675454006266048067679581701353652733226067351745704092076312765705811836704759932655716536436286134153595955946579966067262717910317859102961470329754240961513713734483737669084849982317031288755930515425016801607917080849758609382899267807321171781901715318282587534383926679488373379361481954110269368419968988864025897365795036528572654891199527085246496423989387133297418632211136116464435426278466836668019003359690749603370877974818040090322042210478147960319922108478904838341197459463018359785928721307306317181580198268947012602470669157946895514813225146566655321367862453550329224455830249026421317663142957203899605235365334004951279130743819206322670334349791829503285410725718026219437933050373034933860250519857599369779522305976954362235504604783386500909234190064678855351034730622805119804425213586884971171127181702440068511564158105282005157576575215502365901188788553200876039791331794921020230650635541737741394237982239989724983499924011213426060327133299879794783480573953093707149823907433952941419667103624941174019216017625771555434169762328910347759808971914170398868065473414650846119254255014365112028932732699501399414845171578688894262203775383696257306527252010216570796779342659866648440674971348579333389863514165265090400235624576351047540141477194684997174877244714828912763168546994988548040771479787629504099068212655667254018522229839563983440555570677582821337654381641127467332464245464247005411023164031450292743884861131006648182279512388911355570564610754852037060225620859242029431129722751257540826074843262698663528554349424937955953132254979126350097748357513014311082727562131038745508386749415280747733854208942541239387408546816238089879089908378094775126521291989115849667543978587833051522723357827192440975046756675770682)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [20742921026022994499829835099083691959405802667818661405479139044782846994505994149430468750602349296595400384409285622340179,4391781955624184819130839045767553981018,40242836246230734011486512979810907,291119349327285688964126331932235635294,40242836246230733993472114470328928,8609122225337674333951574607970674652257196652,2967430405310508553880243159746167185709697,2836658285512980501242336083551006860057220,1354812982023880568596364531583274383218073570003400152699312776,24015403003335005581428613681814153,21128776455212704678148909593861314314544682372128348814,21128776455212704678148909593861314314544739547270781586,29856974723800339592255804840254123,528804429267223776993679060678843052,108521983175888527780799955681024163878832344406704,36961719940942537676195388372331602817161908,577745123977866449919271924361997419575657558409222844,2221526136619016140598567471888444362070718,165313915774763281825333659563038122412833668447511871855309,578199712603116866558250497722915534,2967419105087613117273942953059006972074705,27720675867346878331187540003020944184981654004284474417552015504729545461,174754417553949115548774891845488757754642878511457828739835,4736724327786591513478630894235364530940,291121621383012672350828344127736879882,12359265342473867082534118103833827077374541974531625196299,6059912741271003125864430934519188964969538000751646155064186724215461010840332,2513356830341757889258921701151757638227613022067476,15503581737923165111752443667889284322760340350383255971834360197653438794817570431328014472870809963698973,8615837084598515163938790174,367550121552175152984178522314863156000,6277859095411165738428906736566172373154893040637814348578,15758912638531434791257940291335119733431673506070315551470499338126049932011203415286757285182147257277223,15505295996479798570872026215303369773638512682154848228679492644062206080438900677977525161534851765082942,4601143073355558255924246935057416067935,1354654337917856622678776005351608551951049321816736639089744739,297767842768886324823196555219233151844,244591987919657471765626490882205588326,6277847120231768024639878727851326128492172736886610172775,2931567749430542671314674817896,2439314162932590058354257566241443509443433,24309140885626566414948164072607541318466509674,316485093693564638698583561417880578272298848122638517976370890681811370088445887501946575476365395501548721567538031,8775395274749472939137420334793931226229181177233852077415241867562875983163209266173507132691218334515178906476190578,37572784662474171687533103517520112080755571,8369199392309052587780184948,129500668095365595799435128311835646626102211847137629689630217494076617684886968334711691144985768023486995317,2415508027308760672502751156978991743349081865296758,8424813521786187682050579319,14605444096309865622820857516838752096113052029781181249684170267351024679539622307750308471992279292287864,2967431071953203042390838193906554774592377,3005542697048348150298736149938912814275450,15960489665327437170208110096582660884376647555608144218298663673570233038086937056055980659083668745198460,129097012338404530532195870853169353767742611067705719854129098018487257941641447656849107540690997780431346557,307796251955655624610592909365736883765180734334,37572784662474458889622217725735091779246978,38312214258677607995443701296972292076444547,21268923140768821806334701398231428660673513049579363207,570911811031785120832593610996784083,38385009171417606096374508571285982484278951723477940218419067774654905433300221147630132975081062470759196953576430674369559159479258,314495422562675572340429493344126559439024208357599169445320969370255633306261497741252475687035468642379801305772825638812665057994972159]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 27487523509490038562209917729283482742559305759516862752273871674252837144657176252968679108522697007986111746580494543370035105338079966728741182585438447494274159478794964613635956291713189136816659595206493968110581978367089328660620326280536623057666859731806385121630327655330982335812637850970936711617850643890909846775304601995919807499948811448151251971254672927567216008527833352930454402134099403833798523209170115569991747269104585384778626236948500254453514736982984909547685224279192976890279334689894487168389976619605843621112894328622375526890808604617826806541693544887098418384689556468158621606952810309496002572082397274713142020422559132698463229579816857969256209281250838845864775627704005088322519502125890905504551597330146167315107951971989975286704062413954508956164748530058859065260459973755863155041106546900738119987839059626275266875436615370788388724026996129805280257654980976772291534264549052718959242285548984454129151188248073969271644364458195798281573376322102776141884343070238085419651158015137891556341727960883608934398711197500917267983043955764720353476024482111270352794248458633501960812400394475515277749549936158080301468148783879126575180428376798212008327646005439737862128441648961177524041111427226476509822662032179398723792506962401712213130288016675389156447202456824572446497089648785138825313289473287272703758360919156221032253857337043794490279678576316450848537112449899249063957327441526006750017858716741052408972236383187570996648324159366842143703274189345952431998520121500441061199630728527000747291198857020809226175385840124717460378822068833524105132300241181242273932417490623081589698587816848231727152170484767842545141220754208796546205295036537383910976054576589303508386770960737988831299238463704121642493693016182345999729122910180314997704988923800215667981770992174137829739818472266736037850565704855243366350021260805835230142979623104422253062986401995912773471733162196642352566110997184161669886758413851717179233318786154174167594593326836566777165722014844258982504028549088324937912303369093489713069104179909136223330373733653603856580645522766089055175062582029953880370306242737965265059727808999904007201560026365151287085291804486066146554309035126918044066632688504342903521785433506877687578307720327266534981002303295913804690101643897011800019872607772258463748986893281187867142123869808770673919414634826647701561604891388210506325542237884667245451513415686909264851645980476676209725375169639686502490450243566756014323560351556559202298242396153026908499587930555055083290828524928762483770542591547834514598912879714392832000120608493517816668197094859517433950817879724104428129059305562957736538626842363188539334081035811265290587950751373780985883840123045321059731360495365939783773248810059327233172925001795063036382763839599927910247012330243666470546940735019094733332410352525639425321579224325497602428083994753940689284125732777307869403498772033328810846951943754238690008607069975466184610631481339527345872179446289479121956501833325042217938724029638628174327816903713415282046851237395526755160537055768634401077892046091278166706181268720)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [29856974723800044570451415052885190,2521466940747445184898128752362395045237568123542848,2341312180540010392155246969108659447471426,1038482426398829167844675,362235157135993127840170233060392803652,38803245692984348947674147368148181741641029,38803245692984348947674147368062417686666566,291119349317379750798204060474693229895,29856964820279730161315023095766344,1050918240397635589228058185174552110177609,1116254448688469282808046657394658097765706,3383871565838241983787541504275017600705768311069882131020237882891595,739735442049682998762747916811424434200383056732378681038108702391197867340,126764632968600558925,27423036036832064224478404014087504,26773998929514030035176186486005073,2967429076082324593615475382930757362556243,2923821084786264716932543426334345320832341,29856964820279730287415812662140247,38268557044595090140804542552350162938309947723924295656162708812525583817355589492793407141596569676223888812497964170388377501277535,1418091169582039409928548639903431852687848432649400615676255585,8533844848983805534306934115,1071090367073602241517492014355936117262675341152735106662452284363484207888028744507155387457612407732387063111014,39143768241303865569513528178804641899212277948355800319803537103335974324877886009803300610269347916773924139025726952342038572539244,4823762012607420020997308744469056183944425040009474543026314115410704077551714782667614397153525772443168257320843223681271438705,4823762012526721015512963955660641682562778126355532854216616612940914599493804982358058356669855058266479949594923497897240665462,323717188881915690887317239563909249432447185075340303133958812508115912924582823482883192764637827125085289196929823187084539916638592381,11403613522520160555161903910343042284714122087786133860630352340610257036116462525776356247791284513973031914910316898429238318458838401,4331966939410756416362270932292633468291,323717205519965445807765850229332512559633486441742016695037378484940749758106317980866376380576842118181456461126868789470200716838673797,319628721047598008170884612198873692481221403146396738571193391349312080101792309909115670021856597030801048341127730800324196219624725894,69610099754762219599950530903276433531925272357709537776034486303214873167903443043491907366328368533051910216507327618441,4333296491816156267204589899934207155601,313898260708782545712212296736509606110430076307,169926091707460606926758200353422967954069651623529548144183650837228593501656563728286754842803208853546834736293794778498309524,15808187023360058080985733436503374832287867657121292686722438168306705248156280406731595494820319470919061,1392044698161444143584140962977850999681843766941727631338398382203434240435851071091553552565718027908132751266244694487138702564763,4824311515542867532525619310922353373121470643547795213841670949273692137149470442849884160349056620353706431980582972596158569884,39516262470130110217364844399870869903390516180637255499112268089324541900680874739799323287829863271134813271577419345211865539124641,379773598976147394142776182491856501190552962942635550932684512910865505219263654254850917469085036362100983458363613748230462885,169926009045180370641772369231039551566273939010593701202892106962206124899190302419001413054228807287225408382837008962049645992,4823762012526721015512963955660641682562778126355532854216616612934331777231539669655653609082707779673933965459196290083862977963,11419370053895838861995490939502920824040463795,2967427747260402916223941404964564476468661,11010178381725551038460144660317675635588444486701069475254,27098557110554701905088856520334775,323717222155306524097842082574347827042358248298287729911954832798098360457513879508529109379952800399127620274281376349738648849642266042,39516338285316917589512413910418257833745672986679793431903413946022965300396922679588115139143307734214855419562293796039237933571522,323717188876499659274493554481052202652555047790216252333552258662589783575135570237830593004829702489926870047492659872264950418763783622,2967432401262328468137103725624361966476743,177965412741221769524149234325512206162736014551656022282761549989224630820350906304596765604448532460787701882583467064954537803679541166604019670487,4595499056217553402035344699501181275756345230925173367918541713629970330418711333174556224858439699307661202477740593795429408216,37525481566240153489905951707828114162546195464262728886680264547560990303282689633998402360846254555229943342521299810397866183204313,25122755442333011272207301509341176778735836194570710687518572424975562741267514248511662957712619522686113371434203693263937024215326170,4626639419739355642786172573916681021129541890325571763315383664428961764026480251742343412994623367230976681702603369135067995611,169926009045180370641772364748815903668071730894782462051830018875780545210372104560794145623314030372813440164940798780082593244,4716808445224209114191335674143403590486860875889375867186114715049295115946232957468989031021916412995971426841240229995853487581,1392034543267517291944003177295240953479738586099954058397152467658578284073465261713407412636059730439886224567365144700106821443038,368942857983487961097548002085047580474004380616948767435924827049089640735647929164851017445240741135158049040545631045773532639,308397479019809179544870179502482903839005359031747072161988757806347909706366078270046763824132474212996307338580822178297934525164002784,169927331187402088642881235194625529399769329882310106171469809553719733012515131812060177072572783319705923969816341697295130081,297767842768954025997260547760104414690,297767842154857184562405401256725061091,1457899354204980613429174609739056669433692956201584008238530079917096599206841416538454808498877289715055167210522932008854659695034626522236681160072688,356910374003030539140900587504727662065,29569711862884667114471905448147974003032333752080224496698120167146572703392789657057003401434403516368580097230398412674757623704209856312430101364839178580580448783335025560313241087]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 411824907571725739999597661302217295155371087576160763879097383112673921801246819635890168344646267284437156335489191029744790492031484821639890744980021055150709896037708242904107053691945213150776843149607212541616983097175437346036297179392803493904535687167214678180210068366975877157968344078181154619715415112825846334620716026012872789163046425887280433281363802766266177104153912314310789577245800218664425277043643553066332656223090537376289151225448684404838062128962975640496186186290410562903955817049601481827886490889945701840162921622470581088051371058051783500399128520916769642068347192929599088035590277142533487235897307764342115845260814352791226366880472771673089119950012756466830454700649518661674845737080198191773552417013101575856612111563441856016286933380451826761898736437018979278304571771963463585213254283267482068754987694797608706614435544968814603249112868566430728458772360964538909860597493737830483167425675324571992701968450369555775309608957061441318554981694737725966663995541661742743443987519012576744078610276053533959808662069794527599931230386060374786411696749821005946499741001038141320681245495807972614569570513252916875987122399513804670408344300770135855845322943139378128428163585853228478142025148247703025340145570788943461994517694530984882271661953395132919955693676525195880516344531780726878459791659220900780170031981356351707591938377406817552802762288659176094608532603081351678617729554564443816204108082043605308152644098761755375746958324294035153307488544044220215332068619746043542628663619075084569680042869874055057550835490731744414743937709195435854798497282524620552417422293164241321492369670645837875670119767176155435886813491256016971708650218029292259728335524793681468212504998581097869585472219246699633897565046328049567744158719872837608655755084562343331864563232819399576667937764024986935995915667409227679835479962036228369440357931389156215795587632140308857773470028311935838524157813448810452038392637591339898141855030270605862550192187876214876822247153253605205535433082672545521942449496928579873182331297666484766773138437272192654378471708539797941400930395196431289257655377975969440877238773076462603433558916406821508733196262398631459814569573658247456851457764989209662440434843373472599631215252324955628741011293383487905782841220602118421203034609948491582794934133783199589410654990616770989302740346910111095603368628238929480788038494293561418510364848265613557475075363279007136383196879645260532767457082790082450862047093886895385378152139194363652596122187731748447481000101485604268436066627036726231045218249785369238720513590069101155953462825511372257599091421843062124703834168309815282954755002471396254394146597171009521761130414639495669386607318568513497657808576951391196381375482117033440606753705084850432530320938903205106401922693581285736080027682777815456153765688008694613799032366308224195827306553791245971789279529165415070280778445980664418233894746499412817235542421734579324363001782156333413872130134947823759237657276542891417169769)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [4823762012526721015512963955660641682562778126355532854216616612934331776986334394613929388251572385089774591443836193286083682072,20562100337190252786401613280761105371059230320024806058110994751296605330266521656326377786557253267270942421376927275656670510846660944465075996,313496019321508057872473404955241229091611426513825133273687194484991886516928844182863893899167352361150794700876008953983611434589855526,38268557044347194152508199327743194697797658583988643900051103355293840519127687321079790386912123722308995580680117465878993741913904,313496035959558473909415984180907448795285404807076606472328922558963009750910506951791951144856552733567750010252710314187823337288343353,4671454717478842052489003350925053210493054722127307456129044267755439088142763886777517090400391788104287549302649816052119215931,4671454717529276620420388284316770381821238547797809522395240039490412903700198410645033519983002048910540241322882299879711940417,28272963882778205114637059206242097507114417593229452390200580731978227528,294727530661361976597118522104116678512309542732,2439314162932590055935668003170852045594446,290802512384164065991721669342482283170977914704,37641933693393227714007192828049118505460563298937276883982521976062390520608725495406065048765550935823943593893425117523772321144659,39516260439448906958955792264322816474564634575407961022343429990837493864746699654803142863935922672156035135767205370810891933687636,583219160560048635872893577750452120302422686947187991254319817873752972769893501340506567658513066462149622434917572809957206,36348613544293942338454814940208983,4605900739674205626337056997293180004501887384737233897221409887599668725922306003799382400604288652230631258,2439312173633945272344174482106995913531228,373681307167776463054835331013026516662291821648656772637971348512868372114487970714425504128197742519128798170849592586881048545,20148175614773959234721571531529912473949778906808828530381921335481062098548781941764882745438799248158960794683536235033249226023120127974809597,16414045447491911169546282164942523040770990079]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 399629252053537229334671893588303750363727818737839936625529410052042357981604845354062009898090944607518364499772211198763246165161007476827576747249709427022017548516030610441342210507070360221975391111696230675113154253056715639094315541651085739950324823727965533574302461840122780303337484886443773368307316884044367698290079729975765643560588143609413088416801684198432822152058095486068715169051478041261836623758763955770425330350698321686544956609231095870672640010574161217204235035291822372784963571687603732795869679486971214620041285323523200784428009668393815710079906792346000934979593737406332663672047742480999628715631063716645330191297738049542800707793020153727729408753217447459038760409071910634419900830285177967832278732594829590599878107655610895548414812457566087522960408097372095069060894808268474608853697540577106897939344997398898956750237182733387700802541726677094483659350259466411438749428348495406673266035243580354093680524351223446013401240371287363089862395492638447493667819157572191407350268820845981746247584561032355391372998402755058037849557568999809571518276428194041166599428580734699199290632533716783998707298594208520181018605689338587133922201828050432500187664503033496333619904460886660267028958296811452249746906370820193258170160325449051033254454389758378877346680098050851471815795359196814364248540913332456415725782610167234539036649866817651669040921134387651386744790719968771406168884113715913714011735845772404802834078678844086981183920215808893740382236084406598979673242114118566482470965509948030579377340785773432104704157505018029749805709227094617911715403570663572625800494984519917741787097715974215744880856924260908481541627306157033297508822376589968180679083585096152983335409622607050207896630286349476727050021288077521997917064182885268970009516599382265902395358505669068159392274440954651189079999249725895565086082645631072657794995024847993015032687159274973422212764410694437456215513027732989485898474069989080162579051032704001621643941041156270773105323265074871713532714277105365201941854455505719070010340157845440405062928788524709403170766620835186080240115782215084530620628352242676449011409110294702456176783775826225603915947515939838416647297694500780693912536339115046432210524911900764781232752016193376742709833380788389328155377006457084432808743866695457093609345194205787163178116582384330081427569233910764032857856566354870692936971479688173538095870787890383756530381979598947064472724832774320653867740355789635017682498648569519050200537315467574196711076662301551928768125151372311765763887798107021692188751340352802175176160006688472130712874757717016928350021278104619882324877984067337217291219534345364296048270774083385255962717470985152699582243757622777353840580073013921069452024318322989749539826688734703409217439575078360)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [11403657885235266488199657164969979614254155954813838679096946712263969059186112567685569413802851110388739286622818946476086023466098898,6344161390467211943753381561812050618012112602891194596867647465964725722843382881736464926852163091651838587032992218086734167869946891239732388052,24309206231140994810961018652428933074285666523,4473116772889371870673701614990202874364517773561423238509021783159338164329275294825182614087918561748427524846412080833861099836,4671454717398146743798787457498305736367960601054504150103131032979480983250868648589490803068215370814283242070277841927970857367,4717485366748079210862608051045708294866570022681978352256468704402960327755565242277533095084340303625047712598608726365153894819,774433763484767082977707710182135085206556714220116527937945247310147182853798272192907565612398706935735379626386292255306185556119390953513381,271182389694265044307278292403639558573,129097012338404530532195870853169353767742611067705719854129095460859392612561340800400650287195713382549397934,1392033866098117596297399212013340083627727653988863286053358577822602129159454118808440939569093017679712655359237314916095512125883,39017177861677151884358086171626221596935719737536878158211836968647415733801000163970676978325518081395873687781837227769420924953022,4671454717327538348694848550749901696508503245115801257330456952550517641470460315174967801652561005685529473241952364569341043136,313496019313384506305718099980813102443188437023093548387417454403494599634612787976687354715973635665223612064254030386891584251239702977,765278711016429850017210919098043644788095400022652405884078462433796297124600528833799103785721488181020172607431769705876695137527988328964546,93417811403372784425929067272710405857921801760577686265146296683813024497421298349613615592048401973076392507757695733642382253125372322243,765278711016429850017210919098043644788095400022652405884078462433794487431480943014481245633419748214897936293001295169013874151582176179757508,4763516015966881801304827817774646207911901497566147182117697369315507751810932073910032670185678558339555183874335152850595848645,765278711016429850017210919098043644788095400022652385512226304346769010263293468955270736436240627832260305416187372774044768545830167516389830,36659137365433644043271000165251713463329636929926856263761601535852699504718900294622107456579499059465837827298353745831359374533063,37897019305252342681089459208503287378806678032363088307753108811363349558528643467485758931264209258694993764790127889022948720353736,38141014238334974389964423883971693846725729131916620685625613085075132104347696143878768916579100449190774825180995542059805415940553,8153984328254087623691051466,45036969968687495251165527598272397502122724428892543604205117420977357979631526920574401709279860185604426945045431230505419,39022727264576685867668576890986827751652955475341432952037948637209915265996365274136395869830658602650767640333521881400432287392204,1392033866098117596297399212013340083627727653988863286053357583971124893680240390130799896714037280536730004637640637453311450128845,93417811403372784425929067272710405857921801760577686265146296683812361916285450701926386140582072851168655824732808644311617819141541568974,173989520115618166283440754762486907439514876659125614263973976415491301158135034868251123595987816174455096673608698265442820559,46359081906267992449069358214337939581779533794821106042774415011526169562104149612224780130159290755299609369095477947113936,2568159390231886632518439507134287346169011601511080608671441590812055812529942937277420175532805367331707211498472543932521864550457135964625,20742921026022994463106978665898370535847035756241778683180615457246460050376445530700182423267661229557962021008734198800850,2510022013817169529590040683686057125223527886221672012014284582359397720731151881556400470207372449723257439259952970578634466591759013093843,765278711016429850017210919098043644788095400022652385512226304398648390695488380184361926490666665147349941506078797805856139274597011665560020,93417811403372784425929067272710405857921801760577686265146296683812361916285446684262510432103097099339393830021590711974454443267823083989,205433471278756915186613864190857172776506497450976037853446412330063440468931455180002938002143798047351241688026666737555439764055441646038,172347006156218169319758004730501217490761669405032139972164924728718743220360404962537655338254426805325581822319725819267226786533247123434944700920,313496019321508718988967373515484185668099103440674892911250356582138172935488165186108631113975526984387066236841705059894209581236199929,1425322150605078216504634221098676130120306705944355541967008888708955668400785829158323143174823555992993227259135162150782842806779,21245665338858424720927346919720178945524979461091002716688193170849696565762323907615221856214579271012074451677455860125701001303916959554970108,2382254761330340874662458130380090299506248793563646,573443287300326699957303306938903586054567652735449969748753797228498290635941135576780531483830962201087]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 70532248273770945338615792221299235039127693114562488793778176224388306234020846838206434801512283547347946195904844833036397496162989145039002598178824781336971054310870528776774269112893470429652485531661836702893789708769057091736770663956481522154692392090800388425383495081216055380640058081073379187843632126343935044905165114274502492973137615615882501642105656541914253364368102251487546505665226542011828303317067021610011661876796554783341889599595152431993024065171948911877028128996060347666133517468464364120350800073316946144886286001220245315220960991026078916087276592868170432681988428578202319766964094657058426891740064814184447817357240496868867685510516004257549147426741953332002962129580234897911507467518892164860691972592149079531901700507732949912936576028722305867635478836950729977216783699879615916184269921742634863117022540373807028991861597222233214927417094836786148885254895655183357186181144936629601097488728402119059575977392717820488176100557162410525688743395460426914168272227462313605188642288028251563923134499949782286013370302100602349369961215290401460584133750914702624539161274920767443442014085976934332979023223338081467732220618534715223167918649092819822071735104605444778514522452509539113510581941827136754702769186195802410725218018056289276589460646988843805822704602491316471551711516922407503878091428963054685918470909697694023105512076448383509717552641691582563626179094566471871953093343093194763293601548585270980957418887519076082759988960786536567137585770439674026375296429144260231859950217907090276685129553069153930412170036439232908306341038397118225558986375146038949966524086907491048875902334450115874163525606463985384637419823211282351000441501566014479923041246674903122612752056505107643757319977411918402929105111955617408028339553109724658382402991563004637019234090408715294030965075742511484977469289837878937150914520615764403598228577741411775261529947522045195469876605374019655729307236237929716565155037983486897257140661738166473719631118298773823283958776324014981971899720853918760602271166572955621532905604876262763841990704103506764556405519488607465819398399051510982858803736628787861031638812665510095271505495375661545289000657741054219278262843964279832377681143181325457002071042265458699310034664309128739427648239854793266462620823830289290992499530994544519141293182502806208623250171971059892435549031023231953895982986369630584520541832769146422152871999780736941228837889892334799671983585585025204212381085184308001556450716932983110430676769211923741411408374019497848131456546815845267387556234647650537294747670285090156043450802769946980467031828185433676026042273373806872312980085371318906615845319430196759548336565185858738277836196070104440801417285223922665989012091489941774036484017256125834823207199253071290388767135762529009823670403577250425996758447335035554993772114019063023269293146847335754063292435789455439948151149543497523990226328057107240257921109145562751060717961966879472934920722604602495643537894013118121090846903027813220489842382090642656513174214410344)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2532094851809447566297238539870413812655401950885540438418242908463451657816486233386748074256405362275625840714946028314]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 283 s9 8704 (Replay.Compact.unpack 283 8704 328484157819773147734859238977182638916413528974058635779200529133065670041248663610890671624756039886953048543171788831306726238373298926245485176198680413255161352377536582077813003156335603816729572116445952626800105715514640519597546099669146746430846845395911129932371466172282865089523729656774061000604199772715654923578642436669089247982846183397502074032358338165892598946356156258624556543470360735317986158447877133352289784740327800867328062440257291517760883832345303925704491262828015873963747056123830510177401829404865184633920684378004891087328127124586649038137246579303130331764774392340017491552247581927690996314299254762074766056202716077286552003934702820466398150390399539911436727324354072103560666019570536697983087324256096910094894452504249732821474789986011231398192059637030798220322267092918430006039274708136671259454990337053366228420489983083685945930499942387205776639218257664955687756809924196919319169144015273700513152212134149750885796255001423716489269531671840382295268318117860371475971211344512283496293262999897648938755825476739311417847999324774920311108568592067935722090430924938116776138123808663783735041742266626828573919174216432244407115546094987147178358686604137037835394946053826600562672875460487528980577216099737687363266678686204018191937949837144132147659961607289491181120644660239752530518398507018638662540619110062319153100838677220570465809973815198559420716725246804537988356955627648320365196343455630914833414913488873268345717987481910902790674388261360794580334197055230909845194101505711660906817116783778560649245674338173268079445423842447712841699525584590158805683570807210485865400269211289412931437435584709658316)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503031305702545917048156569141169742484233571199073388924178814493262440 := by
  have h := step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))) 8986
  rw [show get s10 8986 = 3618503031305702545917048156569141169742484233571199073388924178814493262440 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503031305702545917048156569141169742484233571199073388924178814493262440)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b15 : f 15 = false)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b29 : f 29 = false)
    (b32 : f 32 = false)
    (b33 : f 33 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b67 : f 67 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b78 : f 78 = false)
    (b79 : f 79 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b96 : f 96 = true)
    (b102 : f 102 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503031305702545917048156569141169742484233571199073388924178814493262440 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503031305702545917048156569141169742484233571199073388924178814493262440 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=30 ∨ z.val=41 ∨ z.val=45 ∨ z.val=53 ∨ z.val=58 ∨ z.val=64 ∨ z.val=66 ∨ z.val=99 ∨ z.val=103 ∨ z.val=120 ∨ z.val=123 ∨ z.val=131 ∨ z.val=134 ∨ z.val=153 ∨ z.val=155 ∨ z.val=156 ∨ z.val=159 ∨ z.val=173 ∨ z.val=181 ∨ z.val=193 ∨ z.val=205 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b15,b20,b22,b26,b29,b32,b33,b49,b51,b60,b61,b65,b67,b76,b77,b78,b79,b86,b90,b96,b102,b112,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have b15 : plus l z d 15 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
  have b20 : plus l z d 20 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j16.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j14.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j17.mp (eq.mp a))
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
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j12.mp (eq.mp a))
  have b79 : plus l z d 79 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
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
  have b96 : plus l z d 96 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 96 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j15.mpr trivial)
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
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b15 b20 b22 b26 b29 b32 b33 b49 b51 b60 b61 b65 b67 b76 b77 b78 b79 b86 b90 b96 b102 b112 b113 b125
