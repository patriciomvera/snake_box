import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 22541129293829)) (.fork (leaf 53942691) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4407687) (leaf 103915996946589)) (leaf 47648522262))) (.fork (.fork (.fork (leaf 4227453) (leaf 70926889607261)) (.fork (leaf 57432909) (leaf 1074605100974805312646807699506))) (.fork (.fork (leaf 4506025) (leaf 136904835899561)) (leaf 443509318355)))) (.fork (.fork (.fork (.fork (leaf 671) (leaf 62129454243913)) (.fork (leaf 55974555) (leaf 851768033450251791294456725528))) (.fork (.fork (leaf 4440533) (leaf 123709622509721)) (leaf 54225993848))) (.fork (.fork (.fork (leaf 4276597) (leaf 96214716899371)) (.fork (leaf 38521659407) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 49108821) (leaf 139105067032699)) (leaf 464449839883))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩,(carry (missingC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 52232641470487)) (.fork (leaf 55024167) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 4424077) (leaf 118210990497927)) (leaf 51138609226))) (.fork (.fork (.fork (leaf 4260175) (leaf 85218258296859)) (.fork (leaf 58219437) (leaf 1168690358751333830316596461656))) (.fork (.fork (leaf 5014110) (leaf 138004481400955)) (leaf 457066963705)))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 67626341195803)) (.fork (leaf 56695539) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 4473241) (leaf 132506252353681)) (leaf 406997639919))) (.fork (.fork (.fork (leaf 4325697) (leaf 99517413531813)) (leaf 43354087511)) (.fork (.fork (leaf 50976825) (leaf 140204578889951)) (leaf 472369652513))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 11] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (missingC h 36 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(incC false 15 30 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 22 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 40133315338245)) (.fork (leaf 54663675) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 4407755) (leaf 109411004637315)) (leaf 49527799858))) (.fork (.fork (.fork (leaf 4243835) (leaf 72019286728707)) (.fork (leaf 57826173) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 4522493) (leaf 138001260044443)) (leaf 452368769771)))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 66527500754985)) (.fork (leaf 56335047) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 4456873) (leaf 128107668971721)) (leaf 396258910933))) (.fork (.fork (.fork (leaf 4301323) (leaf 97318524280879)) (leaf 42280214599)) (.fork (.fork (leaf 50223069) (leaf 140203907735727)) (leaf 467671458581))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel))⟩,(carry (missingC h 24 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩,(incC false 8 17 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 71, 23] (by decide)) (by decide +kernel))⟩,(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 57731273482311)) (.fork (leaf 55417431) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 4424177) (leaf 120409073868827)) (leaf 52615184480))) (.fork (.fork (.fork (leaf 4268551) (leaf 95119231787051)) (.fork (leaf 58384717) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 47797941) (leaf 138005152948451)) (leaf 460288582399)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 69826975162455)) (.fork (leaf 57056031) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4489647) (leaf 134702322327605)) (leaf 426730054437))) (.fork (.fork (.fork (leaf 4342103) (leaf 101716973625397)) (leaf 45636067449)) (.fork (.fork (leaf 52631811) (leaf 141304224768221)) (leaf 476665144109))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(incC false 28 57 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel))⟩,(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 35738221977645)) (.fork (leaf 54483429) (leaf 747749031476021552104815771662))) (.fork (.fork (leaf 4407731) (leaf 105015105904687)) (leaf 48588161060))) (.fork (.fork (.fork (leaf 4243757) (leaf 70927023824991)) (.fork (leaf 57629541) (leaf 1104319288916514748262704726078))) (.fork (.fork (leaf 4522423) (leaf 136905641205941)) (leaf 445254361817)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 65427854876743)) (.fork (leaf 56154801) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 4440573) (leaf 124802288115811)) (leaf 390084141765))) (.fork (.fork (.fork (leaf 4292929) (leaf 96218610196615)) (.fork (leaf 40266702889) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 49895349) (leaf 140200551833775)) (leaf 466060649233))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,(incC false 4 9 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 16 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 56630687899719)) (.fork (leaf 55220799) (leaf 831958574674898568059785117712))) (.fork (.fork (leaf 4424109) (leaf 119311441666201)) (leaf 51809779796))) (.fork (.fork (.fork (leaf 4260199) (leaf 89619258433539)) (.fork (leaf 58384693) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 5218508) (leaf 138004750229731)) (leaf 458677773053)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 69823350956079)) (.fork (leaf 56875785) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 4473337) (leaf 132507192074449)) (leaf 414514750211))) (.fork (.fork (.fork (leaf 4342025) (leaf 100617059360903)) (leaf 44562194537)) (.fork (.fork (leaf 51894441) (leaf 141303956250857)) (leaf 473980461859))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 18 37 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,(incC false 20 40 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩,(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 27 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 44535523156041)) (.fork (leaf 54843921) (leaf 817101480593356629586108497930))) (.fork (.fork (leaf 4407779) (leaf 113812943986823)) (leaf 50198970428))) (.fork (.fork (.fork (leaf 4260137) (leaf 78624276406403)) (.fork (leaf 58022805) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 4555249) (leaf 138003407790235)) (leaf 455456154355)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 66528440279095)) (.fork (leaf 56515293) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 4456951) (leaf 131403384971311)) (leaf 403910255337))) (.fork (.fork (.fork (leaf 4309329) (leaf 99513654485043)) (leaf 42817151055)) (.fork (.fork (leaf 50616333) (leaf 140204578660475)) (leaf 470758843163))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩,(carry (missingC h 29 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,(incC false 13 27 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 20 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 62127843418185)) (.fork (leaf 55794309) (leaf 846815668756404478286534066198))) (.fork (.fork (leaf 4440475) (leaf 123709085573265)) (leaf 53554823278))) (.fork (.fork (.fork (leaf 4276533) (leaf 96210421899303)) (.fork (leaf 58384765) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 48158433) (leaf 139104664461493)) (leaf 461899391749)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 70926621089857)) (.fork (leaf 57236277) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 4497955) (leaf 136903761928345)) (leaf 440421933773))) (.fork (.fork (.fork (leaf 4358465) (leaf 102815008776219)) (leaf 47111585806)) (.fork (.fork (leaf 53582199) (leaf 653673446877058986333161201670)) (leaf 478410187567))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 54 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel))⟩,⟨(endC h 61 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 20 41 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 6 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 35737953542185)) (.fork (leaf 54319569) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 4407711) (leaf 105015105675311)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 4235779) (leaf 70927023743041)) (.fork (leaf 57465681) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 4506057) (leaf 136905372803273)) (leaf 444985893593)))) (.fork (.fork (.fork (.fork (leaf 679) (leaf 65426780774423)) (.fork (leaf 56007327) (leaf 866625126424957557949212508190))) (.fork (.fork (leaf 4440547) (leaf 124801482793059)) (leaf 54628696190))) (.fork (.fork (.fork (leaf 4292897) (leaf 96216999387271)) (.fork (leaf 39058595863) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 49862577) (leaf 139105067229307)) (leaf 464718308107))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,(incC true 9 19 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 15, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 56628540203047)) (.fork (leaf 55056939) (leaf 827006209981051255601953849414))) (.fork (.fork (leaf 4424089) (leaf 119311039013061)) (leaf 51407077454))) (.fork (.fork (.fork (leaf 4260185) (leaf 87421443301511)) (.fork (leaf 58384681) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 5021748) (leaf 138004481728683)) (leaf 457335431929)))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 68727329169461)) (.fork (leaf 56728311) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 4473289) (leaf 132506789388489)) (leaf 407266108143))) (.fork (.fork (.fork (leaf 4325757) (leaf 99517816021045)) (leaf 43756789853)) (.fork (.fork (leaf 51337317) (leaf 141303956119769)) (leaf 473711993635))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(incC false 15 30 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel))⟩,(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 24 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 44532435656713)) (.fork (leaf 54696447) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 4407767) (leaf 109412615250051)) (leaf 49930502200))) (.fork (.fork (.fork (leaf 4260105) (leaf 72022507954179)) (.fork (leaf 57990033) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 4538769) (leaf 138001394393243)) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 66528037642343)) (.fork (leaf 56367819) (leaf 921101138278652443468940214356))) (.fork (.fork (leaf 4456929) (leaf 129207986053219)) (leaf 400822870753))) (.fork (.fork (.fork (leaf 4309323) (leaf 97318524526761)) (leaf 42548682827)) (.fork (.fork (leaf 50403315) (leaf 140204577906811)) (leaf 470490374939))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩,(carry (missingC h 27 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,(incC false 11 23 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 19 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 61029808365639)) (.fork (leaf 55450203) (leaf 841863304062557165278745624596))) (.fork (.fork (leaf 4432411) (leaf 122610110881991)) (leaf 53286355050))) (.fork (.fork (.fork (leaf 4276521) (leaf 96210421866511)) (.fork (leaf 58384743) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 47978187) (leaf 139100905971885)) (leaf 461630923525)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 70922862534689)) (.fork (leaf 57088803) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 4489711) (leaf 134705544077493)) (leaf 437334549187))) (.fork (.fork (.fork (leaf 4358453) (leaf 101717107974297)) (leaf 46843117578)) (.fork (.fork (leaf 53188935) (leaf 141304358969569)) (leaf 476933612333))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,⟨(endC h 50 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 35738356228129)) (.fork (leaf 54516201) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 4407743) (leaf 107211444477955)) (leaf 48856629288))) (.fork (.fork (.fork (leaf 4243787) (leaf 70927023825015)) (.fork (leaf 57662313) (leaf 1124119076801887445821395845190))) (.fork (.fork (leaf 4522465) (leaf 137997233119323)) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 65428391780451)) (.fork (leaf 56187573) (leaf 911196408632676376074215096368))) (.fork (.fork (leaf 4456857) (leaf 125908377215173)) (leaf 391694951111))) (.fork (.fork (.fork (leaf 4292945) (leaf 97318390046765)) (.fork (leaf 41743278143) (leaf 2431034422976244434814670925645829369170640906))) (.fork (.fork (leaf 50059209) (leaf 140202833862863)) (leaf 466329117457))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(incC false 5 10 3 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 56631493189671)) (.fork (leaf 55253571) (leaf 831958574674898568059919368208))) (.fork (.fork (leaf 4424161) (leaf 120407060602907)) (leaf 52212482138))) (.fork (.fork (.fork (leaf 4260217) (leaf 95118293082253)) (.fork (leaf 58384705) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 47415999) (leaf 138005018534011)) (leaf 460020114175)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 69826438291503)) (.fork (leaf 56908557) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 4489627) (leaf 133606435217507)) (leaf 423642669853))) (.fork (.fork (.fork (leaf 4342093) (leaf 101716972740661)) (leaf 45099130993)) (.fork (.fork (leaf 52271319) (leaf 141304224751841)) (leaf 475322802985))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,⟨(endC h 31 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC false 3 6 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 19 38 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(incC false 26 53 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩,(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 48934106603603)) (.fork (leaf 54876693) (leaf 822053845287149898848545570828))) (.fork (.fork (leaf 4407799) (leaf 117110136316053)) (leaf 50601672770))) (.fork (.fork (.fork (leaf 4260161) (leaf 83022725570691)) (.fork (leaf 58186665) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 4563499) (leaf 138003542139035)) (leaf 455724622579)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 67626072694811)) (.fork (leaf 56548065) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 4465183) (leaf 132505178546321)) (leaf 405521064685))) (.fork (.fork (.fork (leaf 4325659) (leaf 99516339658901)) (leaf 43085619283)) (.fork (.fork (leaf 50796579) (leaf 140204578824415)) (leaf 472101184289))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,(incC false 14 29 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 21 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(incC true 27 55 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 62129454063689)) (.fork (leaf 55827081) (leaf 846815668756404478836625522710))) (.fork (.fork (leaf 4440501) (leaf 123709622395033)) (leaf 53823291506))) (.fork (.fork (.fork (leaf 4276563) (leaf 96214716899343)) (.fork (leaf 58399683) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 48551697) (leaf 139105066262651)) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 70926889525313)) (.fork (leaf 57269049) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4505997) (leaf 136903762043033)) (leaf 442032743119))) (.fork (.fork (.fork (leaf 4358529) (leaf 103915460059181)) (leaf 47380054034)) (.fork (.fork (leaf 53762445) (leaf 688339998553290462583100424198)) (leaf 11545476112387))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 9 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 35736342732817)) (.fork (leaf 54303183) (leaf 713101823203087120943374598160))) (.fork (.fork (leaf 4407707) (leaf 103916265447477)) (leaf 48051224604))) (.fork (.fork (.fork (leaf 4227457) (leaf 70926889607285)) (.fork (leaf 57449295) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 4506029) (leaf 136904835899593)) (leaf 443643552467)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 62129856897071)) (.fork (leaf 55990941) (leaf 851768033450251791294590943256))) (.fork (.fork (leaf 4440541) (leaf 123710025097375)) (leaf 54494462076))) (.fork (.fork (.fork (leaf 4292891) (leaf 96214717030447)) (.fork (leaf 38655893521) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 49485699) (leaf 139105067163771)) (leaf 464584073995))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 13 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 56628003282983)) (.fork (leaf 55040553) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 4424081) (leaf 118211393151111)) (leaf 51272843340))) (.fork (.fork (.fork (leaf 4260177) (leaf 86322064891931)) (.fork (leaf 58383297) (leaf 1178586625400023222798062420060))) (.fork (.fork (leaf 5014111) (leaf 138004481663099)) (leaf 457201197817)))) (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 68725718556749)) (.fork (leaf 56711925) (leaf 980510172086854270676569718796))) (.fork (.fork (leaf 4473257) (leaf 132506252353737)) (leaf 407131874031))) (.fork (.fork (.fork (leaf 4325755) (leaf 99517815234611)) (leaf 43488321625)) (.fork (.fork (leaf 51157071) (leaf 140204713140347)) (leaf 473577759523))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(incC false 15 30 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(incC true 28 56 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 40134925950981)) (.fork (leaf 54680061) (leaf 767577834835439091427274276902))) (.fork (.fork (leaf 4407759) (leaf 109411541508227)) (leaf 49796268086))) (.fork (.fork (.fork (leaf 4243837) (leaf 72020360470531)) (.fork (leaf 57842559) (leaf 1134023806189555049689116655690))) (.fork (.fork (leaf 4530727) (leaf 138001260109979)) (leaf 452503003883)))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 66527500755017)) (.fork (leaf 56351433) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 4456905) (leaf 128108474425541)) (leaf 397735486167))) (.fork (.fork (.fork (leaf 4309293) (leaf 97318524526737)) (leaf 42414448713)) (.fork (.fork (leaf 50255841) (leaf 140204444672183)) (leaf 467805692693))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(incC false 9 18 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 18 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 61029808201775)) (.fork (leaf 55433817) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 4424185) (leaf 121506572230797)) (leaf 52883652708))) (.fork (.fork (.fork (leaf 4276489) (leaf 95119232573485)) (.fork (leaf 58384725) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 47814327) (leaf 138005287166179)) (leaf 461496689413)))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 69827109511271)) (.fork (leaf 57072417) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 4489697) (leaf 134702859460661)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 4358445) (leaf 101716973658265)) (leaf 46173003905)) (.fork (.fork (leaf 53002939) (leaf 141304358904033)) (leaf 476799378221))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 5 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 35738356211759)) (.fork (leaf 54499815) (leaf 757673105447744466510940487698))) (.fork (.fork (leaf 4407735) (leaf 105015642808479)) (leaf 48722395174))) (.fork (.fork (.fork (leaf 4243765) (leaf 70927023825007)) (.fork (leaf 57645927) (leaf 1119161876109595754168954421316))) (.fork (.fork (leaf 4522457) (leaf 137997098901595)) (leaf 450892194535)))) (.fork (.fork (.fork (.fork (leaf 6425) (leaf 65427989127267)) (.fork (leaf 56171187) (leaf 891386950410734484999132217384))) (.fork (.fork (leaf 4456839) (leaf 125906229502117)) (leaf 390218375877))) (.fork (.fork (.fork (leaf 4292941) (leaf 96218744217647)) (.fork (leaf 41206341687) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 50042823) (leaf 140202833862815)) (leaf 466194883345))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩,(carry (missingC h 18 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 13 26 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(limitC h false),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(incC false 4 9 3 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 17 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 56630687948871)) (.fork (leaf 55237185) (leaf 831958574674898568059919335440))) (.fork (.fork (leaf 4424137) (leaf 120406925860891)) (leaf 51944013910))) (.fork (.fork (.fork (leaf 4260209) (leaf 92919001325703)) (.fork (leaf 58384695) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 47235773) (leaf 138005018271867)) (leaf 458812007165)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 69825364418639)) (.fork (leaf 56892171) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 4489617) (leaf 133606032564323)) (leaf 419078710031))) (.fork (.fork (.fork (leaf 4342049) (leaf 100617059377319)) (leaf 44964896879)) (.fork (.fork (leaf 52091073) (leaf 141304224686305)) (leaf 475188568873))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,⟨(endC h 26 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC false 2 5 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(incC false 23 46 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩,(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 28 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 44535523156043)) (.fork (leaf 54860307) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 4407791) (leaf 114912858284177)) (leaf 50333204542))) (.fork (.fork (.fork (leaf 4260151) (leaf 80823165411331)) (.fork (leaf 58039191) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 4555257) (leaf 138003407855771)) (leaf 455590388467)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 67626072629275)) (.fork (leaf 56531679) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4456953) (leaf 132503030849709)) (leaf 404044489449))) (.fork (.fork (.fork (leaf 4309361) (leaf 99513654517813)) (leaf 42951385169)) (.fork (.fork (leaf 50780193) (leaf 140204578791547)) (leaf 470893077275))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩,(incC false 13 27 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 62127843434573)) (.fork (leaf 55810695) (leaf 846815668756404478836625424406))) (.fork (.fork (leaf 4440493) (leaf 123709085573321)) (leaf 53689057392))) (.fork (.fork (.fork (leaf 4276553) (leaf 96211495673899)) (.fork (leaf 58384767) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 48174819) (leaf 139104933028021)) (leaf 462973264647)))) (.fork (.fork (.fork (.fork (leaf 4227409) (leaf 70926621139033)) (.fork (leaf 57252663) (leaf 1049843277800734667185996234792))) (.fork (.fork (leaf 4505991) (leaf 136903762026649)) (leaf 441898509007))) (.fork (.fork (.fork (leaf 4358505) (leaf 103915459813421)) (leaf 47245819920)) (.fork (.fork (leaf 53746059) (leaf 668530540958528860065840054278)) (leaf 7147429601283))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel))⟩,⟨(endC h 62 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(incC true 21 42 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 35737953558581)) (.fork (leaf 54335955) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 4407727) (leaf 105015105871919)) (leaf 48453926946))) (.fork (.fork (.fork (leaf 4243739) (leaf 70927023808577)) (.fork (leaf 57613155) (leaf 1084509830362490931463398277174))) (.fork (.fork (leaf 4522393) (leaf 136905372803301)) (leaf 445120127705)))) (.fork (.fork (.fork (.fork (leaf 681) (leaf 65427854778423)) (.fork (leaf 56138415) (leaf 866625127531766708720460546078))) (.fork (.fork (leaf 4440549) (leaf 124801751244899)) (leaf 388607566527))) (.fork (.fork (.fork (leaf 4292909) (leaf 96217938911367)) (.fork (leaf 39729766433) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 49878963) (leaf 140200551768223)) (leaf 464852542219))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,(incC true 9 19 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,(incC false 3 6 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 16 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 56630151028807)) (.fork (leaf 55073325) (leaf 831958574084535202057401466896))) (.fork (.fork (leaf 4424105) (leaf 119311307448473)) (leaf 51675545682))) (.fork (.fork (.fork (leaf 4260191) (leaf 87421711769627)) (.fork (leaf 58384685) (leaf 1183547452574598831010953281630))) (.fork (.fork (leaf 5021876) (leaf 138004481728715)) (leaf 458543538941)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 68727597867061)) (.fork (leaf 56744697) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 4473315) (leaf 132507191861423)) (leaf 411695833851))) (.fork (.fork (.fork (leaf 4334095) (leaf 100615582834823)) (leaf 43891023967)) (.fork (.fork (leaf 51517563) (leaf 141303956250849)) (leaf 473846227747))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩,(incC true 18 37 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,(incC false 18 36 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 44535120453641)) (.fork (leaf 54712833) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 4407775) (leaf 113811198697607)) (leaf 50064736314))) (.fork (.fork (.fork (leaf 4260129) (leaf 76425118900227)) (.fork (leaf 58006419) (leaf 1143928535060736335292688089166))) (.fork (.fork (leaf 4538777) (leaf 138001528610971)) (leaf 452771472107)))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 66528305913909)) (.fork (leaf 56498907) (leaf 931005867408065628105368862776))) (.fork (.fork (leaf 4456945) (leaf 131403384741935)) (leaf 402433680099))) (.fork (.fork (.fork (leaf 4309325) (leaf 99509627953203)) (leaf 42686259806)) (.fork (.fork (leaf 50436087) (leaf 140204578398331)) (leaf 470624609051))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 4] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel))⟩,(incC false 12 24 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC false 19 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 61029942616163)) (.fork (leaf 55777923) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 4440461) (leaf 123709085524113)) (leaf 53420589164))) (.fork (.fork (.fork (leaf 4276531) (leaf 96210421899279)) (.fork (leaf 58384753) (leaf 1223161534459014884902752075886))) (.fork (.fork (leaf 47994573) (leaf 139103322218653)) (leaf 461765157637)))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 70922862583841)) (.fork (leaf 57105189) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 4489713) (leaf 136901614280857)) (leaf 437468783299))) (.fork (.fork (.fork (leaf 4358455) (leaf 102814874558491)) (leaf 46977351692)) (.fork (.fork (leaf 53565813) (leaf 141304358969585)) (leaf 478275953455))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 53 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 37933755179011)) (.fork (leaf 54532587) (leaf 767577832769376733023948816406))) (.fork (.fork (leaf 4407751) (leaf 109410601984131)) (leaf 49393565744))) (.fork (.fork (.fork (leaf 4243789) (leaf 72018749857795)) (.fork (leaf 57809787) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 4522489) (leaf 137997233135739)) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 66524816023605)) (.fork (leaf 56318661) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 4456863) (leaf 127008827564131)) (leaf 396124676821))) (.fork (.fork (.fork (leaf 4292977) (leaf 97318390276241)) (leaf 41877512257)) (.fork (.fork (leaf 50075595) (leaf 140203773255855)) (leaf 467537224469))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (missingC h 23 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(incC false 8 17 3 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 17 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 57729796874249)) (.fork (leaf 55401045) (leaf 836910939368709852820780105746))) (.fork (.fork (leaf 4424165) (leaf 120407194820635)) (leaf 52480950366))) (.fork (.fork (.fork (leaf 4260225) (leaf 95118829920301)) (.fork (leaf 58384713) (leaf 1188499817268455153417153937504))) (.fork (.fork (leaf 47617695) (leaf 138005018599603)) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 69826975162423)) (.fork (leaf 56924943) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 4489631) (leaf 134702322065461)) (leaf 425253479199))) (.fork (.fork (.fork (leaf 4342101) (leaf 101716973494325)) (leaf 45501833335)) (.fork (.fork (leaf 52451565) (leaf 141304224751857)) (leaf 475457037097))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 4 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(incC false 27 54 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 51129505521691)) (.fork (leaf 54893079) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 4407803) (leaf 118207768879239)) (leaf 51004375112))) (.fork (.fork (.fork (leaf 4260169) (leaf 84122371432583)) (.fork (leaf 58203051) (leaf 1163737994057491022557568221270))) (.fork (.fork (leaf 4972718) (leaf 138003676356763)) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 67626206978075)) (.fork (leaf 56564451) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 4473223) (leaf 132505178595473)) (leaf 405655298797))) (.fork (.fork (.fork (leaf 4325665) (leaf 99516876496949)) (leaf 43219853397)) (.fork (.fork (leaf 50960439) (leaf 140204578857083)) (leaf 472235418401))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,(incC false 14 29 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel))⟩,(carry (bothC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 62129454243881)) (.fork (leaf 55958169) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 4440517) (leaf 123709622493337)) (leaf 53957525620))) (.fork (.fork (.fork (leaf 4276565) (leaf 96214716899367)) (.fork (leaf 38118957065) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 48731943) (leaf 139105066770555)) (leaf 463241732871)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 70926889590849)) (.fork (leaf 57285435) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 4506001) (leaf 136904298930329)) (leaf 443375084243))) (.fork (.fork (.fork (leaf 4366867) (leaf 103915996749877)) (leaf 47514288148)) (.fork (.fork (leaf 53926305) (leaf 688339999733882083300511727622)) (leaf 18143082831881))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 57 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 9 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 22541129293829)) (.fork (leaf 53942691) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4407687) (leaf 103915996946589)) (leaf 47648522262))) (.fork (.fork (.fork (leaf 4227453) (leaf 70926889607261)) (.fork (leaf 57432909) (leaf 1074605100974805312646807699506))) (.fork (.fork (leaf 4506025) (leaf 136904835899561)) (leaf 443509318355)))) (.fork (.fork (.fork (.fork (leaf 671) (leaf 62129454243913)) (.fork (leaf 55974555) (leaf 851768033450251791294456725528))) (.fork (.fork (leaf 4440533) (leaf 123709622509721)) (leaf 54225993848))) (.fork (.fork (.fork (leaf 4276597) (leaf 96214716899371)) (.fork (leaf 38521659407) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 49108821) (leaf 139105067032699)) (leaf 464449839883))))) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 52232641470487)) (.fork (leaf 55024167) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 4424077) (leaf 118210990497927)) (leaf 51138609226))) (.fork (.fork (.fork (leaf 4260175) (leaf 85218258296859)) (.fork (leaf 58219437) (leaf 1168690358751333830316596461656))) (.fork (.fork (leaf 5014110) (leaf 138004481400955)) (leaf 457066963705)))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 67626341195803)) (.fork (leaf 56695539) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 4473241) (leaf 132506252353681)) (leaf 406997639919))) (.fork (.fork (.fork (leaf 4325697) (leaf 99517413531813)) (leaf 43354087511)) (.fork (.fork (leaf 50976825) (leaf 140204578889951)) (leaf 472369652513)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 40133315338245)) (.fork (leaf 54663675) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 4407755) (leaf 109411004637315)) (leaf 49527799858))) (.fork (.fork (.fork (leaf 4243835) (leaf 72019286728707)) (.fork (leaf 57826173) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 4522493) (leaf 138001260044443)) (leaf 452368769771)))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 66527500754985)) (.fork (leaf 56335047) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 4456873) (leaf 128107668971721)) (leaf 396258910933))) (.fork (.fork (.fork (leaf 4301323) (leaf 97318524280879)) (leaf 42280214599)) (.fork (.fork (leaf 50223069) (leaf 140203907735727)) (leaf 467671458581))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 57731273482311)) (.fork (leaf 55417431) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 4424177) (leaf 120409073868827)) (leaf 52615184480))) (.fork (.fork (.fork (leaf 4268551) (leaf 95119231787051)) (.fork (leaf 58384717) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 47797941) (leaf 138005152948451)) (leaf 460288582399)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 69826975162455)) (.fork (leaf 57056031) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4489647) (leaf 134702322327605)) (leaf 426730054437))) (.fork (.fork (.fork (leaf 4342103) (leaf 101716973625397)) (leaf 45636067449)) (.fork (.fork (leaf 52631811) (leaf 141304224768221)) (leaf 476665144109))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 35738221977645)) (.fork (leaf 54483429) (leaf 747749031476021552104815771662))) (.fork (.fork (leaf 4407731) (leaf 105015105904687)) (leaf 48588161060))) (.fork (.fork (.fork (leaf 4243757) (leaf 70927023824991)) (.fork (leaf 57629541) (leaf 1104319288916514748262704726078))) (.fork (.fork (leaf 4522423) (leaf 136905641205941)) (leaf 445254361817)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 65427854876743)) (.fork (leaf 56154801) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 4440573) (leaf 124802288115811)) (leaf 390084141765))) (.fork (.fork (.fork (leaf 4292929) (leaf 96218610196615)) (.fork (leaf 40266702889) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 49895349) (leaf 140200551833775)) (leaf 466060649233))))) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 56630687899719)) (.fork (leaf 55220799) (leaf 831958574674898568059785117712))) (.fork (.fork (leaf 4424109) (leaf 119311441666201)) (leaf 51809779796))) (.fork (.fork (.fork (leaf 4260199) (leaf 89619258433539)) (.fork (leaf 58384693) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 5218508) (leaf 138004750229731)) (leaf 458677773053)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 69823350956079)) (.fork (leaf 56875785) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 4473337) (leaf 132507192074449)) (leaf 414514750211))) (.fork (.fork (.fork (leaf 4342025) (leaf 100617059360903)) (leaf 44562194537)) (.fork (.fork (leaf 51894441) (leaf 141303956250857)) (leaf 473980461859)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 44535523156041)) (.fork (leaf 54843921) (leaf 817101480593356629586108497930))) (.fork (.fork (leaf 4407779) (leaf 113812943986823)) (leaf 50198970428))) (.fork (.fork (.fork (leaf 4260137) (leaf 78624276406403)) (.fork (leaf 58022805) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 4555249) (leaf 138003407790235)) (leaf 455456154355)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 66528440279095)) (.fork (leaf 56515293) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 4456951) (leaf 131403384971311)) (leaf 403910255337))) (.fork (.fork (.fork (leaf 4309329) (leaf 99513654485043)) (leaf 42817151055)) (.fork (.fork (leaf 50616333) (leaf 140204578660475)) (leaf 470758843163))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 62127843418185)) (.fork (leaf 55794309) (leaf 846815668756404478286534066198))) (.fork (.fork (leaf 4440475) (leaf 123709085573265)) (leaf 53554823278))) (.fork (.fork (.fork (leaf 4276533) (leaf 96210421899303)) (.fork (leaf 58384765) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 48158433) (leaf 139104664461493)) (leaf 461899391749)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 70926621089857)) (.fork (leaf 57236277) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 4497955) (leaf 136903761928345)) (leaf 440421933773))) (.fork (.fork (.fork (leaf 4358465) (leaf 102815008776219)) (leaf 47111585806)) (.fork (.fork (leaf 53582199) (leaf 653673446877058986333161201670)) (leaf 478410187567)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 35737953542185)) (.fork (leaf 54319569) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 4407711) (leaf 105015105675311)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 4235779) (leaf 70927023743041)) (.fork (leaf 57465681) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 4506057) (leaf 136905372803273)) (leaf 444985893593)))) (.fork (.fork (.fork (.fork (leaf 679) (leaf 65426780774423)) (.fork (leaf 56007327) (leaf 866625126424957557949212508190))) (.fork (.fork (leaf 4440547) (leaf 124801482793059)) (leaf 54628696190))) (.fork (.fork (.fork (leaf 4292897) (leaf 96216999387271)) (.fork (leaf 39058595863) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 49862577) (leaf 139105067229307)) (leaf 464718308107))))) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 56628540203047)) (.fork (leaf 55056939) (leaf 827006209981051255601953849414))) (.fork (.fork (leaf 4424089) (leaf 119311039013061)) (leaf 51407077454))) (.fork (.fork (.fork (leaf 4260185) (leaf 87421443301511)) (.fork (leaf 58384681) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 5021748) (leaf 138004481728683)) (leaf 457335431929)))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 68727329169461)) (.fork (leaf 56728311) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 4473289) (leaf 132506789388489)) (leaf 407266108143))) (.fork (.fork (.fork (leaf 4325757) (leaf 99517816021045)) (leaf 43756789853)) (.fork (.fork (leaf 51337317) (leaf 141303956119769)) (leaf 473711993635)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 44532435656713)) (.fork (leaf 54696447) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 4407767) (leaf 109412615250051)) (leaf 49930502200))) (.fork (.fork (.fork (leaf 4260105) (leaf 72022507954179)) (.fork (leaf 57990033) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 4538769) (leaf 138001394393243)) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 66528037642343)) (.fork (leaf 56367819) (leaf 921101138278652443468940214356))) (.fork (.fork (leaf 4456929) (leaf 129207986053219)) (leaf 400822870753))) (.fork (.fork (.fork (leaf 4309323) (leaf 97318524526761)) (leaf 42548682827)) (.fork (.fork (leaf 50403315) (leaf 140204577906811)) (leaf 470490374939))))) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 61029808365639)) (.fork (leaf 55450203) (leaf 841863304062557165278745624596))) (.fork (.fork (leaf 4432411) (leaf 122610110881991)) (leaf 53286355050))) (.fork (.fork (.fork (leaf 4276521) (leaf 96210421866511)) (.fork (leaf 58384743) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 47978187) (leaf 139100905971885)) (leaf 461630923525)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 70922862534689)) (.fork (leaf 57088803) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 4489711) (leaf 134705544077493)) (leaf 437334549187))) (.fork (.fork (.fork (leaf 4358453) (leaf 101717107974297)) (leaf 46843117578)) (.fork (.fork (leaf 53188935) (leaf 141304358969569)) (leaf 476933612333))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 35738356228129)) (.fork (leaf 54516201) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 4407743) (leaf 107211444477955)) (leaf 48856629288))) (.fork (.fork (.fork (leaf 4243787) (leaf 70927023825015)) (.fork (leaf 57662313) (leaf 1124119076801887445821395845190))) (.fork (.fork (leaf 4522465) (leaf 137997233119323)) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 65428391780451)) (.fork (leaf 56187573) (leaf 911196408632676376074215096368))) (.fork (.fork (leaf 4456857) (leaf 125908377215173)) (leaf 391694951111))) (.fork (.fork (.fork (leaf 4292945) (leaf 97318390046765)) (.fork (leaf 41743278143) (leaf 2431034422976244434814670925645829369170640906))) (.fork (.fork (leaf 50059209) (leaf 140202833862863)) (leaf 466329117457))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 56631493189671)) (.fork (leaf 55253571) (leaf 831958574674898568059919368208))) (.fork (.fork (leaf 4424161) (leaf 120407060602907)) (leaf 52212482138))) (.fork (.fork (.fork (leaf 4260217) (leaf 95118293082253)) (.fork (leaf 58384705) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 47415999) (leaf 138005018534011)) (leaf 460020114175)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 69826438291503)) (.fork (leaf 56908557) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 4489627) (leaf 133606435217507)) (leaf 423642669853))) (.fork (.fork (.fork (leaf 4342093) (leaf 101716972740661)) (leaf 45099130993)) (.fork (.fork (leaf 52271319) (leaf 141304224751841)) (leaf 475322802985)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 48934106603603)) (.fork (leaf 54876693) (leaf 822053845287149898848545570828))) (.fork (.fork (leaf 4407799) (leaf 117110136316053)) (leaf 50601672770))) (.fork (.fork (.fork (leaf 4260161) (leaf 83022725570691)) (.fork (leaf 58186665) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 4563499) (leaf 138003542139035)) (leaf 455724622579)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 67626072694811)) (.fork (leaf 56548065) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 4465183) (leaf 132505178546321)) (leaf 405521064685))) (.fork (.fork (.fork (leaf 4325659) (leaf 99516339658901)) (leaf 43085619283)) (.fork (.fork (leaf 50796579) (leaf 140204578824415)) (leaf 472101184289))))) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 62129454063689)) (.fork (leaf 55827081) (leaf 846815668756404478836625522710))) (.fork (.fork (leaf 4440501) (leaf 123709622395033)) (leaf 53823291506))) (.fork (.fork (.fork (leaf 4276563) (leaf 96214716899343)) (.fork (leaf 58399683) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 48551697) (leaf 139105066262651)) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 70926889525313)) (.fork (leaf 57269049) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4505997) (leaf 136903762043033)) (leaf 442032743119))) (.fork (.fork (.fork (leaf 4358529) (leaf 103915460059181)) (leaf 47380054034)) (.fork (.fork (leaf 53762445) (leaf 688339998553290462583100424198)) (leaf 11545476112387))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 35736342732817)) (.fork (leaf 54303183) (leaf 713101823203087120943374598160))) (.fork (.fork (leaf 4407707) (leaf 103916265447477)) (leaf 48051224604))) (.fork (.fork (.fork (leaf 4227457) (leaf 70926889607285)) (.fork (leaf 57449295) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 4506029) (leaf 136904835899593)) (leaf 443643552467)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 62129856897071)) (.fork (leaf 55990941) (leaf 851768033450251791294590943256))) (.fork (.fork (leaf 4440541) (leaf 123710025097375)) (leaf 54494462076))) (.fork (.fork (.fork (leaf 4292891) (leaf 96214717030447)) (.fork (leaf 38655893521) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 49485699) (leaf 139105067163771)) (leaf 464584073995))))) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 56628003282983)) (.fork (leaf 55040553) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 4424081) (leaf 118211393151111)) (leaf 51272843340))) (.fork (.fork (.fork (leaf 4260177) (leaf 86322064891931)) (.fork (leaf 58383297) (leaf 1178586625400023222798062420060))) (.fork (.fork (leaf 5014111) (leaf 138004481663099)) (leaf 457201197817)))) (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 68725718556749)) (.fork (leaf 56711925) (leaf 980510172086854270676569718796))) (.fork (.fork (leaf 4473257) (leaf 132506252353737)) (leaf 407131874031))) (.fork (.fork (.fork (leaf 4325755) (leaf 99517815234611)) (leaf 43488321625)) (.fork (.fork (leaf 51157071) (leaf 140204713140347)) (leaf 473577759523)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 40134925950981)) (.fork (leaf 54680061) (leaf 767577834835439091427274276902))) (.fork (.fork (leaf 4407759) (leaf 109411541508227)) (leaf 49796268086))) (.fork (.fork (.fork (leaf 4243837) (leaf 72020360470531)) (.fork (leaf 57842559) (leaf 1134023806189555049689116655690))) (.fork (.fork (leaf 4530727) (leaf 138001260109979)) (leaf 452503003883)))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 66527500755017)) (.fork (leaf 56351433) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 4456905) (leaf 128108474425541)) (leaf 397735486167))) (.fork (.fork (.fork (leaf 4309293) (leaf 97318524526737)) (leaf 42414448713)) (.fork (.fork (leaf 50255841) (leaf 140204444672183)) (leaf 467805692693))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 61029808201775)) (.fork (leaf 55433817) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 4424185) (leaf 121506572230797)) (leaf 52883652708))) (.fork (.fork (.fork (leaf 4276489) (leaf 95119232573485)) (.fork (leaf 58384725) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 47814327) (leaf 138005287166179)) (leaf 461496689413)))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 69827109511271)) (.fork (leaf 57072417) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 4489697) (leaf 134702859460661)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 4358445) (leaf 101716973658265)) (leaf 46173003905)) (.fork (.fork (leaf 53002939) (leaf 141304358904033)) (leaf 476799378221))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 35738356211759)) (.fork (leaf 54499815) (leaf 757673105447744466510940487698))) (.fork (.fork (leaf 4407735) (leaf 105015642808479)) (leaf 48722395174))) (.fork (.fork (.fork (leaf 4243765) (leaf 70927023825007)) (.fork (leaf 57645927) (leaf 1119161876109595754168954421316))) (.fork (.fork (leaf 4522457) (leaf 137997098901595)) (leaf 450892194535)))) (.fork (.fork (.fork (.fork (leaf 6425) (leaf 65427989127267)) (.fork (leaf 56171187) (leaf 891386950410734484999132217384))) (.fork (.fork (leaf 4456839) (leaf 125906229502117)) (leaf 390218375877))) (.fork (.fork (.fork (leaf 4292941) (leaf 96218744217647)) (.fork (leaf 41206341687) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 50042823) (leaf 140202833862815)) (leaf 466194883345))))) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 56630687948871)) (.fork (leaf 55237185) (leaf 831958574674898568059919335440))) (.fork (.fork (leaf 4424137) (leaf 120406925860891)) (leaf 51944013910))) (.fork (.fork (.fork (leaf 4260209) (leaf 92919001325703)) (.fork (leaf 58384695) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 47235773) (leaf 138005018271867)) (leaf 458812007165)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 69825364418639)) (.fork (leaf 56892171) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 4489617) (leaf 133606032564323)) (leaf 419078710031))) (.fork (.fork (.fork (leaf 4342049) (leaf 100617059377319)) (leaf 44964896879)) (.fork (.fork (leaf 52091073) (leaf 141304224686305)) (leaf 475188568873)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 44535523156043)) (.fork (leaf 54860307) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 4407791) (leaf 114912858284177)) (leaf 50333204542))) (.fork (.fork (.fork (leaf 4260151) (leaf 80823165411331)) (.fork (leaf 58039191) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 4555257) (leaf 138003407855771)) (leaf 455590388467)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 67626072629275)) (.fork (leaf 56531679) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4456953) (leaf 132503030849709)) (leaf 404044489449))) (.fork (.fork (.fork (leaf 4309361) (leaf 99513654517813)) (leaf 42951385169)) (.fork (.fork (leaf 50780193) (leaf 140204578791547)) (leaf 470893077275))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 62127843434573)) (.fork (leaf 55810695) (leaf 846815668756404478836625424406))) (.fork (.fork (leaf 4440493) (leaf 123709085573321)) (leaf 53689057392))) (.fork (.fork (.fork (leaf 4276553) (leaf 96211495673899)) (.fork (leaf 58384767) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 48174819) (leaf 139104933028021)) (leaf 462973264647)))) (.fork (.fork (.fork (.fork (leaf 4227409) (leaf 70926621139033)) (.fork (leaf 57252663) (leaf 1049843277800734667185996234792))) (.fork (.fork (leaf 4505991) (leaf 136903762026649)) (leaf 441898509007))) (.fork (.fork (.fork (leaf 4358505) (leaf 103915459813421)) (leaf 47245819920)) (.fork (.fork (leaf 53746059) (leaf 668530540958528860065840054278)) (leaf 7147429601283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 35737953558581)) (.fork (leaf 54335955) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 4407727) (leaf 105015105871919)) (leaf 48453926946))) (.fork (.fork (.fork (leaf 4243739) (leaf 70927023808577)) (.fork (leaf 57613155) (leaf 1084509830362490931463398277174))) (.fork (.fork (leaf 4522393) (leaf 136905372803301)) (leaf 445120127705)))) (.fork (.fork (.fork (.fork (leaf 681) (leaf 65427854778423)) (.fork (leaf 56138415) (leaf 866625127531766708720460546078))) (.fork (.fork (leaf 4440549) (leaf 124801751244899)) (leaf 388607566527))) (.fork (.fork (.fork (leaf 4292909) (leaf 96217938911367)) (.fork (leaf 39729766433) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 49878963) (leaf 140200551768223)) (leaf 464852542219))))) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 56630151028807)) (.fork (leaf 55073325) (leaf 831958574084535202057401466896))) (.fork (.fork (leaf 4424105) (leaf 119311307448473)) (leaf 51675545682))) (.fork (.fork (.fork (leaf 4260191) (leaf 87421711769627)) (.fork (leaf 58384685) (leaf 1183547452574598831010953281630))) (.fork (.fork (leaf 5021876) (leaf 138004481728715)) (leaf 458543538941)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 68727597867061)) (.fork (leaf 56744697) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 4473315) (leaf 132507191861423)) (leaf 411695833851))) (.fork (.fork (.fork (leaf 4334095) (leaf 100615582834823)) (leaf 43891023967)) (.fork (.fork (leaf 51517563) (leaf 141303956250849)) (leaf 473846227747)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 44535120453641)) (.fork (leaf 54712833) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 4407775) (leaf 113811198697607)) (leaf 50064736314))) (.fork (.fork (.fork (leaf 4260129) (leaf 76425118900227)) (.fork (leaf 58006419) (leaf 1143928535060736335292688089166))) (.fork (.fork (leaf 4538777) (leaf 138001528610971)) (leaf 452771472107)))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 66528305913909)) (.fork (leaf 56498907) (leaf 931005867408065628105368862776))) (.fork (.fork (leaf 4456945) (leaf 131403384741935)) (leaf 402433680099))) (.fork (.fork (.fork (leaf 4309325) (leaf 99509627953203)) (leaf 42686259806)) (.fork (.fork (leaf 50436087) (leaf 140204578398331)) (leaf 470624609051))))) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 61029942616163)) (.fork (leaf 55777923) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 4440461) (leaf 123709085524113)) (leaf 53420589164))) (.fork (.fork (.fork (leaf 4276531) (leaf 96210421899279)) (.fork (leaf 58384753) (leaf 1223161534459014884902752075886))) (.fork (.fork (leaf 47994573) (leaf 139103322218653)) (leaf 461765157637)))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 70922862583841)) (.fork (leaf 57105189) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 4489713) (leaf 136901614280857)) (leaf 437468783299))) (.fork (.fork (.fork (leaf 4358455) (leaf 102814874558491)) (leaf 46977351692)) (.fork (.fork (leaf 53565813) (leaf 141304358969585)) (leaf 478275953455))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 37933755179011)) (.fork (leaf 54532587) (leaf 767577832769376733023948816406))) (.fork (.fork (leaf 4407751) (leaf 109410601984131)) (leaf 49393565744))) (.fork (.fork (.fork (leaf 4243789) (leaf 72018749857795)) (.fork (leaf 57809787) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 4522489) (leaf 137997233135739)) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 66524816023605)) (.fork (leaf 56318661) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 4456863) (leaf 127008827564131)) (leaf 396124676821))) (.fork (.fork (.fork (leaf 4292977) (leaf 97318390276241)) (leaf 41877512257)) (.fork (.fork (leaf 50075595) (leaf 140203773255855)) (leaf 467537224469))))) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 57729796874249)) (.fork (leaf 55401045) (leaf 836910939368709852820780105746))) (.fork (.fork (leaf 4424165) (leaf 120407194820635)) (leaf 52480950366))) (.fork (.fork (.fork (leaf 4260225) (leaf 95118829920301)) (.fork (leaf 58384713) (leaf 1188499817268455153417153937504))) (.fork (.fork (leaf 47617695) (leaf 138005018599603)) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 69826975162423)) (.fork (leaf 56924943) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 4489631) (leaf 134702322065461)) (leaf 425253479199))) (.fork (.fork (.fork (leaf 4342101) (leaf 101716973494325)) (leaf 45501833335)) (.fork (.fork (leaf 52451565) (leaf 141304224751857)) (leaf 475457037097)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 51129505521691)) (.fork (leaf 54893079) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 4407803) (leaf 118207768879239)) (leaf 51004375112))) (.fork (.fork (.fork (leaf 4260169) (leaf 84122371432583)) (.fork (leaf 58203051) (leaf 1163737994057491022557568221270))) (.fork (.fork (leaf 4972718) (leaf 138003676356763)) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 67626206978075)) (.fork (leaf 56564451) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 4473223) (leaf 132505178595473)) (leaf 405655298797))) (.fork (.fork (.fork (leaf 4325665) (leaf 99516876496949)) (leaf 43219853397)) (.fork (.fork (leaf 50960439) (leaf 140204578857083)) (leaf 472235418401))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 62129454243881)) (.fork (leaf 55958169) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 4440517) (leaf 123709622493337)) (leaf 53957525620))) (.fork (.fork (.fork (leaf 4276565) (leaf 96214716899367)) (.fork (leaf 38118957065) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 48731943) (leaf 139105066770555)) (leaf 463241732871)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 70926889590849)) (.fork (leaf 57285435) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 4506001) (leaf 136904298930329)) (leaf 443375084243))) (.fork (.fork (.fork (leaf 4366867) (leaf 103915996749877)) (leaf 47514288148)) (.fork (.fork (leaf 53926305) (leaf 688339999733882083300511727622)) (leaf 18143082831881))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x8b4113821f042e083c36e831709f20c141be838307120c3426a84c90b0219d436181810326063a36ec0010016123c2488493092a125c24d84a90a1a0bd417e8303060e0c740f981f506ea07dc1bc82010702081410582130436088c1c986dd073608c236bc00100120054001800f07f6103c00f803b058e1b3c0d386d50c06105412183ab04960c8c12983b70c42096c172845f078a0cb42cf85c10b361ac41a1815508c6057419481410a3a1a7236ec0010016123c2488493092a125c24d84a90a1a005c00f82f505fa0c0c183831d03e607d41ba81f706f208041c082050416084c10d82bf058e1b54301841104760e8c1ce831f0466160c1ca86c3071a066c189819d09ce065c33746db8002002c00480150006001c0098005091e12441fd85450a8e125c24d8017003e009c0d482bf058e0b3c36781a5034e0b5c204819f0b6216cc2e285ad0b5615ac2b6834306660cd42c583d107b61804366827d04fe014c25283d907a6021414583cb00e201d414883310c0e0fb425d861509da113c1a0857f0cde1b140cb819d03351b46000800b001200540038013091e124424984950a8e152424b849b0952143417a82fd06060c1c18e81f303ea0dd40fb837904020e04102820b0426086c11186d1062e0e4c118839b04720904124825104b21b6c19183a90496094c12d826304d609cc36e827b066a0f5c144828f052a0fc436b86df05460fdc1f98345052e177c1f2833c8daf1b3c0d281a709da113c20386d68db7002400a80070026151c2a486cf034a069c36c826b04e609ec36e833507ae1b6c14484ed051e0a541f886df05460fdc1f98345052e177c1f2833c8dbf000400283fb004e06a416786cf034a0b5c204819f054e0ab430384bb0c291b760048015000e004c2a28549009a176c2b68555068a0cf419983f907a20fcc13e829705060f9414446db8012005400380130a8a152402683d705121b6c19e85df0ad60d1419983f907a20fcc13e829707b20a4414546db8002002c004801500060014247849107f6103c24b849b002e007c01381a9009a0afc16382cf0d9e069416b8409033e1b54301841507ce0f94145829707da0f641f9827d05460fe413a82a7055a0ac41a283cb0c0e18842ec83310976117c30a86cd089e131c25285c70b960d04339857f020a19bc09a81248db3000400580090006003c008848f0922124c24a83fb081e125c24d84a90a1a005c00f802903520bd417e8303060e0c740f981f506ea07dc1bc820107020afc16386cf034e0b5c0cf86d50c061054200841107fe098c1e1825b04a6092c1d7824304760e8c1ce831f04660e54112821d042a0834103838707060c341be84e109aa13cc26483050cea131c252852f024e0cb409a845f08c20404310866100f214641688085064a017421986228da300040058009002a000c00780070026123c2488493092a0fec20785470a92125c24d84a90a1a007c17a82fd06060c1c18e81f303ea0dd40fb8379009a0b1c36a8603082a175c2d585a10a6213e41a2833d066a0c141fc837d07e60e0c14b820707ca0834144821507ae087413d822504e608ac135823104c60e6c12d823904a60904125824907520944191825904c20f0c134832d04e2117c13c862107aa0ac414383f707c60fc414a46d58002002c00480150006003c002848f0922124c24a83fb081e125c24d84a90a1a009c0d482f505fa0c0c183831d03e607d41ba81f706f20b3c36781a5034e0b5c204819f00da025c0758085016203fc0298089011e03e4300860708be162c2c6845b0976187c30a832309da113c20384050da60a6436a83430dae0c5c27c86d1060a09ec1be8273070609ac1038263041a096c10a8253043a092c11283a9045608e41cd82308daf00040058009002a001c009848f0922124c24a85450a8e152424b849b0952143417a82fd06060c1c18e81f303ea0dd40fb837904020e04102820b0426086c111804d072608c41cd82390752092c129825b04c609ac139827b0dae0cd42ed856d0aaa0d1419e833307f20f441f9827d052e0a0c1f282888daf002400a8007002615142a4804d07ae0a2436b833d0bbe15ac1a2833307f20f441f9827d052e0f64148828a8daf0004005848f0922124c24a8497093612a42868017003e06a417a82fd06060c1c18e81f303ea0dd40fb837904020e04102820b0426086c02682bf058e1b3c16b819f07ce0f94145829707da0f641f9834104fa0fe413a834504da0f2c132833104ba15fc12a824d075608ec1ce8233072a0e3418984e709d217242e9866f0d0e049409a810a8dab00040058009002a001c0098011091e124424984950a8a151c2a48497093612a42868017003e06a417a82fd06060c1c18e81f303ea0dd40fb837904020e04102820b0426086c11182bf058e1b3c0d382d7033e17142e185bf067a0cd418b83e707260a2c11883d9073609f411c8275075209b4125826504a6097412d825504c6093413583cb075609cc1e88331047609ec199839d07ae152c1198289072a0f94112838d07da08741898341042a139c2bf820d0cde0e1c0c3830d032613542c081810cf11b4e0048015009a0af414f83f507f20d0c2f183448da3002400a80070026151c2a4804d0b7e175c2d585a106860d1419e833507f20f5c1f98289052e0f92367c1a30341) (ReplayFast.packedGroup 6 0x9d42c4826d07960994198825d0afe095436e824d04860eac122824b064608f41298621073e096c1728235078a0e5c19682270b3e14bc10f86b1060a085c0b9837d041e05e41c1816907121b0c2c0830c8da700040058009002a000c0038013000a123c24883fb081e151c2a484970936005c00f80270076013415f82c7059e0af436781a5034e102436a8603082a1044370826b0db20fd414c86d108d211b42c6860100a6021403a807900fe1854276844f07a209f414182890da60cd42d1856d0d9a0cb419e84a507ce0f9414583df07da0a141a0827f07a609b41e583c50662096c2bf82530cde092c0b08243075205e41d1832302e60c7c31082e50d56158c328833a8da700040058009002a000c0038013000a123c2488549092e126c00b801f004e013415f82c7059e0af436781a5034e102437086d907ea0a6414986d1051a11a42c6860100a6021403a861509da113c1ed83d904fe0a2c1e9829107ce0f2c1f6833d06620d042d885b30b5a15fc36286cd033612940ce81970cdd1b66000800b001200540018005091e124401382cf0d9e06940d384090db20c5c36984ed0dbe0a8c14f86db08d2163430a860100ea021402946d98012005402685bf0bae0d0c2c786db068a0fe414f46d38002002c00480150006001c00980050022123c248849507f615142a385490a9e125c24d84a90a1a005c00f8027063a013415f82c7059e0af4150829b0d9e06940d384090dc209ac369846908da163c2c683430c0217142e185c10b6a014c19e8335065a1b3404283e9094a01c403a807900fe0a34303861507b612c4227827f04ee09bc1e3825d04aa0934122823d073e08d41cb8227043e085c10786d906661acc1e883d3023209f41e5813507b20cc4092828b0cde0f9c2bf83ef06811b66000800b002212541fd84970a1a005c00d801f0352003418e82bf058e1b3c0d382d7033e1b5430182c30802152c2dc86d904760e7411986d7061a1354264867502a2057409b813b0cc619f236cc001001600441fd840f092e006c00f81a90076003416386cf05ae067c36a8603082a0b0c12183ab04960c8c129862104b60b941e286cb04da064413a819304fa05f40c183d90cc619f41f0855b0ca20cea369c0010016002400a800700260014008848f092212541fd85470a92125c24d850d002e007c0d4803b063a013415f82c7057a0a8414d86cf034a069c16b8409033e1b54301840108221b6c14f86d305460fe42de858b054e0ae436f83450c0e136c2ef85db0bb212c432d833d066a0cb436682e507d2131c25285c7051a0f6c13f827704de0f1c12e8255049a091411e839f046a0e5c113821f042e083c36c854b0dc60c3436b8233073a08ec1d2824307560c7c1258323076e118c19485750a4e14742a6866f0d3605340ae81408dc700540088017003e06a415f82c70d9e0b5c0cf86d50c06100426a84c90cea049c09a8105020e19cc2ee867e8db300040058007002615142a784a90a1a007c16386e106661acc1e9814507960574198814f0b9619ca36dc6e105320a4c14686da8dc300040058011091e1244249849507f6125c24d84a90a1a005c00d801f0352003417a82fd06060c1c18e81f303ea0dd40fb837904020e04102820b0426086c11182bf058e1b3c0d382d7033e1b5430182c30802098c12d82530496090c11d839d046608b4113821f042e083c36b830d09c2135427984c90cea05440ae81370276198c3708317072608c41cd823904820ea4124832304a21b6412c46e1802a003c00885950b2219f236bc0010016000c007848f0922124c24b849b09520bd417e8303060e07cc0fa837503ee0de41008381070e0e241068383042a0df410e8305044a13e41ca83168db7001c00985450a8e1524135827304f61b6c19e83e705160a1413f86d707ca0a2414183d704fa0cd41e8855506651b5e000800b001200540018005091e12441fd802703520b3c36781a5034e0b5c204819f052e0fb414e86d709da1b7c1fb83450bc60d0c2c5860100a6021403880750c0e12ec30a46d78002002c0048015000e004c002848f0922124c24a83fb0a8a151c24b849b0952143400b801f035200ec17a82fd06060c1c18e81f303ea0dd40fb837904020e04102820b0426086c11182bf058e1b3c0d281a705ae10240cf86d50c06105420886d704fa0a0c1ec83df066a170c2ed85a30b4215541a18345062e0ccc2c583f707260f4c19686cd054e0adc15c86df046209b41e583c5094a181c26d844f07360cc412d84c10cb60d0412982e50afe092c337824302c20e8c0bc831f02e61aac2b1865106751b5e000800b0012005400380130022123c2488493092a151424b849b0952143400b801f03520bd417e8303060e0c740f981f506ea07dc1bc82010702081410582130436088c15f82c70d9e069c16b819f0daa180c208827507a209b41e5833304ca0cc42a5825d04aa093436b83f7068a17642eb85e3062e0d0c1c9858b04620cb4366839b078a131c25285c70b96096c3398253020a092c09a8243024a0e8c337853d063d1b5e000800b0006003c008848f0922124c24a8497093612a42868017003e06a417a82fd06060c1c18e81f303ea0dd40fb8379057e0b1c36781a5034e0b5c0cf86d50c06100415886df089e101c1a085890afe1b5c11d839d0466)) (q (ReplayFast.packedGroup 3 0xf441a0821504da0f2c1998589043a0f14198822504b615fc11582530462092c1cd824304760e8c1ce831f0466160c11686c3071e066c189819d09ce065c33746d38002002c00480150006003c0038013000a123c2488493092a0fec20785450a8e152424b849b0952143400f802700760bd417e8303060e0c740f981f506ea07dc1bc82010702081410582130436088c02682c7059e0af436781a5034e102436a8603082a1004370826b04e609ec36c83f505321b44234858d0c02014c042807500f21854276844f080e0c5c1c98231073608e436983330aaa15ac19a833d07ae0f9c144828b07ca0f641f6827d0682) (q (ReplayFast.packedGroup 2 0x7c01382f505fa0c0c183831d03e607d41ba81f706f2013415f82c7059e0af436781a5034e102436a860308221b84135827304f61b641fa82990da211a42c6860100a6021403a861509da113c20386d30b56168429884f9067a0cd4196830507ce0f5c1be828b05120e0c1ec83e5040e09f41f6820d04ea) (ReplayFast.packedGroup 1 0x2002c00480150006003c0038013000a123c2488493092a15142a38549092e126c254850d002e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x10000100000001000000000001200008100001081000000020401801251000260 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000100000001000000000001200008100001081000000020401801251000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x9b411d83c50486096c129824a8de700040058009002a000c00780070026001424a83fb081e128420f85470a92125c24d850d002e007c0138031063a013415f82c7059e0af415086cf034a069c20486ef051a0a7c1fa82a307f20ab415882b90daa185418b84db09da113c1ca8233073a08ec121824b04a6096c37885c50b86170419e8335065a0f6c1e2827f04da09dc36f826f079a0a2c1e3833107ce09741f78255068209341d8857f075619bc191812502c2188430f813502f20b6c20d810302e60c9433885430d591bc60018005083e1b3c0d284090cb60d0a377c009002a001c0098549009a0af4150829b05260fa414c833d053e0fd42e285df07f20d0c2c783448ddb002400a8007002615142a4804d057a0a8414d85c30bb615b42aa833d06660fa41e9828d04fe1b4414c829f07ea0fe41a1858f06891b86000800b091e12442498497093612a400b81a905ea0bf418381f303ea0dd40fb81fb03fe0dfc15f86cf05ae067c3708305098e1bb409a81010cc21324274830d06260e141c6820b0436084a376c0010016123c2488493092e126c2548017003e06a417a82fd060e07cc0fa837503ee07ec0ff837f057e0b1c36781a5034e0b5c0cf8125024e1bb418683850416084c10d838d062613d4274850b0cd21984272817b0d0a064c0c446ed8022005c0d482bf0d9e069c16b819f09c2135427984c90ce91b86000800b091e12442498497093612a417a82fd060e07cc0fa837503ee07ec1bd8381040a1b84105821b04251bae000800b00120054001800f000e004c0028011091e12541fd840f0942107c20185470a92143400b8027005a06a4018831d009a0afc16782bd0d9e06940d382d70812067c11583950dca08c418b8323073616fc2eb85ab0b4208e419e8335048209241d7825104b20f0c135827304f60f5c14483e5052e0a7436e82ad05620ae430a86210c3e136c16d841b05aa196c30d83250686016c28b83f5010a0a6403583e70bf20f7c21c833b0ab6159c34b86bb022604d409846e98002002c00480150006003c0038013000a123c2488493092a0fec207841f0a8e152424b849b0952143400f8027035200c417a82fd060e0c740f981f506ea07dc0fd804d058e0b3c15e82a105361b3c0d281a705ae10240cf859d0b3e17042ec85ad0b4614bc2988599067a0cd4182831707d20dec146838107b6081413f820b04ee084c10d86e1072a08cc1ce823b04860eac12583b10646094c12d826304d609cc13d83d705120f9414b829d0dba0ab415882b90c2a188430f84db05b6106c32d83250686145c1fa86950532044c1f38135051604b436d86af06611b76004801505460fdc1f983450b1e0d0a370c0010016004424784910926100c24b849b0952005c0d482f505fa0c1c0f982bf0d9e069c16b819f044a0e3410e8313042a13d4274820d040e0e1c1c1830d06fa138426a81fd0cea07e40938377026a0dcc08082fb098a198236cc0010016002400a8003001e001c009849507fa103c250841f0806151c2a4850d002e00e418e82bf0d9e06940388089018e03cc15380850162034407f82a300b6025404e80bf01da0a7c2fc829905260a34368827f04ee1b4c14586d906461b7c136826504ba095412683ab04760e7411986e5044a087410a820d0dce1b5c3708231073608e41d4824b04a60edc12d82630db60f141358331065a09cc36e853f0b5a168c13d82e30afe0ca419e833507ae18dc144845707ca0fb41a046e18002002c008848f0922124c24b849b0952005c0d482f505fa0c1c0f981f506ea07dc0fd81ff06fe0afc36781a705ae067c370831309ea13a437483170726088c10d8213041608141c28381061a0dec27084d5060a19d426381270cc204d408046e98002002c00a8003001e004424784910926125c24d84a9002e06a417a82fd060e07cc0fa837503ee07ec15f86cf034e0b5c0cf859709f2164c182868506f6042c1c08135070e049c18684e109aa19d2373c005004e0b3c36781a50812101c20586148dcb00040058003001e1254250850d063a08ac1ca8231062e0e6c2988239065a0ea41e2824b04b6094a36ec017003e0afc16386cf034a069c37186dd02e605e40b0866f09de19aa371c00100160054001800f092a128424b849b0a1a005c00f81a9063a0afc16386cf034e0b5c0cf832d078a096c129824b075208e41cd823104561b8418984f509d219bc09281350202040c0858661098e141433885930d091b86000800b0006003c24784910926125c24d84a905ea0bf418381f303ea0dd40fb81fb03fe0dfc1018209042208641c5838d0726086c18b821309f2082c182820507020dea36fc007002615142a3827507a609f419983d90aaa0cd236ec015001e007c163859d0b3e1ac236dc009002a000c0078007002612842a383cd07960f1413a832d04fa168c1ec83348db300040058003001e001c009848f092a0fec20784a1083e151c01686210c3e106416a861a8daf0004005848f0922124c24b849b09520bd417e830703e607d41ba81f703f61294273830506260dec1c6838104360814109820a8dab002400a85bf0bae0d0c2c783448da7002400a80070026152414883e7052e0cf414e83f30b8a177c1fb83430b1e0d12368c0070026151c2a4828507b60a2c19a83e70ada0cf2367c1a30341) (ReplayFast.packedGroup 6 0x1bb600380130a8a151c13983d104f60ccc1eb855506691ba600480150006003c0038013000a128420f85470a92008c36781a5034e102436c840708160b2c21286e700ea027404280b100b2019c049860f0c22136423786590b7a196a36bc0010016000c00780070026123c24a83fb081e128420f8547005a1b643738075013a0214058805b011e188430f841b05aa186a36cc0010016002400a800f000e004c24a85450a8e153c24b849b0a1a011418e804d057a0a8436781a5034e1bbc14686d9094a139c28f849d0dae0c14189822b04620e6c11c82410492094412c86e904da1bb419a83db04fe09dc1e986df079a0ccc14c83ef066215ac14f83f505460fe415c86f70daa136c276844f0de20d042f185c10b7215fc3388103027204d40ae813302b21b1417786be8dd300040058009002a000c0078007002600442478491092612541fd840f0942107c20185470a92125c24d84a90a1a005c00f81a900620bd417e8307063a07cc15f82c70d9e0b5c0cf82650dd2097419e8255049a0914372823d06460e7c11a86eb065a167c2e085d90b4614c42cc8335062e0e541cb8233071e0e7410e823b042a090c106824b0762081c129838304b60df413181fd04d607e4139837704f60dcc1eb82fb0512134c1f28297053a1b7415886210c3e0b6c20d8667064a1a54091813502251bae000800b001200540038013092a151c286831d0d9e06941e283c304b609ac1298273049609ec121823b073a08cc1ca83170b7e175c2d0833507ae0a241f28297053a1b7437b840d080a1baa36cc0010016002400a8003001e123c2488493092a128424b849b0952143401082f505fa0c1c18e81f303ea0dd40fb81fb03fe0dfc10182090422086411086cf034a1bbc14686d9044a1b8410e8423080a0b2420982150dee08341518207053e0e0c14c86d104fe1b7c136826504ba095412686f3062e0e441178399046e1bd42d6832d078a096c129824b0dc51bd6000800b00120054001800f000e004c0028011091e124424984950942100c2a2854f092e126c254850d002e007c0128027035200fc17a82fd060e0c740f981f506ea07dc0fd82bf058e0b3c36781a5034e0b5c204819f0dea0cb42d1852f060a0dec1be838103fa08140fc820b06ee084c1b9821b05f6088c1c684d3098a0e4c189823109ea13a41cd86610202052c0bd813502ba064c0918125025e05140c486650cce19bc33486b3095e13942b88685059a185406486f901a20c8c05a83ab0c0a0e8c174831f0a4a1ad237ac0010016002400a8003001e001c00980050022123c2488493092a100c2a2854f092e126c254850d002e007c0d482f505fa0c1c18e81f303ea0dd40fb81fb057e0b1c36781a5034e0b5c0cf83c504b6094c12582430dc6168c297830506f60df41c081fd040a07e4105837704260dcc10d82fb04460e3426984c507260c4c11884f509d20e6c33083a30202052c18f813502ba048c092812f028a1994333866f0cd21acc25785250aa215c435a46e38002002400a8003001e001c009800507f612842a38549004e06a416786cf034a0b5c204819f0dc60c8c37c861508d212ec37a86070b7a01c432c808500cd1be604e80c901c202c406880e7011e02d406c8605087e1be2371c3a707521b8c12483a104a20c7c12c853d07860f2c19846f580020024001800f000e004c00283fb0942107c2a3854903521b3c0d282d70812067c23484bb0c0e01c404480d301e6021405880e701fe019c04c80a301ca03b432c86050cb610fc23286f906460e9c1d486e304920e841da831f0a4e0ca2379c00100160054001800f091e12442498403092e126c254801703520bd417e830703e607d41ba81f703f60afc36781a705ae067c2cb84f90b260c141bd837d070207f410281f904160ddc109837304360bec1c684c5062613d427486850cc206240c9817a8db300040058009002a000c00780070026125425085470a92143418e86cf034a1bbc146822b04620e6c11c82410492094412c86d9080a104c37982990da209fc13b86f50dbe09b4132825d04aa093412286e9067a0f9c14586f70db60e741198395062e175c2d08531066a0cb41e1826b04e609ec1eb828907ca0a5c36e829c8db70054001800f0942005c00f82bf058e1b3c0d281a704760e94121831f0496094c12d8263078a1b6c19683310b3a167c29e86b102e605e40b0866f09de19aa372c00100161254286831d0dca0eac119823b07391be6000800307f6103c20f84030062188430f82db083618aa37bc001000a0fec01381a9059e1b3c0d282d70812067c15382ad0c0e12ec30a46e98002002c00480150006003c24a84a10a1a0c742d685ab065a0c5c1e2839504b608cc129839d0496090c11d46df800e004c2a2854907a61b7c199828b0ad60f9c19e46f3800200141fd81a90d9e069416b8409033e0a7c37982a309760a9c30346d98002001c009800507f615142a481a90d9e069416b8409033e1bbc14686d90c0e12ec37982990da209fc374826d07a61b7c199828b0ad60f9c19e46e98002002c001800f092a1284286831d04ca097412a824d0dd20cb41e2825b04a6092c3758243046608ec1ce46f58002002c00480150006003c0038013092a12842a4850d063a17142e085bf067a0cb418b83e7072a0a2c11986df073a)) (q (ReplayFast.packedGroup 4 0x94c118824b07360ea411c46ef8002002c0038013000a124424a83fb080615142a385490a9e143400b801d03520c7415f86cf034a0b5c204819f0dde0a3436c8407084a1b9c37b8075013a032415180850162034414f805100ca022405982990c0e1b4436984c104fe0a2c36f826d0dae0c8c37482c50bfe111432486d5045e0e6411b83a70492094412c83c50786096c13583cb04a61b94198824b05120f7c1d483a10dd617e422986dd07ca0cf42b5856d06660cd41e883d904f91b76000800b000e004c002849107f6153c00b801d003e008c0d4803f057e0b1c36781a5034e0b5c204819f0db2101c20582cb084a1b9c37b8075013a0a8c04280b1053e014402c80650112024c30384c10dd20b142ff84450c92184c17484d9052e0fb41f983410de215dc2bf85bb0cde1b0c0cb819d03351bae000800b000e004c002801109220fec2a78017003a06a401f82bf0d9e069416b8409033e1b6421286e700ea027404280b100a20194044860709821ba416285ff088a19241748413087e0c7c19d853d0ab6158c35c869102ee05e40b246e5850609f437646d58002002c001800f091e12442498497093612a417a82fd060e07cc0fa837503ee07ec0ff837f040608241088219044208a41c88223062e086c27c8213060a082c1bd82050701) (q (ReplayFast.packedGroup 2 0x7d41ba81f703f61b3c0d281a70db2101c20582cb084a1b9c37b8075013a0a8c04280b1053e014402c809305321b4c14586d706461ba416285ff088a184c26c86ef065a17042d685a30a5e14c4378833d066a0c1418b83f307b20dec14b827d07020f94102828904161bb4109826b0436098c111825b0726) (ReplayFast.packedGroup 1 0x10016002400a8003001e001c009848f0922124c24a84a10a8e152424b849b0952143400e802305ea0bf4183831d03e6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x10000100000001040000000001200008100001081000000420401801261000260 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000100000001040000000001200008100001081000000420401801261000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x151c2a4850d002e0c7402682bf0d9e069420486db045e0e6411b85bf0bae196c1a283430cb20fe41f98067052e02141f2806b051217e436e841704b21884128832304920e9a36bc0010016002400a8003001e001c0098011091e124424984950942100c2a3854f086a125c24d84a90a1a005c00f81a905ea0bf4183831d03e607d41ba81f703f60afc16386cf05ae067c36d822f073208dc11f8247049e095c151829f05320f9c36b828b04da1b8c19186e50b2e175c2d0853109f216441a28335065a0c141fb83d907820dec14e827d07020a5c10283e504160a2410986dd0dbe086c12c83c904a20cc4124824104720e6c118822b044a0e3410e8215041a081c1c383830dce0df40fe81f906ee0dcc17d84d3098a1b4c330810102be04d40bc812302e205d4333867f0ac214e435b46d3800e0014224842d003a009c16786cf034a102427382c50626101c20586150c2201d404280588dcb00040058009002a000c0078007002600442478491092612542018547092e126c254850d002e06a417a82fd060e0c740f981f506ea07dc0fd82bf0d9e0b5c0cf83170dca16742cf85a30a5e16643698335060a0a241ec837b04fa0e0436f820504d6082c131821304b6086c129822304960e4c121823104760e6c1ce8239074608cc120839504920ebc112838d04a2087412c83bd042a098410683c9040e0e1c19883830dce0df40fe81f906ee0dcc17d84d3098a1ba409a81010226198428f832b085210ac18f83250a361a52374c403002e007c15f82c7024604b433386b10a721504192842b06551b96000800b0006003c008848f0922124c24a84a10806125c24d84a90a1a005c00f81a905ea0bf4183831d03e607d41ba81f703f607fc1bf82030412084410c82bf058e1b3c16b819f0db608bc1cc8237047e091c1278257065a0f141e0825b04a6092c121823b073a08cc1ca8225043a0854106820707061b94141827d0dbe09ac1e483c3066209641288249075a090411c83a1073608c41c982230716086c109820b040a0e141c086e704020dec0fe830503f2131c25283770cc20dcc08082fb026a134c09186670a7214dc1928427063d1b96000800b002a0014008848f0922124c24a8403092e126c254850d002e007c0d482f505fa0c1c18e81f303ea0dd40fb81fb03fe0dfc10182090422086415f82c70d9e0b5c0cf828907be0f9414b829d07ee0d14372833107960f0c12c82510492090411c839b04620e4c111838b0436084c1058205070a0e04373820106f607f418281f90b8e131c25283770cc20dcc080815f05f604d40bc84d3024605bc0b886650ce612cc2ee867e8dcb0004005800f0022123c2488493092a100c24b849b0952143400b801f03520bd417e8307063a07cc15f82c70d9e0b5c0cf86e5070208141c3820b0426086c111838d072608c41cd8239048209241d78251077a1b9c37483050ce20df4081813903fa04d40ae81f90246052c1bb837305f6134c26286670cc214e428f832508560caa374c017003e06a415f82c70d9e0b5c0cf85c7098e12942e586730cc205bc0bc815e8dcf001c0028431085a009c0d482cf0d9e069416b8409033e1324274830d0626101420586050c2a02d406880c88dcb00040058003000e0044247849107f6103c20f84030862125c24d8017003e06a401882f505fa07cc0fa837503ee07ec15f82c70d9e0b5c0cf820106f607f418281f90b8e131c25285cb06ee19cc1b9810505f604d426981230cce158416d833b0c42193c04780b101551b8e000800b00120054001800f0022123c2488493092a12842018497093612a42868017003e06a417a82fd060e0c740f981f506ea07dc0fd82bf058e1b3c16b819f0db608bc1cc8237074e092412882590dc20a2436983e5065a0a5c1e283c3053a096c1e583f704a60cc41a2824b075e175c1d4831704720e841cd82310726088c10d8213041608141c0820106f607f418281f90b8e131c25285cb06ee19cc1b9810505f604d426981230cce14e429b8325084e0c7a370c0010016000c007848f0922124c24a84a1092e126c254850d05ea0bf4183831d03e607d41ba81f703f60a0c13e86dd062e1b7c13582630786096c19682530a5e092c18283a906f608e41c0839b040a08c410583930426088c10d46df800e004c2a2854704e60f4413d833307ae155419a46dd80120054001800f000e004c25085470b4214c419a832d07ae0f0c13d827304d51b6e000800b0006003c24784910926125c24d84a905ea0bf418381f303ea0dd40fb81fb03fe0dfc10182090422086411082290722088c18b821b09f2084c182820b06f608141c046d980120054001800f094216b419680010016002400a80070026123c2488493092a151424b849b0952143417a82fd060e0c740f981f506ea07dc0fd81ff06fe080c1048211043208842d5856b062e0ccc1c883d1045e09ac1cc83c3046e09641d3825104911b560048015000e004c2a486d507b20cf414585df05220d1414b83f705391b5e00380130a8a151c2a4827504fa0a0c14486d5067a15ac2b68333066a0f4c1ed827e8dab002400a80070026151c1f283e7052e0a2c14e83d907ee0cd42ed83448da7002400a8007002615242ec85ad068a0cf41fb83e5053a0a5a368c0110d9e06940d3850309e219f2367c1a30341) (q (ReplayFast.packedGroup 6 0xa7c1fa83f90686163c1a246d78002002c00480150006003c0038013000a004424a84a1083e15142a384350892143400b801f004e00f418e804d057e0b1c16782bd05420a6c36781a5034e102436d822f073208dc1f4828d0dae1754234858f0dc609fc13b826f0dce1b7436f832d078e097412a824d0dd21b9419183a70756092411d8251073a096411983c30dc208b4135828907ca0a5c36885950b7e16842c98343066a0fd41f9829907da0a8c1f382ad05760a2c30a865d07b213b422782e704fa0d0413a83d107960ccc198854b0b1215fc337814d02c205740bc813d028605cc34186b10a3a1a92368c0010016001c002848f0922124c21a8449092e126c2548017003e009c0d4803d05ea0bf418381f303ea0dd40fb81fb03fe0dfc15f82c7059e1b3c0d282d70812067c18b86d1072a131c112821d042a083437581350202041433084c909d2141c1868673070a0b9c105865d042601a410d8085071a01d418984070c291bae000800b0022123c2488493092a100c24b849b0952143400b801f03520bd417e8307063a07cc0fa837503ee07ec0ff837f057e0b1c36782d7033e048c09386eb061a0e141c3820b0702084c100821b03fa088c0fc839306ee08c41b9839b05f608e41d184d30cce0ea412583b104a6096c1e283cd066214dc29c831f084e0c92375c011002e06a415f86cf034e0b5c0cf84e109aa13cc26486748dd3000c00780070942100c21a8449002e00f415f8079011e0214058806300d2025432e85f905ce109c21486448da30004005800f000a125424b849b0a1a005c01381a9063a0afc16786cf034a0b5c204819f0ce2040c09c813502ba0484092812902961b4433086e909d2083410a821d044a0e3c1ca83130466101c1ce8615047602741d580b10646023c37246d18002002c00883fb092e005c00f81a9001a0afc16386cf034a069c16b819f098a134426586630da219a427f84df0cf91b7e000800b00120054001800f000e004c2478491092612542018547092e126c254850d03520bd417e8307063a07cc0fa837503ee07ec02682bd0d9e069c16b819f0b82168c297853106860cd4182831707ea0dec14c838107ce0a2c1ec827d04ea09b4132825d04aa093436f823b073a08cc1ca8225043a08541068207070e0e0c186837d09e607f437581f9098a0ddc1b982fa8dbb001c0028431085a008401382cf0d9e069420484050592185430280c901a202d236fc005004e0b3c36781a50812090c1d5824b0646094c12d826304d61b7c14483e5052e0fcc15182ad0562185420286e48dcf00040058009002a000c00780070026123c2488493092a151c24b849b0952143400f82f505fa0c1c18e81f303ea0dd40fb81fb009a0b1c15e84a50a3e1274369830506f60e04102820b0426086c1c6822b04620e6c11c82410492094412c86e70b3a167c2e085a30a6216641a18335062e0fd41ca829904660f9c1ce828b04760f64121827d049609d4129826d04b60994131825d077e0f2c12a832b066209341d884290856091419283a5063e14f429d86b10d2a04b409a81128dcf002400a8003001e001c00980050942151c013804d059e0af436781a508120cb41e3825d04aa093412286e70b7e168436e8343066a0a241fa83e505320a5c1f383f305160a8c1ec82ad056209f430a8275080a09b437283c50646096c1d4825304951b9e000800b001e001c00984950a8a125c24d850d002e0c7415f83170ce20e540818233026a0e74095823b074a090c12583b104a6096c1df83c5065609b41e6842908560f4c198831f064a0ccc29e853b0d22154c34746e38012005400380130a8e013415e828507b60a2c19a83e70b860a641fa83428daf00040058003001e00142478491092612541fd84a1092e126c254850d004e06a417a82fd060e0c740f981f506ea07dc0fd82cf0d9e06940d382d70812067c36d822f073208dc36b82a7055a0ac415c86070976185426d84ed080e101437183170dca0c8c1d3824904a20964370828907ca0a5c373832d0dde09fc13b826f078e097412a824d075608ec1ce8233072a1bb425286d3060a0e341bd821b0702084c10582048ddf002400a8003000e004c002841f0a8e013415e86cf034a102414283db05160cd41f385c30532196c1fa83428ddb0004005848f0922124c2018497093612a40d482f505fa0c1c0f986cf05ae067c112821d042a083410383830dda131426382fb060a0dcc1be837703fa07e2376c0010016123c2488493092e126c2548017003e06a417a82fd060e07cc0fa837503ee07ec0ff837f057e0b1c36781a5034e0b5c0cf86e90dd60c341c2820b0426086c1c683130a1613a4330810102f604d40c98125031219a427286848dd7004400b81a9057e1b3c0d382d7033e138426a84c90cea1984093813502011ba6000800b001e123c2488493092e126c254801703520bd417e830703e607d41ba81f703f60afc36782d7033e0c14338837b02720e040ae838702960c3426486608dcf002400a8003000a107c02686cf034a10242e085d90cb60d141a183f907e51b96000800b0006003c0038013091e12541fd840f0942107c2018547002e00b415f86210c3e105c20d82d50bf2186c035808500b51b8e000800b00120054001800f000e004c002849507f6103c250841f0806) (ReplayFast.packedGroup 4 0x12842a285470a9214340d4831d0d9e069416b8409033e1b6c1178399046e08fc123824f04ae1b5c19e85ad0ad615b41968333066a0f0413483cf04f60f5c14486e3053211a425d860701e60a9c07f86d501da09f437286d906451b46000800b00120054001800f000e004c0028495094215142a385490a1a009c18e82cf0d9e069420486db045e0e6411b823f048e093c12b86d7067a16b42b5856d065a0ccc19a83c104d20f3c13d83d705121b8c14c86d10dd2185437282ad06461b5413e86d88ddb00040058009002a000c00780070026125425085450a8e1524286831d0d9e06940d386d7067a16b42d5856b0ada0cb418b8333066a1b8c14c8293051a0f6c13f83d304da0f1412d82530496090c11d839d04660e5427684070dd91ba600480150006003c0038013000a128420f85470a92009c16786cf034a069c20486d7067a171403c808f01ae021405880e700ce027407286590c2a136c32d46d18002002c00480150006003c0038013092a12842a285470a92143418e86d7067a177c2d685ab0ad615b4196831706660cd4371829905260a341ed827f04ee0f4c137826d078e0f1412e825b04aa094c126824b048a090c11e823b073e0e7411a8233072e1b4437486e506451b8e0048015000e004c2a4804d057a1b5c19e85c50bbe))) (q (ReplayFast.packedGroup 2 0x126c254850d05ea0bf4183831d03e607d41ba81f703f61b5c19e85ad0b5615ac2b6832d062e0ccc19a86e305320a4c14683db04fe0f4c13683c504b6094c125824304760e741198395094a1b4c182838d06f6086c1c0821304160812368c6ed0da11b6e000800b00120054001800f000e004c002849507f6) (q (ReplayFast.packedGroup 1 0x1b5c20282c90dba181425d80990c0e02c404446d78dae1b6c36846d78002002c00480150006003c0038013091e12442498495094215142a38549092e) (ReplayFast.packedGroup 0 0x2001c00283fb086210b401081a90d9e069416b8409033e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x10000100000001040000000001200008100001081000000820401801261000260 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000100000001040000000001200008100001081000000820401801261000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x7c0d482f505fa0c1c0f981f506ea07dc0fd81ff06fe080c104821104320b1c36781a5034e0b5c0cf82230716086c1898213041608141c28381061a0dec27084d5060a19d42858127030204d40c9810b030e1a1427286688dbb00040058003001e001c0098005091e12541fd840f0942107c2a3854f005a06a436781a505ae10240cf86db08da188430f841b05aa186c192805b011a148c28c808501620cac18f8071015211c421786070972192236dc0010016002400a8003001e001c0098005091e12541fd840f0942107c2a385490a1a00b418e86cf034a102436b822f073208dc36d86dd0c0e01c406982a7010a039c151805b00ce039414f8659053216f432d84670dce09641288249074e0c8c310861f08360b5430d46dd8002002c00480150006003c0038013000a123c24a83fb081e128420f85470a921434013802d03520c7416786cf034a0b5c204819f0dae08bc1cc82370976130436e86d50c2a01d404e82ad010a02c4151806701260a7c32c82990b7a196c23386e704b2094412483a70646188430f841b05aa186a373c0010016002400a8003001e001c00984a10a8e152424b849b0a1e1444289801f03520b1c36781a705ae067c130826904e209e437282870dce0cd437186d9068a177c2ec85d7067a0cb41f383c3051609ac1ec827304fa09ec13a83d707960a2419883e507da0d042bb857f0cde049409a8103020a19c42e385cb0ce51b8e00380130a921b3c0d3829705220a2c370833d07c61b8c1f5857706811b9e0048015000e004c2a486cf034e176c2b68345067a1b641f1829707d61b8c2bb83408dcb001c00985450a8e0a041ea827b066a0f3c2aa83328dc3002400a8003001e001c00984a10a8a151c2d6856b0ada0cb4199833507860f64135827d07a11b56000800b00120054001800f000e004c24a84a1080615142a385490a1a143c18e804d0d9e06940d386d7045e0e6411b84db09da113c20384050daa1964033808500d601fc2fc86d306460e9c124825104b20984134827104f21b841a283f90dbe0a5c148828b0dc60cf42d6856b0ada0cb4199833507860f64135827d07a11b8e00480150006003c0038013094215142a383e505120a0c13e86e3066a168c2aa832d06660f0c1e8826a8dc7002c00a8003001e12842878513003e0b1c1ea83d7050e09ec1f1827307d609ac1e4834107860cc42bf832d0cde16742cf81610d6205e40b946e18002002c00480150006003c00380130942151c2a484970936143c2888513003e06a402682c7057a1b3c16b819f0bbe176c2ec85d70bc60cf419a832d06860f0c1fa826b053209cc1f3827b05160f5c1ec828904fa0f9413a83ed07960d04198857f0cde049409a8103020a19c42e385cb0ce51b7e0058009002a000c0078007002612842a285470a92143c289801f007e0b1c36781a7053e0fcc14c83430b8a170c2e0833d066a0cb41f383c3051609ac1ec827304fa09ec13a83d107ae0f2c199828907be0cc42dc83e507da0d042bf866f032e06740cd86c30b0e0ba4329833a8dab00040058009002a000c007800700260014247849109261254250841f080615142a38549092e126c254850d0a1e144c00f82f505fa0c1c18e81f303ea0dd40fb81fb03fe0dfc10182090422086416386cf034a069c20486d7045e0e6411b85bd0cb6024c15c80b10546025414f85f905321b4c19183a70492094412c826104d209c413c86d50db20d142ef85db0bb2175c19e8335065a0c5c1f383c3051609ac1ec827304fa09ec13a83d107ae09b41e5833305120f1419883e504b60fb41298341049615fc2c483a90cde08e40cb839b033a08c40cd83930d8a0e2c2e983128dab002400a8003001e001c00984a10a8a151c2a4829705220a2c36a833d0b5a15ac2b6832d06660cd41e183d904d609f41e846d580160054001800f000e004c25085470a1e144c00f82c70daa0f9419a828907aa0f5c143827b07c609cc1f5826b07920d041e183310afe0cb4337859d0b3e0584358817902e51b4e000800307f6103c20f802d0c3e0b5436946dd80120054001800f000e004c00284a1083e151c2a48027059e1b3c0d281a70812016c06a808501ce01d404080e30c2a196426d85bd0cb51b6e0008009002a000c0078007002600141fd84a1083e151c2a4802703520b3c36781a5034e0b5c204819f00f2023c06b80ed010a02c407380ff00ce027407280f30cb2181c2de84bb0cb6136c30a46d98002000c00283fb083e009c0d482cf0d9e06940d382d70812067c14e83f307ee0d0c15382ad0572196c30384db0976185236bc0010016000c007848f0922124c24b849b09520bd417e830703e607d41ba81f703f607fc1bf82030412084410c822104520e441118317043613e4109830504160dec10283808dab00040058009002a000c00780070026123c2488493092a12842a28497093612a428682f505fa0c1c18e81f303ea0dd40fb81fb03fe0dfc10182090422086411085c30bb6168c2d085550b4e0cb418b8333072208bc1cc82370da60c8c1d3824904a209641e1826b07a209f4141828907ca0a5c14e83f307ee0d0c2c783448da700040058003001e001c009848f092a0fec20784a1083e151c310861f0832186a368c0070026151c2a4828507b60a2c19a83e70ada0cf2367c1a30341) (ReplayFast.packedGroup 5 0x9dc369834307ea0a641f3828b07b209f413a826d04ca097412a824d0db20c8c1d5823b073a08cc374832d07860f1413583cb04b609cc1e8833104a609ec199824b07ae0ea4144823907ca0e6c1f68231068208ac1c985890afe089418b866f043a13e40cb8215060a0674106837b03360e0436183870b020c32374c00100160054001800f000e004c008848f0922124c24a84030a9e125c24d84a90a1a143c28a801f03520bd417e8307063a07cc0fa837503ee07ec16386cf034e0b5c0cf859d0b3e14bc2988305062e0dec1c98395070208c4112839b043a08e410a83a9041a092c103838704a60e0c186825b06fa138426a867504c607f40938163079607e409a817906620ddc08781730d620dcc35785410a7a0bec29c868c8db300040058003001e001c009848f092a0fec20784a1083e100c2a3854f0a1a143c0168031008a0c7436d846d0dae188430f82db08360b5430d805b010a01ac2fc842f0872192417786d904c60f0c12d832d04a614c4125831704860e4c118839b04720e8c1208249075e09441de86dc8db3001c00980110a8a06a436781a705ae067c13583cb04e60f44198827b06660f5c14483df07ca0cec1f6855b068216242bf85870d8a1ae40b4817902ed1b4e000800b00120054001800f092a1284286831d0b8216fc1968317072608c41cd82390482092412886d3078a096c1de825304960ebc12183a907461b7419146d38016001c00985450a1e144c00f803f009a0b1c15e82a10d9e069c36d846d04da0f3413a83d3066209f419983d90b720a2c1f083e707de0d042bf866f032e06740cd86c30b0e0ba4329833a8dbf00040058009002a000c00780070026001424a84a10806151c2a4850d0a1e009c18e82cf0d9e069420486db08d211b42c786d7053e1b7c1f9829900fe033c06d8343010a034407385c50b8617042df805b0166038419e8335065a0c5c30a83e7080e101414586e70bf20f641c986d304fa08c41918275073609b411c83c50752096c129824a8dab002400a86db08da163c36b808f056202c415180ab0dbd1b5e000800b002a000c00780050022123c2488493092a125c24d84a90a1a143c2898515004e06a417a82fd060e0c740f981f506ea07dc0fd82cf0d9e06940d382d70812067c36b822f073208dc11f8247049e1b6c23482590776094412483ad04820e9c11c83a106460e6c118822b044a087410a820d0dba023c058809d0c2a13b420384050dce0e4c18b859709f2164c182837b070208141c3820b061a084c27084d5043619d41c68127062604d408586848dcf00040058011091e12442498497093612a428785130a2a)) (q (ReplayFast.packedGroup 4 0x1b5c130826904e209e437282870dbe1b8c36a857709da0d0430a82ad05460a7c1f983ed068617142e185c1067a0cd419683e507860a2413583d704f609ca36fc0010016001c009800507f6100c2a7850f004e06a416786cf034a0b5c204819f0db611a42368473089e185403a809d0192021405880d100ca022405986070972192422984510bf11b56000800b00120054001800f000e004c00283fb094215142a385490a1e144c00f80270352013416382cf057a1b3c0d282d70812067c36d84690b1e1b5c130826904e209e437282870dc61b5436f82a3054e0ab415a82b70c0e185425c8407080a1b9c369833d0b6216cc2e285ad0ad615b43708343065a0ccc19a828b07ea0f0c148829907da0a4c1a0828d07b609fc1e983cb066215fc33786c5032e06740cd46d38002002c00480150006003c0038013092a12842a285470a1a0c7402682bd05420a6c36d858f07d20a3436983350b86168c2d0855506860cb418b833307ea0e4c14c82310da20e6c13f823907a609041368249078a094412d83bd04a6092c1d7824307520e8c36e83228da700040058009002a000c00780070026123c2488493092a12842a28497093612a4286850f0a26007c17a82fd060e0c740f981f506ea07dc0fd804d058e0af436781a70db6163c36b83db04fe) (ReplayFast.packedGroup 1 0x480150006003c0038013000a12842a38549004e0b3c36781a5034e102436d84690b1e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x10000100000001080000000001200008100001081000000420401801261000260 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000100000001080000000001200008100001081000000420401801261000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x2905a1)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x80000000000000000000000000000000800000000000000000 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000000000000000000000000000000800000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xcd41f385c305320fd41a146e38002002c0048003001e123c2488493092a0fec2078497093612a428684a709ee14b400f82f505fa0c141838317063a07cc0fa837503ee07ec1bd8381040a082c109821b04460e4c118839b058e1b643018415082209b41e582650662097429e8255063e09341d1824504860eac1d2824b06460e74129823304b60efc1ca83c506560e34196831308be118422e84470c4218f403c808500c11b7e000800b00120054001800f000e004c002848f0922124c24a83fb0a8a151c2a4854f092e126c254850d094e13dc2968017003e009c0d482f505fa0c141838317063a07cc0fa837503ee07ec1bd8381040a082c109821b04460e4c118839b04720904124825104b2013415f82c7059e0af4150829b0d9e06940d382d7081213740cf86db067a0fa4146858f0b160cb430083c300a609ac042827300e201d403f827b0c0e1b5c25d84c1051218541f284ed089e135c36e829f07f20d142ed833507b609fc36f83e707de0d0437183330d660f4c08c83cb026a0cc4092857f0cd91b8e000800b0006003c00380130022152424d84a909ee005c00f81a90086013415f82c7057a0a8414d86cf034e0b5c26e8501033e1b6c19e83e90a961624370827504fa0f641f086d105da156c2e885870d7a04c40ab8177026a05740bc8109027a0584341866909ce1a02370c0010016000c007848f0922124c24a8497093612a428684a709ee005c00f82f505fa0c141838317063a07cc0fa837503ee07ec1bd8381040a082c109821b04460e4c118839b057e0b1c36781a709ba1b64301841104da0f2c1e2833104b615fc129866d0496065c121819d0746066c18f85830d851b7e000800b0006003c00380130022123c2488493092a151424b849b0952143425384f7002e007c0d4804305ea0bf41828307062e0c740f981f506ea07dc0fd837b0702081410582130436088c1c9823107360afc16386cf034e0b5c26e819f0db2180c208828b07be0f64368827d05da156c2e8827507a209b41e58333078a0cc412d82530496090c1d1831f0a7a159433686bd02c205e40bb46dd800e004c00885450a8e152400b801f0352010c15f82c70d9e069c16b84dd033e1b6c19e829907da0f9c1a0828b07be0a1413f86d105da156c36e833507b209f413a83d107960ccc19885890b0e15fc361866d033606740cb46dd8002002c00a8003001e001c009848f0922124c24a8545092e126c254850d094e13dc00b801f05ea0bf41828307062e0c740f981f506ea07dc0fd837b0702081410582130436088c1c9823107360afc16386cf034e137436c8603082216a42aa833307a609b41e583c50662096c2bf82530cda092c0b0824302f20e8c0bb831f0b0a1af2368c01f058e1b6430184150ca20cea36dc0010016002400a8003001e001c0098005091e1244249849507f615142a38497093612a428684a709ee14b400b801f004e06a417a82fd060a0c1c18b831d03e607d41ba81f703f60dec1c082050416084c10d8223072608c41cd823904820924128825904c209a402682bf058e0b3c36781a5034e0b5c20484dd033e16c42d985c50bbe15ac2b68333066a0f3c13d83d705120a3c14a86db0b1e162c1a2832d0c020fe41e18053053e09ac042829907a201c403a829304fa181c14683d909760f6c145861504fe0a44276844f07a60fb41a083cb066215fc33686c5032e06740cd46db8002002c0048015000600142478491002e007c013804d057e0b1c16782bd0d9e06940d3840909ba0d0c1fa83f105320a4c14683db04fe0f4c36d826b07960f44198827d0da20f64234858d05161804148805307da021403a861509da113c1a0857f0cda1b140cb819d03351b6e000800b00120054001800f091e1244249849507f6103c24b849b0952143425384f70a5a007c17a82fd060a0c1c18b831d03e607d41ba81f703f60dec1c082050416084c10d8223072608c41cd8239048209241288259058e1b64301841504c60f0c12d832d04a6117c2c6824b068a0ea41fb83230562188236cc0010016002400a8003001e001c0098005091e1244249849507f6103c2a28497093612a428684a709ee009c0d482f505fa0c141838317063a07cc0fa837503ee07ec1bd8381040a082c109821b04460e4c118839b04720b3c36781a5034e0b5c204819f00da025c0758085016203fc0298089011e03e4300860708be162c2c6845b0976187c30a832309da113c26b83a90496094c12d826304d609cc13d86d305321b541a186d705121b642b586d1066609f41e846d98002002c00480150006003c0038013002215142a38549093612a427b8017003e013415f82c70d9e069c26e8501067a0f9c1f2828b052e0fb41f9834107f20d142ed833507b209f413a83d107960ccc19885890a9615fc3368125029a065c09a815d033a042409e819b0d061b142e986808daf001c00985450a8e0a0c1eb827d066a0f442aa83328dab002400a8007002600442a38549002e007c15f82c70d9e069c26e85010b8a170c19e833507ce0f5c145828907b20f9413e83ed04ea0d041e585bb066215fc2db866d0d9605340ae81488da7002400a804d057a0a7c1fa83f90686178c1a246d18012005400380130a8e01342e285df0ada0d0c1a2833507f20f641f9828b052e0a42367c1a30341) (ReplayFast.packedGroup 5 0x102c1ce8615047601d404e83ab010a02c41918053011e180422f86208db7000400580090006003c2478491092612541fd83fd081e125c24d84a90a1a129c27b852d002e007400f803905ea0bf41828307062e0c740f981f506ea07dc0fd837b0702081410582130436088c1c98231073608e4120824904a2096415f82c70d9e069c26e86d90c06105420886e50db619b433482e309ce147c16286e304c60f0c12d832d04a60ed422f845d0496090c1d483a306460c7c310852701960ca406880bf0c651b6e000800b0012000c00780050022123c2488493092a0fec2078497093612a428684a709ee14b400b801f004e06a417a82fd060a0c1c18b831d03e607d41ba81f703f60dec1c082050416084c10d8223072608c41cd8239048209241288259057e0b1c16786cf034a069c16b8409033e1b643018415080204940a68187032e04d40ae8193033a042408c811f027a05240c0819b0db6098c1e1825b065a094c22f824b04860ea411d8323073a1884119808f01da0e5405880ff044a0e3404e80f3043a181c10a84bb041a18541c38407061a0c4c27084eb09aa19d236dc0010016002400a8003001e001c00980050a92153c254850d0a5a009c02682cf057a1b3c0d284090db60cf436f86e504d60f2c139833104f61b5c14483e5052e1b8435985c30bb60d0c1fa83f305460fe415682b7068a11a4236858d0c2a0cb422786dc8dc300040038013000a00441fd80270352013416782bd0d9e06940d382d70812067c36f85550a961b84369834307ea0fcc1f682a306820a9c156844f0c0e12ec30a46d380221b3c0d385010dbe16e42db86ca8dc300040058009002a000c0078011093612a427b852d008e1b3c0d281a709ba140436d86df0dca0bc42c4857f0dc21a0c362832d09c6163434086d30ba60a6436a86c88dcb000400480150006003c0038013000a00441fd85450a8e152429680270352013416782bd05420a6c36781a5034e0b5c2048501033e1b6c19e83e90dbe1b9413f827704de09d41e9827d066615542a5833507b20a2c1f083e705320fbc14f83f50da60a8c1a1846908da163415382ad056e16e4368832d0c0e18542ad83c7096213b4227840704ba0d0412a824d048a1b9c0a6815d0276052433e85330d951b9e000800b0006003c24784910926125424b849b0952143425384f7002e007c17a82fd060a0c1c18b831d03e607d41ba81f703f60dec1c082050416084c10d82bf058e1b3c0d384dd0db2180c208866d0cd215e4273831f06260e941c6839d04660e52372c009002a001c00985470a92013415e82a105361b6c19e83e9051a1b7c14283db0516)) (q (ReplayFast.packedGroup 2 0x3c002848f0922124c24a83fb081e125c24d84a90a1a129c27b801f004e0bd417e8305060e0c5c18e81f303ea0dd40fb81fb06f60e0416382cf0d9e06940d384090db2180c20a84010dca09b4132825d04aa0934122823d073e08d41cb86db09da13d4279830d070e083410a821d044a0e3c1ca83130466) (ReplayFast.packedGroup 0 0x400580090006)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x10000100000001000000000002200008100001081000000020401801251000220 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000100000001000000000002200008100001081000000020401801251000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x184a3001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x2000000000000000000000000000000020000000 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x17042df85bb065a1ba418b8587072608c41cd82390dde1b0c3768133094a04d408186708ddf0004003801307f6103c2a7857f0af20cc41e683c504b6094c125824307520e8c191831f0c4210bc20b86488ddb005c00f82bf058e1b0c337819b033a065a375c0010016002400a800f0022125c24d801f03520b1c36781a705ae067c2ed85d90bae178c1a1847f08fa0d0419d85770ab6174437485890b0e1af40988177026a05e4081810502d219c436384c7094a171c2f086728dd30004005800f000e004c2a2854f092e126c254850d002e007c15f82c706661acc1e9811902ce0f2c09a8179066204940b6857f0cde129433846e78002002c0048015001e001c00985450a8e125c24d8017003e013415f82c70d9e069c2d885b30b8a177c2d685ab0ad615b4370834306660cd413e858f08fe0f641a2828b07f20a4414f83ed05320d041498577051a0f6c13f83d307960cc42bf86c50266066c09a819d0206065c33884a50cdd1b7e000800b001200540078007002615142a38549092e126c00b801f009a0afc16382bd0d9e069c1fa829905260a3436f8487090a1b9c19e85b10b6616b42d5856b0ada1b84199833504fa0f6c1ec827f05160f4c14883cb07da0cc41a0857f0aee1b14099819b026a067408181970ce2129433746e78002002c0048015001e001c0098011091e1244249849507f6103c2a28547092e126c254850d002e007c0d4803105ea0bf4183830d063a07cc0fa837503ee07ec0ff837f070a082c109821b04460afc16386cf034e0b5c0cf83e705160a1413f86e504fa0a0c1ec828907be0cd41f2833b0b52168c2d08555052e0fb42ad832d062e0ccc1f9834107260f4c1518577046209b41e582b107360f14198823904b615fc129824b07520c8c31082db0d7604c40bb813502f2040c0b08671094a19ba372c0010016001c0098011081e15142a3850d002e007c0d4800d057e0b1c36781a705ae067c13a83d107960ccc19885550a960cd41eb828907be0f9419d83ed0ab60d042bb857f0b12161c361815b02d2066c0ae8179033a04fc0a38177032e1ad435c866d0ac6147434546df8002002c0048015000e004c008848f0922124c24a83fb081e15142a38549092e126c254850d002e00b40d4803105ea0bf4183830d063a07cc0fa837503ee07ec0ff837f070a082c109821b0446013415f86cf05ae067c36a86df04fa09d437083d104da0f2c19e83330662155419a83d705120f7c1f2829707e60a8c1fc82b1068a17642eb832d062e0f141c9825b0462094c1cd824b047209041d483af0646188430f82db08360b5430d832500b617342e78517010a1a6403581130bf204d421c81310676156c35d46e38002002c001800f091e12442498495092e126c254850d05ea0bf4183830d063a07cc0fa837503ee07ec131825b04a6092c121823b073a08cc37183170a6213e4196830507860dec12c838104a20e1c124820d0482085411c821d07360894118822a8dc700040058003001e123c2488493092a125c24d84a90a1a0bd417e8307061a0c740f981f506ea07dc0fd81ff06fe0e1410582130436088c1c98395046208941cd821d04720854120820d04920e1c128838104b20dec1e183050a5e0cb2370c0010016002400a80070026123c2488493092a151424b849b0952143417a82fd060e0c3418e81f303ea0dd40fb81fb03fe0dfc1c2820b0426086c11185ad0b5615ac196831706660e4c1e8823104d60e6c1e1823904b2090412882488dbf002400a800700261524026829107ce0a5c19e83f30bbe0fe41a246d58012005400380130a8e152402686d5067a177c2b68345066a0fe41ec83f305160a5c14846d587ce0a2c36a46dd8002002c00480150006001c009848f0922124c24a83fb081e151c2a484a90a1a007c183830d063a013416382bd0c0601b404b80850162014c047860108be162c2c6845b0c3e0c8c369833d0db20e041c3820d042a0874112822b04620e6c11c83a90496094c12d826304d609cc13d86db066a170c36b834304fa0fd436a829907ce0a2a36dc0010016002400a84950a1a0c7402683d705120f9414b86db0686178c2df8345062e0fe41ca829f04660a641ce83e704760a2c1d583d9049a09f412a827504ba09b413246db8002002c0048015092a143418e804d057a0fd41f9829907f20f9c1a2828b0bae0f6418b827d072a09d4119826d073a099411d825d0756095412646d98002002c001800f091e124424b849b05ea0bf40f981f506ea07dc0fd820106f60de418284a706051b5e000800b001200540038013091e124424984950a8a125c24d84a90a1a0bd417e8307061a0c740f981f506ea07dc0fd81ff06fe0e1410582130436088c2d08555062e0ccc1c983d1046209ac1cd82630472096c1d4825304951b560048015000e004c2a3804d05060f64144833507ca176c14b834507f20fca369c0010016002400a80070026123c2488493092a15142a38497093612a428682f505fa0c1c186831d03e607d41ba81f703f607fc1bf83850416084c10d8223009a17142ef85ab0ad615b41a18345062e0ccc19a83f907260fcc118829707360a4411c828b07520f64125827d04a60f4412d826b04c51b460048015000e004c2a4804d057a0a8414d829307d20a6419e83f50b8a0d0a367c1a30341) (ReplayFast.packedGroup 6 0xa3436a8487090a1634371826b04e609ec37383350b4616842b68555065a0c5c19e8333072a0f9c119828b073a0a1411d827f04860f4c125826d04a60f1412d46e78002002c0048015000e004c24a85450a92143418e83db04fe1b6c19e85ad0b5615ac196831706660e541e9823304da0e741e2823b04b6090c129824a8db70f9c14586e507b209f236ac0010016002400a8003000e004c24a83fb081e151c2a4850d063a1b5413e827504da099412e8255049a1b6c19a83d5050e1b9c1a285df0bb2175c19e8317072a08cc1ce823b04860eac125832304a6096c13183c504d60cb4139845f04f618841eb82b105120a8c1f283f3052d1b9e00380130a9201341fc83f3052e1b9c37186e104d60cf413983e504f60a241eb46e78002002400a8003000e004c1fd840f0a8a152422f858b0dce0cf42b586d306660c8c1e7862104f60ac41eb83f705120fc414a828e8dcf00041fd840f07ca0f8c144829507ae0fc413d83f704e60ac4135862104c60c8c12d83a904a6092a36dc0010016002400a8007002612542a2850d063a16842aa831706660e541e8823304d60e74131823b04b6090c129824a8da300040058009002a000c0038013091e12441fd840f0a8a151c2a4804d0da21b6c2c584810c02014c04280790c420c8c1d4824b04a6096c373826d04ea09f4375832d0de60a3437883350ada1554374833d06660fe41e9829f04fe0a6414283e705151bc6000800b000e004c24a85450a92143418e804d07b20f6c145827f04ee0f4c1378333078e15ac12e833d04aa0f9c126829907560a7c11d83f9073a1bc41198395062d1bce0048015000e004c2a4804d057a0a8414d829307d20a6419e829f0bbe0fe41a246eb8012005400380130a8e152402685d90b5a168c1a2833d066a0fe41ec829f05160a641f346e78002002c001800f092a143418e8265078a097419682550a62093418b83ab072a08ec1ce82328db700040058009002a000c0038013092a0fec20785470a92143418e804d0686178c2e285c30b8216fc1a2833d066a0c5c1fc8395053e08cc14c839d07ce08ec145824307b2092c13e825304ea096c1368263078a09ac196827308be09ec1eb86db05120c8c1f28621052e0ac41fb829c8da300040058009002a000c00380130022123c248849507f6103c2a285470a1a005c014802d005e00ec18e82bf0d9e069c242858f0b1a122436883430c020a342e185c10b7e16d4029808701ba0cd41968317010a02c407383db072a01e405080d504fe08cc13b839d04de08ec1e3824304ba092c12a8253049a096c12283ab078a0e94191826d079a0c7c310861d04ea0f4c198853d05ca0b5413e83330c360f642dc82d90c460f8436582d1067605242b1856502ba054c34846dd8002002c00480150006003c0038013091e124424984950a8e152424b849b0952143417a82fd060e0c3418e81f303ea0dd40fb81fb03fe0dfc1c2820b0426086c111804d057a0a8414d86dd0942128c20f86e304d609cc13d86df0dce0cf41f4828d0dd60f9c145828504fe1bcc18b839304620e6c11c86ed090e12142c783430b860cd41ec827d04ea1b94136829f05460ac415a86ee8de7002400a80070026151c02685bf0b421bc41a1833507f211fc23e83d9053e09f437246ed8002002c0048015001e001c009801107f6103c2a28547092e126c00b801f035200c402682bf058e1b3c0d382d7033e090412486ed068a0fe414f86f3066a16a42e185a30b4215541a1832d066611fc23e83d107a609f413683cb05060f14198828907be096c1f2833b04a60a5c1f6855b04960a741a083a907ee15dc2bf83230562188416d86bb026205dc09a81790206058433884a50cdd1bce004801507ae0f64144827d07ca09d414b826d053a0fdc15886f306460ea4125825304b60f1419685c1068611fc23e86e48de700040058009000e004c247849507f6103c2a38549002e00b415f86210c3e106c16a861b00b6035404280e700d6038c2fc8659087211fc37246ed8002002400a800700260ff42078547007201342ed85d90bc60cd4196834307b211fc23e848304fa1b9413a829f04da0f2c15183f9078a0cc415882b3056a096c37683b505c614fc31b83288dd700040058009002a001c009848f0922124c24a8547092e126c254850d05ea0bf4183830d063a07cc0fa837503ee07ec0ff837f070a082c109821b0446013415e82a105320fbc14f82a307f20ac415a86e9066a1bac13e827504da0f2c19886f1062e0e4c118839b04721bbc37683450afe178c1a0847f06851bc600480150b7e175c1a1858f06891bb60008009002a0fec207801f005a06a401882c70d9e0b5c0cf82410dde0d142ec832d078a096c129824b075e0ea419186210c3e0b6c20d82d5064a145c2e785cd0d5a1a64096813502251bbe000800b001200540038013091e12541fd840f0a8e153c00b802d057e163c24683430b820cb41e2825b04a6092c1d483230c42187c20d82d50c36016c042806b0bf210bc20b86488dd3002400a85c30bb60d0c2c783448dd700040058009002a003c24784910926125424b849b0952143417a82fd060e0c3418e81f303ea0dd40fb81fb03fe0dfc1c2820b0426086c11186cf034e0f6c1ec827f07c209dc3758345090e12142c7848d06820cec1a185770b86)) (q (ReplayFast.packedGroup 4 0x1b960008007002600141fd85490d9e069420486d90c0e03cc15380ff054603b414f86e3053209ac139827b0dba0cf41f38487090a1b9236ec001001200540038013000a0fec2a285470d9e069420486d90c0e03cc15380ff054603b4371826b0b8a177c2b5856d06660cd41e8827d07b20a2c1488297053a0fcc1fb83430b1e0d1236cc1a90d9e0b5c0cf86d9097212dc36e46d98002002400a8007002600141fd85450a8e15240d486cf034a0b5c204819f0916110c260860701e60a9c07f82a301da0a7c14c86d7066a1b8c135827304f60f5c14486db067a177c2b5834506660fdc1e8829d04fa0a5c1ec829105151b6e00480150db60f9423f8297053a0fcc1fb83430bc60d12371c00100160024001800f092612541fd840f09521434183830d063a098c371825b08be128422d82530db2187c125838106460e1c1d4820d047208541cd821d046208ac11246d78002002400a8003000e004c1fd840f0a8a15242ed856d0aaa0d1419e833307ee0a7414b83e505120a0c13e83d10dae09ac19186e308be116c30f46dd8002002c0048015000e004c24984950a8a151c2a484a90a1a0c1c186831d009a0af436e84150806104436c8381070e083410a821d044a08ac118839b04720904124825104b20984134827104f21b441fa82990526) (q (ReplayFast.packedGroup 2 0x3b4371826b04e609ec36e85c30dae163c2c683430c02128c20f84030dbd1b7600380130a8e0cd40008009002a001c009800507f6152436781a508121b6430380f3054e03fc15180ed053e1b8c14c826b04e609ec36e833d07ce0a2c1eb83d9051209f41f28297053a0fcc1fb86e50db60d1423e85e30685) (ReplayFast.packedGroup 1 0x2002c00480150006003c002848f09220fec36781a508121b64303807101e60a9c04280ff00a6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x10000100000001000000001000200008200001081000000020401811241000260 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000100000001000000001000200008200001081000000020401811241000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x1b8c12d825304951ba6000800b001200540038013000a0044248849307fa108c23b84750a8a151c2a4801d004600fc375819f034606940d384090dfe1b7403c808f01960ac404280b101a20a8c028805700b2017c0308099014a02e405f80c1053e181414c82e90896114421886f105161b4c2c784830c1a138c30582cb0c220b1436d814d02c205740bc813702d605cc0bb86e90db20a241ef86fd06760cd42ad83d90d7a09f42e883d1068a0ccc1fb856b053a0cf414b83e48dd3000c00786cf09421bac0cf826b0dd21b9419646d38002002c0048003000a12441fe840f003a00d401b86cf083e1bac0d181a5034e102437f86d109121b4c16285ff0dae0b8436a84d905be18d420e86368dff0024001800f000e004c21184750a8e152436784a1090a11f421f86590c0a019c042806e8de3002400a80070026152414883e7052e0cf414e85c50bbe1bc237ec009002a001c00985490b86176c2b6833d07ca0a5c378829c8def09d437b827d05161bd237cc009002a001c009842308ea151c2a4803f009a0af4150829b0dd6068c0d382a307f20a94158860505d210fc37c858f068a177c2ed833d066a0fa414683db04fe1b7419183a90496094c12d83c504da09d413e83d905160f9c1f783410aee1bea36ec00100060fec2078401082600c4367841f0c42187c36e82db0836016c315808500f51bee003801300221514375819f0346069c13a83d304fa0ccc1ec858907c21b0c19d81690ab617440bc81770d791be6000800b00120054001800f092e126c02682bd05421b3c25186eb034606940d386d10baa1bbc19183a90496094c12d83c504da09d413e86f505161bdc14c83ef07ea0d041a185770b7e16ec3618133033604d40ce8103032e19c425286da8def001c00985450a8e152414983e7051a0cf42b5856d06660cd41e983db04fd1bd600380130a8a151c14283d904fe0cd41e9855506651bce0048015001e001c009842308ea15142a38549003e00fc02682c7057a1bac0d181a70b3a167c2e085d90b5a168c19e833507ca0a5c14e86f3068a163c1a183f307ea0a8c14c83ed054a0f9c1a08605051615dc17483d904fa09d41e883cb06660cc42c486b10d8605cc0bc81688de7001c009842308ea151400f803f009a0b1c37581a3034e0fdc1fc82a5053e181414c83ed05d20f9c1a0828b0aee0f6413e827507a20f2c19983310b121ac4361817302f205a2378c0010012005400183fb081e100420980310d9e107c37783f30686163c1a283f70562188430f86dd05b6106c02d862b010a01ea377c00100060fec2078401082600c402686cf083e0a8c1fc82b1068a188430f86dd090a0b6c20d805b0c56021403d46ed8002002c00a8003001e123c2488493092a104c211847708ea125c24d84a90a1a007400f82f505fa0c1c18e81f303ea0dd40fb81fb058e1b3c25086eb034606940d3826b0792098c1e1833104b60ef419682530b3a167c297853104960c1418b824307520dec11d83a306460e041ce831f040a08cc29e820b072a1ac41098173043605e41c681610db6139c28f82c506260cac223861100b2026c04280b100f2023436e46eb83520b5c0d046e98002002c00a800f092a143400f831d058e16742cf86df0d6208c4198839b079208e4130824104b2094412446e58002002c008848f0922124c24a84010826125c24d84a90a1a005c00f82f505fa0c1c18e81f3057e0b1c370822f073208dc11f8247049e095c1e183c104b20f2412883310492090411c83a107360c7c118822b044a087410a820d040e0e0c37286e703fa07e41bb837305f6134c33246e78002002c001800f092612a4183820106fa0e04182820509f2082c18b82130726088c10d46e58002002c001800f000a00441fd8401092e005c00f800d057e0b1c36784a3099a198c29b86668dc700040058003001e1254286831d0d9e1284370822f073208dc1d383a9049208e4128839b04b208c41e186df06591b86000800b0006003c24784910926125c24d84a905ea0bf418381f303ea0dd40fb81fb03fe0dfc10182090422086411082290722088c18b821b09f2084c182820b06f608141c046d9850609f436c46df8002002c001800f091e12442498497093612a417a82fd060e07cc0fa837503ee07ec2978531060a0c5c1bd83930702088c102821b0426082a36ec0010016000c00780070026123c24a83fb081e151c01686cf0942107c310861f08360b5430d46db802e007c15f82c70cde13bc33546d9800e004c2a2854704e60f4413d833307ae155419a46d78002002c248842308ee11d4011805100b217f416586128dab1b5436b863e8da7000400580070026124424983fd084611dc23a854900461b4c36c860d09c6182c16586108db3001c00985450a9215bc32a46d7882600e417186408dab00040058003001e001c0098491092a152401986cf09420b7431746d38002002c001800f000e004c24884950a9200cc01a80370d9e128416f86d305ba18c4170841d0c751b4e000800307fa103c209803700721b3c20f863305c6190c17086388da30024001800f000e004c2a385490d9e128432c865f00ce021404146cf8002002c00480150006123c2488401084611d400f82c70c0601b406280eb010a034407f8053016a03f430086050b16163421f84510cbd) (ReplayFast.packedGroup 5 0xe418e804d057a0a84367841f0dc208bc1cc82370de61ba417183a70df2092437b829907de0a7c1a082a30afe15ec15983310c6e0f3419483c504b60ed2377c009002a000c00780070026152436784a10de61ba437783230dfa0cb42e085ad0dce0cf414c83e50dee0fb41e583410afe0cc2377c0070026152437f86f30dd21bbc14f82990dee1bc41e5828b06621b942bf833d06820fb41f246fd8dfa0a2c37c82750dea09f237cc00100161254209850d063a1b8411783990dd209b41e583c50662096c29e8253063e092c1d483a08dcb001c00985450a8e15ac2b68333066a0f441ec827c8dfb002400a80070026152437986e905221bf419e85c50dce0a641f686f706820f2c2bf83308dcf002400a804d057a0a7c1fa83f90686163c1a246fd8002002c0048015000e004c24a84130a8e143418e804d057a0a8414d86e1045e0e6437986e907d20f9c146829907de0a7c1fa834107f215fc2bc834506620c7c2c783a106860ea42e1824b066a094c1ed825b04fe0f1413b83cc8dd7002400a80070026151c2a4804d057a0a8414d85df0bb60cf419a83e9051a0f6a374c6f30dd20c8c371826b0db21bac14446f38012000c00780070026108c23a85470a921b3c250848708fe114432c860500ce021403746eb8002002c00480150006003c0038013091e12442498495084611d42a38549092e126c254850d003e00fc17a82fd060e0c740f981f506ea07dc0fd804d058e0af4150829b0d9e1284375819f034606940d386ff0de60cb437e86e705320fbc372829f0682177c2ed85d705461be42bb833d066a0c5c152823907d218141cd828d05d208c41ed839304fe088c37d821b0796084c198820b040a0e041bd8305094a171c2e586db0ce6049409a81048dcf001c00980110a8a151c2a486eb033e1bfc14986f707ce0cf42b5856d06660cd41e8827d07b20f8419d855b0dcd1b96000800b00120054001800f084611d424b849b007e013415e82a10d9e128c37581a3034a069c14c83ef053e0fd41a082a307f215dc15283450c0a163c17483430b7e16ec3618133033604d40ce8103032e19c425286da8dfb0044375819f0dfe0a2c1ef833b0ab61b9c13a86f504f91b9e000800b002a123c2488493092a10042098497093612a42868017003e00f417a82fd060e0c740f982bf058e1b8411783990dd6067c0d181a5034e1bfc13683cb078a0cc412d825304960ea411c83a107360c7c11885630456089410e8215041a081c1c186e703fa07e41bb837305f6199c091816b02fe065409a81790326067408b8161031a066436d86ad0d76129428f85dd05ce159c35346e384c6)) (q (ReplayFast.packedGroup 3 0x9841e1832d0bb216b436f8345067a08c41fb839b053a08e437682970db20f9414446e18002002c0048003000e12541fe840f0826108c23a850d00720c74367841f0dc208bc1cc8237047e091c37f86f30dd20b8c37786e306461b7403c808f0196021405880d100a2015c02c805f00c2026405280b9017e0304302844b08621b4c24182510766092412083a1063e149c31b83288ddf002400a8003001e001c00985490d9e128437f86f30dd209ac36c82890dde17542ef85d90dd61b4419e832d04fe120c1f282770df20c8c36e82b105460a7c14c83ed0dee0d041e5857f06611be6000800b000612541fe840f0a1a) (q (ReplayFast.packedGroup 1 0x1b3c25086ff0de61bbc37183230dba01e404780cb0562021405880d100a2015c02c805f00c2026405280b9017e0304302844b08621b4c2c786e104b2) (ReplayFast.packedGroup 0 0x10016002400a8003001e001c0098495084611d42a4850d063a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x10000100000001000000001000200408200001081000000020401821241000260 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000100000001000000001000200408200001081000000020401821241000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (q (ReplayFast.packedGroup 5 0x7fc1bf82030412084410c8221057e0b1c36784a1083e1b440cf81a3096e06940d384090c0e01c404480c701e6021405880d101fe015c02c8067013202e4076860508961b5430f86d306461224173865909061834271860b0596184416286d70db609b436c8317072208bc1cc8237074e09241288259078a0f0c12d83cb04a60ed4198824b065214fc1d4851d0cd608e40b0839b02f208c40b986dd0d591b66000800b00120054001800f000e004c002848f0922124c24a83fb081e151c24b849b0952143417a82fd060e0c740f981f506ea07dc0fd86cf0942107c368819f034612dc0d284090c0e03cc07f80ed0daa187c19185a10a6213e436c8335065a0c14144837b07ae0e0413d820504e6082c13582130786086c12c822304a208a4124822f074e08dc1cc46dd8002002c001800f000a123c2488493092a0fec20784010826125c24d84a90a1a0bd417e8307063a07cc0fa837503ee07ec0ff837f04060824108821904421b3c250841f0da2067c0d184b7034a102430380f301fe03b436a861f06461b6c1c88393045e088c1cc821b046e0e8410983a7063e082c124820504a20e0412c820106f607f418281f90a5e0ddc196837307860bec1e5853706611b6e0008009002a001c009800507f6151c2a486d1033e068c25b81a50812181c15386d50da6122413a827d05060a2436d83350bb615b41a2833d07ee0f9414e82968db700040038013000a0fec2a285490da2067c0d184b7034a102430382a705460a7c14c8293051a0f6c1ec827f05160f4c1f383330ad60cf236cc001001200540038013000a0fec2a486d1033e068c25b81a50812181c15386d50da612242eb85ab068a0cf41fb83e5053a0a5a36bc00100160024001800f000e004c002849109260fec1fe840f084611dc23a85470a92008c01a803d0d9e128420f86d1033e068c25b81a5034e102430380710112031c04280b101a2015c02c806300ce026405c80bf0c0a112c36a86d309120b9c323865909061834271860b0596184421082df0c691b56000800b0006003c0038013000a123c24a83fb081e10042a3802d0d9e128420f86d1033e068c25b81a50812181c03880f3010a03fc027805b01da17ec16a861908361882369c0010016000c0038005091e0fec20784010826108c23a802f00621b3c20f86d1033e068c25b84bd034a10243038071011203cc04280b101fe013c02e8099014603b42fd860505b210fc218861f0c4a0b6c31446d183520b5c0d046cf8002002c00480150006123c2488401084611d400f82c70c0601b406280eb010a034407f8053016a03f430086050b16163421f84510cbd) (ReplayFast.packedGroup 3 0x2002c00480150006003c0038013000a123c2488493092a0fec20785470a92125c24d84a90a1a0bd417e8307063a07cc0fa837503ee07ec36784a1083e1b440cf81a3096e0694204860701e60a9c07f80ed0daa187c369832309121b6418b86d7065a17642d685a30a5e0d1419e8335060a0fdc1bd829d07020a5c10283e504160a2410983d7043609ec1118273072609ac11882630736096c11c825304960ea236bc00100160024001800f000e004c002848f0922124c24a83fb07fa103c211847708ea151c2a48497093612a42868017003a007c011803d05ea0bf4183831d03e607d41ba81f703f6))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x10000000000001000000001000200408200001081000000020401821241008260 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000000001000000001000200408200001081000000020401821241008260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x1b8c3688125029a065c09a815d033a04640cd86d30d9e09cc13d86e905121b6c36e86df0c0a01bc15280850546019c14f86e70dca0d042bb833d0d660f942a58589052e1b6436183f30b6a154c1a1847d0dad1b6e211847505321b6c14f845105460a9430246cf8002002c00a8003001e123c2488493092a100424b849b0952143400f82f505fa0c1c18e81f3058e1b3c25086d5033e068c26284c7034a069c17d830506e60ddc0fc81fd06fa0e0c103820d042a0874112822b04620e6c11c82410492094412c82610dc61b440b0817902e609ac1e483c306620cb42ce859f0d611b6e000800b000e004c21184750a9e12a4286803f009a0af415086d5034606940d386e30da204940cb8135033a04640cd86d305320fbc14f83f506820a8c1fc8577054a1b8430286b305d2162436146dd800e004c2a386d3066a0a4c1f086dc8da700040058009002a000c007849709361b3c25186d5033e068c26381a5034e1b8c3688125026a040c2d185a10ce11b8e21184750dc609cc13d86e905121b4c30284510db61b7a369c0070026151c2a4806f01320a9404280b10546019c047829f0dce0a64372829306820a34369827704fe0a141ed828b066a0f9c2b6833c8dd3001c00985450a8e0a0c1eb827d066a0f442aa83328dcb1b9414746e78012000c00780070026151c2a486cf0942121c23f86588da70004005848f0922124c24a84010826125c24d84a90a1a0bd417e8307063a07cc36a819f0a2e131426382fb060a0dcc1bb81f903fa0df41c18207041a085410e8225045608c41cd857f0af20cc418f83cd0746099412e8255049a1b4a372c007002615241f583ed053a0fcc1f283f70dc20cf236fc03f0daa067c26885570dbe0ba421f86bd06751b7e0058499093a007c16386d5034606940d381770dbe05e427f850302c219a2371c0010016123c2488493092a10042098497093612a428682f505fa0c1c18e81f30daa067c26284c705f60c141b9837703f207f41be8383040e083410a821d044a08ac118839b04720904124825104b2098413583c904c60cc412d853d04a60c7c125824307451b6e000800b000e004c24784910926125420085450a8e152424b849b0952143417a82fd060e0c740f986d5033e131426382fb060a0dcc1bb81f903fa0df41c18207041a085410e8225045608c41cd823904820924128825904c209a413882790db60ac4151829f05320a4c1f086e3066615542b58335067a0f541f383dd07be0f941eb83ed04f60d04139857f07920cc2371c0010016001c009848f0922124c24a84010a8e125c24d84a90a1a0bd417e8307063a07cc36a819f098a131c17d830506e60ddc0fc81fd06fa0e0c103820d042a0874112822b04620e6c11c82410492094412c826104d20f3c13d86e3066a0f5c36e83df07920a4419883ed0afe0d02371c0010016002400a8003001e001c009848f0922124c24a84010a92125c24d84a90a1a0bd417e8307063a07cc36784a10daa067c26284c705f60c141b9837703f207f41be8383040e083410a821d044a08ac118839b04720904124825104b2168c2b6832d067a0f0c1f3826b07be0f44141827c8dbf002c24c849d003e0b1c36a81a3034a069c0ab817702ba05e436c816109e2137c33446db8002002c0038013091e124424984950802104c2a285470a92125c24d84a90a1a0bd417e8307063a07cc02682bd05420a6c36a819f098a131c17d830506e60ddc0fc81fd06fa0e0c103820d042a0874112822b04620e6c36d831f0746090c125825304b6098c135827304f61b7c14c83ef053e0fd41a083f90afe0cc41e5827504fa1b8419e83e907c20a141ec827f066a0f4c2aa83328dc3002400a85c50bbe0d0c2c783448dbf002400a8003001e001c00985450a8e1b3c250829307c20a1413f86dd066a168c2aa832d06660f141e9826c8dbb001c00985450a920f641eb827d07be0f441f383330ad60cf236dc0010016002400a80070026123c2488493092a10042a38549092e126c254850d05ea0bf4183831d03e6013415e82a10daa067c28b84c5098e0bec182837306ee07e40fe837d0706081c1068215043a08941158231073608e4120824904a20964130853d0af20cc41a083c907de09cc149827b07c20a1413f8277079a099412e8255049a1b4c11d839d04660e5418b85ab0b420cf419a83e707be0f5a36cc0010016000c007801107f6125c00686cf09461b540cf84d1098a132c09b813b0cc619f236bc0010016002400a8003001e001c0098011091e124424984950802108c23a85450a8e15242a78497093612a42868499093a007c01f82f505fa0c1c18e81f3058e1b3c25186d5033e068c26284c7034a069c17d830506e60ddc0fc81fd06fa0e0c103820d042a0874112859509fe15cc28183170cd20e54092814d046604d40ae839d020604640a3823b0ce2090c2d685a304960cf419a86b304a6152c12d86b504c60ba4135860504e60a9413d82a307ae0a7c144829907ca0f9c1f683df0682161c19d46d583520b5c0d046d38002000c1fd840f0d9e107c12183ab07620c8c19286210836187a368c00b0932127400f82c70cd613bc33746cf8002002c00480150006123c2488401084611d400f82c70c0601b406280eb010a034407f8053016a03f430086050b16163421f84510cbd) (ReplayFast.packedGroup 2 0x70026108c23a85450a8e1b4c19a86cf04e609ec36d86dd0dbe181415282a30daa1b8c19983d104fa0f641458291052e0a741f983f70dc11b8e00380130ad61b56000800b000e004c008842308ea15242a784a90a1a1b540d181a5034e))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x10000100000001000000001000200808200001081000000020401821241000220 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000100000001000000001000200808200001081000000020401821241000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x190581)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x800000000000000000000000000000008000 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800000000000000000000000000000008000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0xc04305834d062206dc1ab81bb06aa0d440df81bc8dab000400580090006003c0038013000a00442478491092612541fd83fd081e11dc23a85470a9212ac00e801f004600ac01681a9006200e416386cf034a069c16b840909e613840cf84c909aa19d40c08193030e1b4c258860700e2022406380f3010a02c406880ff00aa015c02c805b00ce025404b809f014602e407686090bf2180c245844d088610cc21b843505a6128420f865909061834271860b05961844162866f05c6185c16d862d0c3e0b5430d46d38002002c001800f00220fec24b84ab003a007c0d4800d058e1b3c0d382d709e613840cf84c909aa19d40a8818102ba064c09b813b030e1b4433e866309ba128c33482c50da51b46000800b00120054001800f000e004c008848f0922124c24a840f08ee15142a385490a9e125c24d84a90a1a12ac00f80270352003417a82fb05fa0c1c18e81f306e60ddc0fc81fd058e0b3c36781a5034e0b5c27984e1033e132426a8675024e05440b18181026a05740bc8193020e043408c813f028e05cc0c385950b6a13fc2b986d1062e19b4334859d0b3e17642d685a30a5e139c24e8689067a0cd435983050cfe0df41c18207041a085410e8225072a08cc1ce823b0486092c129825b04c609ac139827b07ae0a241f286d505320fb41f3828b07be0f6413e827507960cc42bf853f0d5e14f41a0868b08f21ad42b4833a8dab002400a804d057a0a7c1fa83f90686163c1a246d38002002c00480150006003c0038013000a00442478491092612541fd83fd081e11dc23a85470a92153c24b849b09521434255801f0352003417a82fb05fa0c1c18e81f306e60ddc0fc81fd009a0b1c15e82a10d9e06940d382d7081213cc270819f0992135433a812702a2060409a815d0326046409b813b027a061c301806d012e0214058805300ae0164045808f0c0214ac22f845b0c3e0c8c368867d0cc6137425384f70cd20c1418b84e7093a0df41c18207041a085410e8225072a08cc1ce823b0756093412a825d04ca09b413a827d0da61834271860b0d0618442d88459067a1b5419a86b307b21624145834107de0f9a36ac009002a004c00884770956009c0d482cf0d9e069c16b84f309c2067c26484d50cea049c09a8107021a16a42ed86890cfd1b4e000800b002a004c008849b095212ac0d486cf034a069c16b84f309c2067c26484d50cea049c0a8813502ba042409e856f09b21a0c2d786808da300040058015001e004424b849b0956007c0d482c70d9e06940d382d709e613840cf84c909aa19d40938181026a064c08181870b2a13fc2808669094a19c2367c1a30341) (ReplayFast.packedGroup 4 0x8e436883230752092c129825b04c609ac139827b07ae0a242e085d90b5a0cf41f28297053a0fcc1fb83430b1e0d12368c0010016000c002848f07f6103c2558019003e06a416386cf034a0b5c204819f0daa12dc160860700e202240798085016203fc0278095012e03b42fd85f90c06107c20c86208dab00040058009002a000c007800700260014008848f0922124c24a83fb08ee11d42a38549092e126c254850d0956007c0d4800d05ea0bec17e8307063a0cdc02581f306e60ddc0fc81fd058e07c40f781ed03d61b3c0d281a705ae102427984e1033e0c5426484d50cea049c0a8813502ba040c09b86d5084a12e425f860700e20224153808501620a8c0288057012e0a7c30182990946198c17b81ab0da213f428485590b221694265831906360ce418b833505f20dbc1a3836d035e079c0f281e303c207740ec81d703a6073c0e4836506be0d6c36b84a509ce0c14338831306fa16b41c1833d040e0f9c106828b042a0f6410e827d071e09d41cb826d046a09941cf825d047a095412682448da3004425581a90d9e069c16b84f309c2067c26484d50cea05440ae813b0da219f236bc0010016001c00980110922124c2a484ab003e06a416386cf034a069c16b84f309c2067c18484c909aa0c3c33a81810326061c33485fd09ca)) (q (ReplayFast.packedGroup 3 0x2c00a8003001e001c00980050022123c1fd854f092e126c28684ab0032007c01581a9005e0b1c36781a5034e0b5c20484f309c2067c26484d50cea049c0c08135032604040818105021e061c36a84b7096a0b0430386d300e202242848591010a02c40278095012e17ec2fc860305b2109c16984a30da219c425286730cde198429a868c8da300040058009002a003c0038013000a123c2488493092a0fec2a38549092e126c254850d03520bd417d82fd060e0c740f9837306ee07e40fe82010702081410582130436088c36781a505ae10240cf86d5096e12d430386d3054e16442d282a3062e0cd41c982310736) (ReplayFast.packedGroup 0 0x2)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x10000100000001000000002000201008200001081000000020401811241010260 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000100000001000000002000201008200001081000000020401811241010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
set_option maxRecDepth 65536 in
private def pr_13 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x6f41a881bb036e06cc1a6834b06020bfc25284dd0ce11b6e000800b000a00441fd8497095606a400686cf034a069c16b84f309c2067c26484d50cea05440ae813702760c2c36d84b10dae137427f86630cf91b5e000800b00120054001800f000e004c008848f0922124c24a83fd07fe100c23b84750a92125c24d84a90956007c01381a900720bd417e8307066e012c0f981f506ea07dc0fd82c7059e07c40f781ed0d9e06940d382d709e613840cf83150612132426a830f0cea049c0a88181026a05740c9810d0276061c17f866d0cd20b8c25284e70a3e127418282f906f606b41c08349040a06c410581b5042606e410d834f04460d4c0df835503820d640e186d709c6136436f86d10cfa0c5c2b986d3067e167c2ec85ad0a56166c1b88689067a18040f4831b0dba021c061836d06c202c406881e7038a026c05380bd03ca072c30881d1091a111c0ea86470c620cbc193836b06d2077c0ed46df8002002c00480150006003c0038013000a00442478491092a0fec1fe840f0806151c2a4854f092e12a428684ab0352003418e86cf034e0b5c27984e1033e132426a8675024e054409a815d023204dc09e84fb0cc61a0c27b852d0b620c5c19e839304620e6c11c82410492094436e86df07ce0a2c37086e5066a1acc1ec857504fa09d413682650dc61b6402c809b01ee021405880ff00fa021c078860108be118422e86370c7a0ca419583bf07691b8e22c84470dc60cac13d83bd04e609ac13146e580120054009801108ee12ac01381a9059e1b3c0d382d709e613840cf84c909aa19d40938135020e04342d485db0d1219fa371c0010016001c00980110a8e153c254850d095606a436781a705ae13cc270819f0992135433a8127026a046419a86b307ae1624144834107da0f92370c009002a001c009847708ea151c02682bd053e0fd415183f9055618442468447068a0cac2ed85e3077a0cd41a183d90b1609f4196827504da0f1236fc0010016002400a80070026004423b84750a9e12a428684ab0352013415e82a10d9e069c16b84f309c2067c26484d50cea049c09a811905320fbc14f82a307f20aac308848d08b20d141a085db0b121aca36ec0010016002400a8003000e004c2478491092612541fd840f082a100c2a4850d063a013415e83130c160e3402b80b7072a0214068823300f2030c1ce86010476117c2c5858d0c420c8c1d5824d04aa0974132826d04ea09f436e828b07ce0a6414f83f507f20d0c2f183448dbb001c00985450a8e0a141ec827f066a0f4c2aa83328daf00040058009002a000c007800700260014008848f092212541fd83fd081e1054201847708ea152424b850d095606a4006831d0d9e06940d382d7081213cc270819f0992135433a815102ba04dc36b86630daa13dc2d8856f062e0cf43068073017203d4154808501a203fc151805300b2032c077829f0c02183c14c845f08ba0c4c1f38621071a0a2c1918395050a08cc13f839d04ee08ec13783ab04ce093412f82550772097413283cd066214fc31a83288daf00040058009002a000c007800700260014008848f0922124c24a83fd080611dc23a85470a92125c24d84a90a1a12ac0d482f505fa0c1c18e81f303ea0dd40fb804d057a1b3c0d281a705ae102427984e1033e132426a867502a2057409d86d10cfa0c5c2da85010da60c0c2d685a30a560de419e83350c020df4029808707060214058820700e6026c106860d0c1e08542418313043a0d0c1c783f5072e0a6411a83e7073e0a2c11e83d9048a09f4126827504aa09b4132825c8db700040058009002a000c0078007000a0044247849107f6103c1ff8415080611dc23a84ab003e06a401c8047058e1b3c0d281a705ae102427984e1033e132426a86750302064c0c3860700e2022406380f3054e021405880d101fe0a8c029805500ae016405680af017203b414f86010c120a64295845f0b1616342268443086e0a4c310865f051a0c8c17886d90db619b417186570ade136422b86d50dad1b6e000800b000e004c00280110922124c1fd83fd08ea152424b84ab0352003436781a5034e0b5c20484f309c2067c26484d50cea05440ae813709ba13942b886630c161b5c22b860c8db311dc23a80230596184236ac0010016000c007800500220fec24b84ab0352003436781a705ae13cc270819f0992135433a815102ba04dc27d866309ba13dc36a46d78002002c00a800f000e004c008848f0922124c24a84030a8e125c24d84a90a1a12ac0d482f505fa0c1c18e81f303ea0dd40fb86cf034a069c16b84f309c2067c26484d50cea049c0a8813502ba040c085813b0da20c5c369867d0a12169419a83db04fe09dc137826704be1b5426e851d09ca0c0c338832906f212941dc82010d0a09341c083130756081411d820b073a084c119821b072a0e3236ac001001600540098011093612a4255801f03520b1c36781a705ae13cc270819f0992135433a812702a2060409a815d0326042409e81870cd21a0c27385af0d011b4e000800b001e004424b849b0956007c0d482c70d9e06940d382d709e613840cf84c909aa19d40938181026a064c081818709fe140433484a50ce11b4600a800f002212ac0d486cf034e0b5c27984e1033e132426a867502a2057409d85950b2219f2367c1a30341) (ReplayFast.packedGroup 3 0x11d424b850d095606a436781a5034e0b5c20484f309c2067c26484d50cea049c09a81110db6109425c84bf0c0e01c4063808501a2014c02b80b90c0214ac22d86d30c1a15bc36a86d10642169c34946d38002002c00380130922124c2a486cf034a069c271860a8da30004005800f000a00441fd83fd07fe11dc23a8497093612ac0d48337009607c40f781ed03d61b3c0d281a705ae102427984e1033e0c5418484c909aa0c3c33a812702a204d40ae810302760bdc36881ab0da60c6433e85090ab2132c18d833905f20dbc1a3836d035e079c0f281e303c207740ec81d706ce07340e3836306ba0d640e08355037e)) (q (ReplayFast.packedGroup 2 0xb1c36781a5034e0b5c20484f309c2067c26484d50cea049c0a88181026a05740c98101026e04ec0c386db058a19bc33482e309ba13fc331867d099612c4330860705a201c4042805100a601842ff85fd0c02111c170846108ba18fa36dc0010016002400a8003001e004c0028011091e12441fd83fd0806) (ReplayFast.packedGroup 1 0x800b0012000c0028011091e12441fd8403092e12ac00e801f005206a401b8039001a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_13 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_13).2 = 0x10000100000001000000002000201008200001081000000020401811241020260 := by rfl
theorem last_13 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000100000001000000002000201008200001081000000020401811241020260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_13 ok_13
set_option maxRecDepth 65536 in
private def pr_14 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x7cc0fa837503ee07ec02686cf034e0b5c27984e1033e132433a8127030204d40c98119031e163c2de86e70bb216b42d1852f068a0cf419a86b3060a0fe41bd829f0702081410582130436088c1c98231073608e4120824904a20964130826904e209e41ea86ed07ca0fb41a085890b021bac36146ed8022127c267801f03520b1c36781a705ae13cc270819f098a132433a816302f205ac333828907ba0f5c19d827b0ac209cc1e483308dd7000400580070026004420785450a1a127c26781a9001a1b3c0d382d709e613840cf84c90cea05440ae813f028e15ec2c485810d161ad2374c0010016001c0098011081e15142a7850d093e133c00f81a90072003416386cf034a069c16b84f309c2067c26284c90cea049c0a88163030204d40ae81790326043c09f814702d6061c0c586670a261a3433786690a720b8c28e85710d421a2c2c086b48dcf00040058015001e001c0098011081e15142a384970936127c267801f035200c401c803f009a0b1c36781a5034e0b5c27984e1033e13142648675024e058c0c0813502f2064c080810302d6061c0c786670cca0b6c256832d0ce20f04252866f0cc219a417185710dba0d141fc829f05321b942d9856b0ada0ccc19a86e305220a5c1f6829d06820fdc36382af05d2185a371c0010016001c00980110a9e143424f84cf03521b3c0d382d709e613840cf84c90cea049c09a810f05161b8c1ec868d04fa15041e883c906611b96000800b002a001c00980110a8a15242a7850d093e133c0d486cf034e0b5c27984e1033e132433a8127026a043c08f833d0d920f9c2aa83330dc61a342a0857d06620d041e483ed07a20f9413e828905051b8e008849f099e007c0d482c70d9e069c16b84f309c2067c26284c90cea058c0bc816b0cce14e42af833106760f241ef83d1050609f236ec015000a004424f84cf003e06a416386cf034e0b5c27984e1033e13142648675024e058c09a8179020a041c0b586650966171c33f85dd0ce51b5e000800b0012005400780070022123c2488493092a125c24d84a90a1a127c267801d003e00a40d482f505fa0c1c18e81f303ea0dd40fb81fb009a0b1c36781a705ae13cc270819f098a132433a812702c604d40bc8101020605ac33284ad085211241688661094a139c28f82c5060a0cac1bd8381040a082c109821b044608a41178399046e1b5c36d824904a20ef4131826b04e609ec36e858f08fa1b8414c829f07f20d142ec85d70ce11b86000800b001200540078007002600442a38549092e126c24f84cf003e06a416386cf034e0b5c27984e1033e13142648675024e058c09a8179020605ac3338665095a1b7c33885ad0b460cf419a83e707ae0a2c1ef83d9067609f42b0827507960cc236fc009002a000c00780070026151c2a485ab0b4214c419e8335065a0f9c1e2828b04da0f6413e82748dbb002400a86d10baa121436c46db8002002c008849507f6103c23b84750a1a127c267801f035200c418e82c70d9e069c16b84f309c2067c26284c90cea058c0bc816b0cce0b6c12083a704720c8c1cd8621046201e41158085071a016430883128db3002400a8003001e001c00985470a92013415e826304d609cc13d86d90b7e16ac2d0853106860cf419a832d07ea0f1414c826d07ce09d414583d904f91b66000800b0012005400780070026001400884770a8e15242a78497093612a4286849f099e007c01381a9009a0b1c16782bd0d9e069c16b84f309c2067c26284c90cea049c0b18181026a05e40c98103020e043408c811d02d6063c3338665095a12cc33886890b8216b42d1867f06860cf435f83350d660fd41eb829905120f9c1f283df07da0cec1a085690b121b1a368c009000e004c2a385490cb2019c042807f01061b4432f46d78002002c0048015001e001c0098011092a0fec207847708ea151c2a484970936143424f84cf003e06a4018831d009a0b1c36781a705ae13cc270819f098a132433a812702c604d40bc810302d6199c33282db095a121c23f865900ce024404280b100f2026c310861106460c4c1c6822b04620e6c11c83a90496094c1df826504da09d413e828305121b5c33885c10bb216b41a18345067a0fe41f283f3052d1b5e0048015000e004c2a4804d0b7e175c2d58343068a0cf41fc83e507e60a5a36ac0010016002400a8003001e001c0098011091e1244249849507f6103c2a38549092e126c254850d093e133c00f8029005606a401882f505fa0c1c18e81f303ea0dd40fb804d058e1b3c0d382d709e613840cf84c5099219d40938163026a05e4080810302d6199c33282db095a180c181806d012e031406f80eb06f2021405880d101ce03fc100805300ca023c05980bb01b603f41c086010bf20814295845f0b161634169820b0c42084c191821b044608a41178399046e0e9c12482510da2197c22986d308520b4433084a50a3e19c419585bf0bae16ac2d083bd06860d1419e833504c60fe413583f304e60a5c13d83e505120f5a369c001000e004c008840f0a9e127c267801f035200c416386cf034e0b5c27984e1033e1314264867502c605e40b5866705b6192423d86168da3004424f84cf003e06a40188043058e1b3c0d382d709e613840cf84c5099219d40b1817902d6199c16d82ed08821932367c1a30341) (q (ReplayFast.packedGroup 6 0x196432f8067010a020a372c0010016000c2478491003e0b1c301860100da021402946df800200240038013000a0fec2a385490a9e127c0d486cf034a0b5c204819f0bf201ac04a80e9010a02c407f806500ce022407d86590c0e1bc4236848d09721922375c0010016002400a8007002600442478491092612541fd840f0a8a151c24b849b0952143424f84cf003e06a401882f505fa0c1c18e81f303ea0dd40fb81fb03fe0dfc101820904220864110804d058e1b3c0d382d709e613840cf84c5099219d40b1817902d6199c16d86dd0b1e16f42c584810dd60d1414983f9051a0a7c36f83170dca0e442d6856b0ada08bc1968333066a0e641ed823704fe08fc1e9824704da093c1e2825704b61b9c12985f9063e092c04a83a101620ea4047862106451b7e000800b002a000c00780050022123c2488493092a0fec2078497093612a4286849f099e007c0d4803100820bd417e8307063a07cc0fa837503ee07ec16386cf034e0b5c27984e1033e13142648675024e058c09a8179020e05ac333866505b612cc2cb84f90dbe19fc182825b05d60dec12986ef0702092c2fc831f040a025410580b10426023c10d862104460c8c11483a9045e0e841cc46e58002002c001800f0022123c2488493092a0fec2078497093612a4286849f099e007c0d4803105ea0bf4183831d03e607d41ba81f703f607fc1bf82030412084410c8221058e1b3c0d382d709e613840cf84c5099219d40938163030204d40bc8193020205ac0c3866705b61b7418b8391045e0e6411b823f048e093c12b86e70bf20c7c04a83a10162090404782490c420944191825907520984125825304b6098c135827304f61b84252852f0cde1b9433046dd8002002c0048015001e004424b849b093e133c00f81a9058e1b3c0d382d709e613840cf84c5099219d40938163026a05e4081816b0cca12b42ec85d70ce2129436e46eb8002002c0048015000e004c008854f0952143424f84cf0352013415e82a10d9e069c16b84f309c2067c2648675024e04d408c829907de0a7c1a083f90dd60d142ef85db0d651ba6003801108ee11d424f84cf003a00a40d486cf034e0b5c27984e1033e13142648675024e04d4080844905a2184416286608dc700040058009002a001c0098011091e1244249849508ee11d42a385490a9e125c24d84a90a1a127c267801d005206a417a82fd060e0c740f981f506ea07dc0fd81ff06fe080c104821104321b3c0d382d709e613840cf84c5099219d40938135020219642ea848d0c920b4433084a509ce147c16286d90c22096c18982530716092c11483a9045e0e841cc46f1800e004c2a2803f05d2192a376c009000e004c2a38549090e11fc32c46d38012001c00985470a9200ac16986d70dde121c23f84530cb2019c0488085016201dc05486d28ddf00040058009002a000c0078007002600442478491092612542a385490a9e125c24d84a90a1a127c26781a905ea0bf4183831d03e607d41ba81f703f6013415e86cf034e0b5c27984e1033e132433a8127026a046436886ef0b7e175c2d585a10a6213e419e83350d660cb4182837b0702081410582130436088c114822f073208dc11f8247049e095c1e0826904e209e41ea86ed07ca1bac1a083ed053e0fd41fc83430b1e0d12375c011093e133c0d486cf034e0b5c27984e1033e132433a81810326063c2c486eb0b021b0a377c0010016123c2488493092a125c24d84a90a1a0bd417e8307063a07cc0fa837503ee07ec0ff837f04060824108821904420c5c377839104ae08bc1278399048e08fc11b46d1890a11f436846ef8002002c0048015001e001c00980110a8e125c24d849f099e007c0d4804d058e0af436781a705ae13cc270819f098a132433a812702c6060409a817903260404081816b030e199425686e70da2175437783350b86168c2b68343065a19c41fa83c1094a0a6433786e50cc11bbe000800b001200540078007002600442078545092e126c24f84cf003e06a40188039007e013416382bd0d9e06940d382d709e613840cf84c5099219d40938163030204d40bc81930202040c0b58187031e199c33282db095a1bbc19686710782129433786610cd20b8c28e85710de216cc2e2856b06860ccc1fa86e305220a5c1f683f306820a8c36382af05d2185a378c015000e004c00280110a92127c267801f03520b1c36781a705ae13cc270819f098a132433a812702a2058c09a815d02f2047c0a1814902d6199425684fb067a1bc42aa86e90d92150435186ca8de300040058009002a001c00980110a8a153c254850d093e133c0d4804d057a1b3c0d382d709e613840cf84c90cea049c09a811906661acc37185c307ce0d0c1fa82988ddf00040058009002a000c0078007002600442478491092612542a4854f092e126c254850d093e133c0d482f505fa0c1c18e81f303ea0dd40fb81fb009a0af436781a705ae13cc270819f099219d40938181026a064c08c818f0b8216b42d1852f06860cf4359830507ea0dec1c082050416084c10d8223072608c41cd823904820924128825904c209a4138827907aa1bb41f283ed068216242c086eb0d851b9e000800b00120054001800f000e004c008848f0922124c24a85470a92153c24b849b0952143424f84cf03520bd417e8307063a) (ReplayFast.packedGroup 4 0x191a36cc009002a003c0038013000a00442a7849f099e007c0d482c70d9e069c16b84f309c2067c26284c90cea049c0b1813502f2041c08d816b0cca12cc36e85970b421adc33f46db8022127c267801f03520b1c36781a705ae13cc270819f099219d40c08193030e14a428f866e8dd300040058009002a001c008848f0922124c24a8497093612a4286849f099e007401481a905ea0bf4183831d03e607d41ba81f703f607fc1bf82030412084410c804d0d9e069c16b84f309c2067c26284c90cea049c09a81010dba11241688661094a139c28f82c5060a1ba41bd831307020e2c1028229041608bc1098399043608dc36d838d049208ac128823104b20e6c130823907920ea4139824b04f6094c12d82630db21b842c78299068a0fe414f46eb8002002c0048003001e001c00980050022124424983fb07fa103c23a8549093e133c00f8029035200c416386cf034a069c16b840909e613840cf84c5099219d40938163026a05e4080816b0cce0b6c3758431086a10b416886d50cc2128420f84e70dae17e418f806b012a0214058805700b20194033808b011e1ba431083230dc6120c30684e30c151bae00480150006003c00f82c70dd61b942c684a10cbe180c07e80ff01d51b960048003000e004c2a385490dbe1b9420f86ef0916))) (q (ReplayFast.packedGroup 3 0x442478491092612541fd83fd081e11d42a4854f092e126c254850d093e133c00f802b035200c401e82f505fa0c1c18e81f303ea0dd40fb81fb03fe0dfc101820904220864110804d058e1b3c0d281a705ae102427984e1033e1314264867502c605e40b5866705b61b74375851b0a6e15741698331067617e40358095016603a404280b101a203fc02b805900ba018c03280890116023c06280fb0c0e180c37884b9096e1304250841f0c420c8c37486490dbe123424183450c1a0fe4271829f0c160a64223829307c20a1413f8277079a099436d832b077e094c36c8317072208bc1cc8237074e0ebc192862305ce) (q (ReplayFast.packedGroup 2 0x6a416386cf034a0b5c204819f0c06025c05880890c0e12e426086d48dbb0004001800f000a0fec00f81a9058e1b3c0d282d70812067c36e848508fa110c36884a10c061b5404b84b90162022430346d18012001c00985470a92127c36886590bf2019c042806a8dbb000400580090006003c0038013000a) (ReplayFast.packedGroup 1 0x8003001e00141fd849f03521b3c0d282d70812067c36e86d50942107c3768067010a01ac03885f90c0e12e426086d28dab000400283fb003e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_14 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_14).2 = 0x10000100000001000000002000202008200001081000000020401811241010260 := by rfl
theorem last_14 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000100000001000000002000202008200001081000000020401811241010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_14 ok_14
set_option maxRecDepth 65536 in
private def pr_15 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1b0585)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_15 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_15).2 = 0x2000000000000000000000000000000020000 := by rfl
theorem last_15 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_15 ok_15
set_option maxRecDepth 65536 in
private def pr_16 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x210591)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_16 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_16).2 = 0x2000000000000000000000000000000020000000000 := by rfl
theorem last_16 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_16 ok_16
set_option maxRecDepth 65536 in
private def pr_17 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x14c300858d068a1b841fb8405056e194c36b8441082a180c2fc80c501a202ca36ac007002615142a3854905220a2c36a833d0ad615b4199833507a20f6413e46d58002002c00480150006001c009848f0922151c36e808500a618042c5858d0daa0f9419a828907ad1b6e000800b0012005400180070026123c24885470a92013415e86dd010a014c300858b0bbe176c2f1833d066a0d0c1eb83f505120a641f283e707da0a2c1a083d90bea09f4198827507951b7600f82c70dbe110c036807f0c06105436b46df8002002c0048015000e004c24a85450a8e1524286831d009a0af436781a50dbe08c41cd823904820924128825904c209a436e833d0b8a177c2b5856d06660cd41e7827b07ae0a2414782950db60d142c7858d06861b8c1fa83f105321b84149844f051a1b641ed827f07a51b6e02686cf034a0fe414f829905260a341ed827f07a61b6c13586d907a2113c13e86e107b20a74145829705211b6e00480150dc61b942c582b106860fdc1f846d984d60f2c1e8833104fa0f6414583e105220cec1f685e706811b76000800b001200540038013092a15142a3850d063a013415e82a105361b3c0d286df04620e6c11c82410492094412c826104d20fa436e83350b86176c2aa8333079e09ec140828707c60a5436c86e1089e1b6c1a286d107f20fdc142829f056209fc14c83d307ce1b9413583cb07a20cc413e828305120f7c1f2833b07da179c1a046e58002002c0048003092a0fec207850d063a1b7c118839b0472098c371825b08be116c129861f04960ea419146db8012005402682bd0b1e16341a186e307ea09ac14c83d107ce09f41458283050a0a241ef827f07ca0cec1e983ed07960d042f383308dc300040058009002a000c002848f0922009c16786cf034a102436983f7068a11a42c686150c0201d404280528db3002400a829d07e20a5c1a183e50b160a24371828304d609f41e846dd8002002c0048015000600142478491092a0fec286802703520c7416786cf034a0b5c204819f0dbe08c41cd823904820924128825904c209a4138827907aa0a1c1f182950dba0f9414b829d0db21b8436d844f0da60fdc1a285e30686162c3008053010a01c403a860709761852369c001000a0fec01381a9059e1b3c0d282d70812067c15382ad0c0e12ec30a46db8da21b6c371826b04e609ec36983d68db700040058009002a000c24a83fb081e143418e86df04620e6c11c82410492094412c826108be162c22d83430db6178c19183450c3e0ac41fb46d1809a0af4150828b07c20f9c19d829907de0a7c1a083f90bee0d12369c04d057a0a841ec827d04ea0f2c19886d3053e0fe41a285f30bea0cec1a083df07de0f9a369c29907ce1b4a370c0010016002400a8003000a00442478491092a0fec286801b003e009c18e82c7059e1b3c0d281a7081211a42c7858d068618042e085bf0b6a014c1968317010a01b403880750c06181c30a82c3080212c4276844f080e1b841ca8233073a08ec121824b04a6096c1e2826d04ea09f41ec86d105151b86000800b0022123c248849307f6125c24d84a9002e06a400682f505fa0c0c18381f303ea0dd40fb837904020e04102820b0426086c15f86cf034e0b5c0cf8225071a0874189821509d208341c3830d09c2135433a815102ba04dc09d86630cf91b66000800b00120054002849507f6143401381a9063a013416782bd0d9e069416b8409033e1b7c118839b04720904124825104b209841fa83f305320a8c1f382a7055a0a2c30384bb0c2a113c36c858d0dc609ac369827b04e51b8e000800b092a143418e86df04620e6c11c82410492094412c82630786096c19682530dc6092c119824304760e7236ec0010016002400a84950a1a0c7436f8231073608e4120824904a20964130826904e209e414486dd07ba0f5c19d827b04e609ac1e4826307860cc412d85e70be6094c125824304760e7411986e3065a162c2c68343068a1b841f846e38002002c001800f091e12442498497093612a417a82fd06060c1c0f981f506ea07dc1bc852f0a620c1418b837d072a0e0c1128207043a085410646e1800200141fd80270352013416786cf034a0b5c204819f07f20fdc1f982a7055a0fac30383410976113c30a46df8002002c001800f091e12442498497093612a417a82fd06060c1c0f981f506ea07dc1bc82010702081410582130436088c1158393044a0c5c10e84f9042a0c14106837d040e0e0a36ec009002a001c00985470b860cd41ea83d707ba09ec19d82730bd60f2419846db8002002c0048015000e004c2478491092612542a38497093612a428682f505fa0c0c183831d03e607d41ba81f706f208041c082050416084c10d8223009a0a5c36c83430bc6170c2df8345066a0c5c1fc83d907260a7c13e823107da09d41cd8341047217b41d4833104960f2c129826304b51b660048015000e004c2a3804d057a0fd41f9829907da0fe41f38341068a176c2fb85f5066a0cec19883df07920f5c13d82728daf010c17686508dab002400a80070026151402685c30bb615541a1834506660fe41e883f304fa0a5c14183e505111b4e1ec83d704fa0a241ef827507ca0cec1e583ed0662179c1a046d1809a0af4150829b07d20f9c1f0829907de0cec1fa83410bde0d0a367c1a30341) (ReplayFast.packedGroup 2 0x1f058e1b7c22186cf0dca023c05880970156180c20a86d68d9f00040058009002a000c24784910d9e069436e808500a618042c5826b04e609ec36a8297053a1b842f186db0686113c1f986d305451b86000800b00120054001848f0922005c00f8043057e0b1c36781a50dbe0bb422186dd010a))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_17 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_17).2 = 0x20000100000001000000000001000008100001081000000020401801251000260 := by rfl
theorem last_17 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000100000001000000000001000008100001081000000020401801251000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_17 ok_17
set_option maxRecDepth 65536 in
private def pr_18 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x119c1e8834107920cc42f3833b0daa110421f85f88dcf00040058009002a000c00780070026125425084030a8a151c2a4850d002e0c7402682bf0d9e06940d386d1065a1b8c1178399046e08fc123824f04ae0f0413484db089e103420286e7067a17142ef856b0ada0d14199833507f21b5c1e7829704f60a441eb828b07be0a241ec828f04fa0fac1e8826b07920f0c198825904a209241d383230db6196403380e3010a039c035807901aa1ba42fc46e78002002c00480150006003c0038013092a128420185470a92143400b831d009a0afc368832d0dc608bc1cc82370dce196403380e3010a039c035807900fe03542fc86e906460e9c124825104b20f0c135827304f61b642f185c3068a0cd41fc83d7053e0a2414c83e507ce0fb41ef83410bde0cec328843d0da91b6600380130a8e013415e834307ea0a641f3828b0db21b9419a83f907b20f5c1a2827d051209d41f283cb07da0cc42fa83408dd300040058003001e001c009848f092a0fec20784a1083e151c01686210c3e106416a861a8db300040058009002a000c00780070026125425085450a1a0c7402686d1065a1b8c1178399046e08fc123824f04ae0f0413485db0aaa169c1a2833307f20f3c372827b07860a0412c828704a20f8c1248295074e0fc419186d907ed1b9e000800b00120054001800f000e004c002848f092a0fec20784a1083e100c2a3850d002e00b418e82bf0d9e069420486d1065a1b8c1178399046e16f432d80810126039415c80850162039c151805b012a035c14f85f905320f9c14586e5078609641288249074e0c8c310861f08320b5430d46e58012005400380130a8a151c135827304f61b9419a85db0aaa0d1419986d707a20a5c13e83e505120a0a372c3d907ae09f4144827507ca0f2c14b83ed06621b5c1a085f506891b8e000800b0006003c24784910926125c24d84a905ea0bf418381f303ea0dd40fb81fb03fe0dfc10182090422086411082290722088c18b821b09f2084c182820b06f608141c046e18002002400a8003001e001c009800507f6128420f85470a92009c0d482cf0d9e06940d382d70812067c26084c30c0e01c404480d3010a02c40738067013a039432c86150b7a136c32d46d18002002c00480150006003c0038013000a123c2488493092a0fec250841f0a8e152424b849b0952143401381a905ea0bf4183831d03e607d41ba81f703f60b3c36781a5034e0b5c204819f0b3a167c2e085d90b5a168c29785310b36166419e8335060a0c5c1bd8381040a082c109821b04460e4c118839b04720904124825104b20984134827104f20f5414383e3052a1b4423684c10986181c038808901a6021405880e700ce027407286590c2a136c32d46d1801200540028027009a0b3c15e86cf034a102436884690b1e0d0c1fa829907ce0a2c1ec827d04ea09b4132825d04aa09343708615055a1b74151832307e60ea414b824b07ca094c144825b07ae098c13d827304d51b86000800b000e004c0028011092a0fec2a2850d002e007c0d4831d057e0b1c36781a5034e0b5c204819f09da113c20384050dc20fcc15182a705620ad430384b90dc60c8c1d583a90476092c1ce82530466096c1ca8263044a0e3413583cb043a0c4c13983d10662085427384e904f60ccc10683d70a960e1c144830d07ca13541f68675068206042f28193030e19ba371c0010016000c00780070026123c24a83fb081e128420f84030a8a151c2a780170062011415f86cf034e188430f82db0836186c02d808500d617e421c842f082e192417784710dc609cc1e8827b06660f5c14483df07ca0cec1f683410bd2179c2c483310796098c1de832b0afa147c34f86c1022a04d409946e3803e0b1c13583c904c60cc41de832b0a82147c354869f025a04d408a46e18002002c0038013002212542a2850d002e007c0d4831d057e0b1c36782d7033e0a5c1f583e506820a241eb827b04e60f3c13583c90666098c198825b0bca094c125824304760e741198395044a0e3410e8313042a139c274820d0cde0e1c0c3830d032613542c081810cf51b46000800507f6009c0d4804d059e1b3c0d282d70812067c1a283f90da20a241ee83d704f609cc13583c904c60cc412d825304960ea419186dd0dbe181c25d86d70db218541f583f70db60fc41a146df8002002c001800f000e004c247849507f6103c250841f0a8e01c4079808501fe016c07686210c3e106c30d46dd8002002c001800f000e004c247849507f6103c250841f0a8e01d404e80850162016c04786210c3e106c30d46db8006001420f8403002e0afc36781a5034e102426d844f080a196c1a080930bce02c419d80950156194421c85f88db3000400580090006003c0038013000a123c24a83fb081e128420f85470a92009c16786cf034a069c20482ad05620ae430a86210c3e136c20d865b0c36196406a80e701c51b5e0018005083e009c16786cf034a069c204829d07e60fdc1a182ad0572196c26d86148da30004001800507f6107c01381a9059e1b3c0d281a705ae10240cf86d107ca0a9c15682b9052e181c1f984bb0686185426d865a8dab010c17686528da7001c00985470a920a141ed828b066a0f9c2b6833c8da3002400a8007002615242ec85ad068a0cf41fb83e5053a0a5a367c1a30341) (q (ReplayFast.packedGroup 6 0x84c1c3821b061a0e3427084d509920c4c33a84e7024e1a1409a810a8db700040058009002a000c00780070026123c24a83fb081e128420f84030a8e005c016804d057e0af4370846d0b1e1b941a183f504d60f2c139833104f60f5c14483df07ca0a5c1f683f306820a8c2f382b1056e0cec328861f087610e416a861b0bf2016c042806a8daf00040058009002a000c00780070026123c24a83fb081e128420f84030a8a151c00b8031007e013415f82bd0da20cb437085d508d211b42c786e506860fd414c8293051a1b4c13f85a10aaa169c18b83330dce0f4c124826d04a20f1412c825b077a0f0c129826b0796092c1e8833104fa0a0c14483df07ca0a5c1f683f306820a8c2f285e705620adc15d833b0ca21b5416d82e90896110432e85f900d602cc04280d100b60334371861f0876186a371c00100161254201850d002e007c18e82bf058e1b8c11783990dc20c8c31383a908d60e84195831f0a3e14843378691030e064c0c246dd8002002c00480150006003c0038013092a12842a285470a1a0c74368832d0dc608bc1cc82370dc2163c3728343055a1b74151832307e60e9c14b824907ca0944144825905060f0c13e826b07a209cc199827b0aaa0f5c19a46e580120054001800f000e004c00284a10a8e1524013804d059e0af4150829b0d9e069420486d1065a1b84234846d0b8a170c2df85f1067a0cd418b83e9051a0f6c13f82770dce09241288259078609ac139827b07ae0a241f286e506461b5c227861501c20ab407382a301b60a7c14c83e705160f7c1ec827d04ea0f2c19885eb0676115436a46d780120054001800f000e00142508403002e007c0138031007a013415f82c7059e0af415086cf034a069c20486d1065a1b842ea846908da1b5c14f82a3055a0adc15d861509da101c20286db066217b42f586df0682194436a83ef05b6112c22083e70cba17e414582e701660f64068827d019a09d4313826d08d60f141de832b0a3e150433786a902c205e40b946db8002002c001800f000e004c008848f0922124c24a84a10a8a125c24d84a90a1a005c00f81a9007e0bd417e8307063a07cc0fa837503ee07ec0ff837f040608241088219009a0afc16382bd05421b3c0d382d7033e1b4419686e3045e0e64370846d07960f3413a83d3078a09f4199825b07b2152c129828b07c2092c1f383a907de08e41d08341073617bc118833b07261b54111838b05d2110410d8313063e084c27384e90af2082c3378385030e0c340c981810ced1b96000800b0006003c0038013000a123c24a83fb081e128420f84030a8e005c013802d009a0afc16782bd05421b3c0d284090dc211a436e8615089e101436b829f05460ac4310861f08360b5430d805b010a01ac2fc84390dbe0cc41e5827504fa0f6414583e107ce0cec1f785ef06811b7e02682bd054217b42f5834106760fbc1f383de8daf0a641f683e706820a2c2f683d9066209f413a83ca8dcf000400580050022123c2488493092a100c24b849b0952143400b801f004e06a417a82fd060e0c740f981f506ea07dc0fd81ff06fe080c104821104320afc16382cf0d9e06940d382d70812067c371822f073208dc370846904820e9c11c8323073608c41c982230716086c109820b040a0e141c0820106f607f418281f9094a0ddc1b982fb09a61b7430a84ed080e1014189830d09d2142c2708675024e060409a81930216061c34284e50cd11b76000800307f6103c20f802d013a1b7405882d5011e187a370c00100120054001800f000e004c00283fb0942151c2a4802703520b3c36781a505ae10240cf86e10dce1b5c19e86df0b7a1964033808500e201d430384bb0c291b7e000800b0012000c00780070026001424a83fb081e128420f85470a921434013802d03520c7416786cf034a0b5c204819f0da20cb4371822f073208dc36f86070976185403a809d055a021405882a300ce023c049829f0cb20a6432d83e708ce0a2c37283c304b2094412483a70646187c16a86dc8dbf00040058009002a000c00780070026001424a84a1083e15142a385490a1a0c7436781a508121b4419686e3045e0e6411b807101a603cc153808501ce03fc151806701ca03b414f86590532196c1f3846705161b7c19183a70492094412c83c304d609cc13d86db066a176c2aa834506660fdc1e8829d04fa0a5c14183e505111b6e1ec83d704fa0a2413a83e507960a5c1f68331053a0d041fb85f506891b7e000800307f6103c20f802d0c3e0b5436f46d78002002c00480150006003c0038013000a1244249849507f60ff425084030a8a151c2a4850d002e06a418e804d057e1b3c0d282d70812067c368832d0dc608bc1cc8237047e091c1278257078209a42e285df0ad615b42d7834506660cd41fc83cf04f60f5c144828f0dae12ec205860700e2022406382a7010a02c406883f700ae019c04a80ab01720a743058659052e0fac306829108ce0a2c1ef834107b209f41e883c90662179c19d86d5088210fc2fc46d78002002c0048003001e001c0098005092a128420f84030a8e15242868017004e0c7415f82cf0d9e069420486d1065a1b8c1178399046e08fc123824f04ae0f0430a86d700ea027406480e1052e0fac04280b101a2039c1488067012602cc06d828b07be19641ec865b04fa) (ReplayFast.packedGroup 3 0x9c018803f009a0afc16782bd0d9e06940d384090da20cb437085d508d211b42c786e506860fd414c83e705161b7430a84ed089e101c20286d7066a0f6413e827504da0f1412d825304961b7c124825104b20ef41e1826b07961b6c139833104f60f5c14483df07ca0a5c1f683f306820a8c2f285e7056e0aec19d86510daa0b6c174844b088219742fc86e30166034406646df8002002c00a8003001e004424784910926125424b849b0952143400b81a905ea0bf4183831d03e607d41ba81f703f60afc36781a705ae067c12086e704720c5c1cd859709f2164c118830504560dec1128381043a081410a820b041a))) (q (ReplayFast.packedGroup 2 0x1b4c13f86dd067a16c42d985ab0ad615b418b8333066a1b9c1e9824904a209641e1826b07960f44198827d07b20a2c1f08291052e0fb41f982a3055a0adc30a84ed089e0d042f285e706761b5417486c10266066c09a819d0206065c33884a50cdd1b7600480150006003c0038013000a12842018547002e) (q (ReplayFast.packedGroup 1 0x1425085450a8e152424b849b002e007c013803f009a0afc16382cf057a1b3c0d281a708121b4419686e108d211b42c786e506860fd414c8293051a) (ReplayFast.packedGroup 0 0x40058009002a000c00780070026))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_18 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_18).2 = 0x20000000000001000000000001200008100001081000000020401801261000260 := by rfl
theorem last_18 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000000001000000000001200008100001081000000020401801261000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_18 ok_18
set_option maxRecDepth 65536 in
private def pr_19 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xc1c18b831d03e607d41ba81f703f60dec1c086cf05ae067c36b840104c61b8c12d84d504a60c3412583870486083411d8215073a0874119839504491b8e000800b0012000c00780050022123c2488493092a0fec2078497093612a428684a709ee14b400b801f004e06a417a82fd060a0c1c18b831d03e607d41ba81f703f60dec1c082050416084c10d8223072608c41cd8239048209241288259057e0b1c16786cf034a069c16b840909ba067c36b84150802098c1e1825b065a094c22f824b04860ea411d8323073a1884119808f01da0e5405880ff044a0e3404e80f3043a181c10a84bb041a18541c384ed080e0c3418984e109d6139c33a86690302064c0c346d58002002c00480150006003c0038013000a123c2488493092a0fec2a285470a92125c24d84a90a1a129c27b852d004e06a417a82fd060a0c1c18b831d03e607d41ba81f703f60dec1c082050416084c10d8223072608c41cd8239048209241288259009a0b3c15e82a105361b3c0d282d70812067c36f828504fe163c2c5832d0c020f0c029826b010a09cc36c807100ea01fc13d833d0c0e0fa425d84c10c2a113c37086d507ce1b8c13e828307b21b44144833506760f942ed8555068a0ccc1fc83d3053e0f2c1f683310bce0d02371c007002615142a3804d0dbe09d41e883cb06660cc42aa833507ae1b6c1ef829f06760fe42f983448dab002400a80070026151c02682bd05421b7c14c83ef053e0d041fc83450bb617d419a833107b20f2c13e82748dc3010c36b841505da194236fc0010016002400a8003001e001c0098005091e1244249849507f615142a48497093612a428684a709ee14b401381a905ea0bf41828307062e0c740f981f506ea07dc0fd837b0702081410582130436088c1c98231073608e4120824904a2096402682cf057a0a8414d86cf034a0b5c204819f0dae10541458291052e0a7436f827d04ea1b8436a858b065a18041e1805304d60f2c04283d1066201c403a83330c0e15ac25d84c1067a18541f483e7089e0f841f783410bce194419d46d58002002c00480150006003c0038013091e124424984950a8a152424b849b0952143425384f70a5a0bd417e8305060e0c5c18e81f303ea0dd40fb81fb06f60e04102820b0426086c111839304620e6c11c82410492094412c804d0daa0cf42e285df0ad60d0c19983f307a20fe413583450786163419646e18002002c00480150006123c248807f056e021415183f700a60fcc300858b0b1a0d0c2f183448dbf00040058009002a000c0078007002600142478491092612541fd8549092e126c254850d094e13dc296802703520bd417e8305060e0c5c18e81f303ea0dd40fb81fb06f60e04102820b0426086c111839304620e6c11c82410492094412c804d059e0af4150829b0d9e069416b8409033e1b5c20a82830dbe163c2c5832d0c020f0c029808500e201d403f86070976130430a844f0dc20cf41f483e707c20a641f7829f06820fe41a285f70ca20cea370c009002a001c00985450a8e013436b84150bbe15ac2b6834506660cd41fc829f05320fb414986d106820a341ed827f07a60f2c19885e70ca20cea36fc0010016002400a8003001e001c0098005091e124424984950a8a151c2a48497093612a428684a709ee14b401382f505fa0c141838317063a07cc0fa837503ee07ec1bd8381040a082c109821b04460e4c118839b04720904124825104b2013416782bd0d9e069420486d7082a1b5419e85c50bbe15ac2b6834306660cd41fa83f305320fb415183f905261b4415682b7068a0a34234846d0b1a0f6c30a832d04fe113c1e183d306820f2c19885e70ca20cea36ac001000a0fec01381a900860b3c36781a505ae10240cf86d7082a0f9c14c829f05460a9c15682b70c0e12ec2608615089e1b5417686508daf00040058009002a000c0078007002600142478491092612541fd840f0a8e125c24d84a90a1a129c27b8017003e009c0d4804305ea0bf41828307062e0c740f981f506ea07dc0fd837b0702081410582130436088c1c98231073608e415f82c7059e1b3c0d281a705ae10240cf860300da025c06280df01d6021405880d101ce03fc0298089011e02cc06d80f90c02181c22f858b0b1a116c25d84c10c3e185419184ed089e101c20283a90bf2092c129825b04c609ac36983350dba09f41ec86d705da110432946dd8002002c001800f000e004c008848f0922124c24a8545092e126c254850d094e13dc00b801f03520bd417e8305060e0c5c18e81f303ea0dd40fb81fb06f60e04102820b0426086c15f82c70d9e069c16b84dd033e09d41e8826d066609942a5825d04aa09341d5823b073a08cc1ca8225071a0874189821509ce13a41068669070e061c186819309aa060433a46d3800e004c2a285550da60ccc14483d1050609f236dc3d707b20a241ef827d07ca0cec13a83ed07960d042f383308db3001c00985450a8e15ac2b68333066a0f441ec827c8daf002400a800700261524026828b05220a5c36a833d0b8a177c1a1834507f20fca36ac04d057a0a8414d83e907ce0f8414c83ef06760fd41a085ef06851b4e0048015000e004c2a4804d0b86176c2b68343068a0cf41fc83e507e60a5a368c0070026151c2a483df07c20f9c1ec833d0ada0cd2367c1a30341) (ReplayFast.packedGroup 3 0xa0c368833105120cec2f383e507da0d0236dc0070026152402682bd0dbe1b54371826b04e61b6413d833d07ae0f6436d83df04fa0fd419d827506860f2c2f583308dcf002400a80070026151c02682bd05421b7c36a86e305320fbc1fa83410686170c2f6833506620f641e5827d04e91b960048015000e004c2a38549009a0af436f86d50dc609ac13986d904f60cf4369833507ae0f64144827d07ca09d414b83cb06621b9419d83df07ce0a6414f83f507f20d0c2f183448dcb013436a85f30bd60d141a183f907e51b8e000800b0006003c008848f0922124c24a8497093612a428684a709ee06a417a82fd060a)) (q (ReplayFast.packedGroup 2 0x1884369861506460cd427684070dba0f6413e46d98002002c00480150006001c0098005091e12442a285470a92009c02682cf057a0a8414d86cf034a102436f828504fe1b54371826b0db20cf41f486e508d216343008053010a01d430a844f0dce0f9c36d83350b8615541a1833307ea0f441e9827d0796) (q (ReplayFast.packedGroup 1 0xb3c36781a5034e0b5c204819f0dae105420086df0daa1b8c13586d908861b8403f80ab01b6021405880e700a6022404780e10c02181c22f858d0976) (ReplayFast.packedGroup 0 0x800b00120054001800700260014247849107f6103c2a380270352))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_19 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_19).2 = 0x20000000000001000000000002200008100001081000000020401801251000260 := by rfl
theorem last_19 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000000001000000000002200008100001081000000020401801251000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_19 ok_19
set_option maxRecDepth 65536 in
private def pr_20 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x184a3001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_20 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_20).2 = 0x2000000000000000000000000000000020000000 := by rfl
theorem last_20 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_20 ok_20
set_option maxRecDepth 65536 in
private def pr_21 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x4905e5)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_21 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_21).2 = 0x20000000000000000000000000000000200000000000000000000000000000000 := by rfl
theorem last_21 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000000000000000000000000000200000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_21 ok_21
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have b12 : plus l z d 12 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b76 : plus l z d 76 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j4.mpr trivial)
  have b102 : plus l z d 102 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b48 : plus l z d 48 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b2 : plus l z d 2 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j8.mpr trivial)
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
  have b15 : plus l z d 15 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b16 : plus l z d 16 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
  have b24 : plus l z d 24 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ (∃ i,(z i).2.val=23 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b18 : plus l z d 18 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 18 = true ↔ (∃ i,(z i).2.val=17 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 17 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b32 : plus l z d 32 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j15.mpr trivial)
  have b118 : plus l z d 118 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 118 = true ↔ (∃ i,(z i).2.val=53 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 53 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
  have b54 : plus l z d 54 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 54 = true ↔ (∃ i,(z i).2.val=53 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 53 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
  by_cases h_128 : (∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1)
  ·
    have b128 : plus l z d 128 = true := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 128 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 63 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact eq.mpr (h_128)
    by_cases h_64 : (∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1)
    ·
      have b64 : plus l z d 64 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 64 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 63 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_64)
      exact peel_all [129,257] _ (Reuse27.last_21 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b64,b128]) rfl
    ·
      have b64 : plus l z d 64 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 64 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 63 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_64) (eq.mp a))
      by_cases h_78 : (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1)
      ·
        have b78 : plus l z d 78 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 13 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_78)
        by_cases h_14 : (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1)
        ·
          have b14 : plus l z d 14 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_14)
          exact peel_all [29,157] _ (Reuse27.last_20 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b14,b78]) rfl
        ·
          have b14 : plus l z d 14 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
          exact peel_all [5,6,9,24,28,30,33,36,47,48,58,65,96,103,108,128,135,153,157,204,257] _ (Reuse27.last_19 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b14,b15,b16,b18,b23,b24,b29,b32,b48,b51,b54,b64,b67,b76,b78,b102,b128]) rfl
      ·
        have b78 : plus l z d 78 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 13 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_78) (eq.mp a))
        by_cases h_14 : (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1)
        ·
          have b14 : plus l z d 14 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_14)
          exact peel_all [5,6,9,24,29,30,33,36,47,48,58,65,96,103,108,128,135,153,156,204,257] _ (Reuse27.last_18 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b14,b15,b16,b18,b23,b24,b29,b32,b48,b51,b54,b64,b67,b76,b78,b102,b128]) rfl
        ·
          have b14 : plus l z d 14 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
          exact peel_all [5,6,9,24,28,30,33,36,47,48,58,65,96,103,108,128,135,156,204,236,257] _ (Reuse27.last_17 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b14,b15,b16,b18,b23,b24,b29,b32,b48,b51,b54,b64,b67,b78,b102,b118,b128]) rfl
  ·
    have b128 : plus l z d 128 = false := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 128 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 63 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact Bool.eq_false_iff.mpr (fun a => (h_128) (eq.mp a))
    by_cases h_64 : (∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1)
    ·
      have b64 : plus l z d 64 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 64 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 63 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_64)
      by_cases h_84 : (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1)
      ·
        have b84 : plus l z d 84 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 84 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 19 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_84)
        by_cases h_20 : (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1)
        ·
          have b20 : plus l z d 20 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 19 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_20)
          exact peel_all [41,169] _ (Reuse27.last_16 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b20,b84]) rfl
        ·
          have b20 : plus l z d 20 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 19 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_20) (eq.mp a))
          by_cases h_72 : (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1)
          ·
            have b72 : plus l z d 72 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 7 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_72)
            by_cases h_8 : (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1)
            ·
              have b8 : plus l z d 8 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_8)
              exact peel_all [17,145] _ (Reuse27.last_15 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b8,b72]) rfl
            ·
              have b8 : plus l z d 8 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
              exact peel_all [5,6,9,16,24,30,33,36,40,47,48,58,65,96,103,108,129,135,145,153,169,204,236,256] _ (Reuse27.last_14 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b16,b18,b20,b23,b24,b29,b32,b48,b51,b54,b64,b67,b72,b76,b84,b102,b118,b128]) rfl
          ·
            have b72 : plus l z d 72 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 7 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_72) (eq.mp a))
            by_cases h_8 : (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1)
            ·
              have b8 : plus l z d 8 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_8)
              exact peel_all [5,6,9,17,24,30,33,36,40,47,48,58,65,96,103,108,129,135,144,153,169,204,236,256] _ (Reuse27.last_13 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b16,b18,b20,b23,b24,b29,b32,b48,b51,b54,b64,b67,b72,b76,b84,b102,b118,b128]) rfl
            ·
              have b8 : plus l z d 8 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
              exact peel_all [5,6,9,16,24,30,33,36,40,47,48,58,65,96,103,108,129,135,144,153,169,204,236,256] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b16,b18,b20,b23,b24,b29,b32,b48,b51,b54,b64,b67,b72,b76,b84,b102,b118,b128]) rfl
      ·
        have b84 : plus l z d 84 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 84 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 19 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_84) (eq.mp a))
        by_cases h_20 : (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1)
        ·
          have b20 : plus l z d 20 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 19 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_20)
          by_cases h_71 : (∃ i,(z i).2.val=6 ∧ (z i).1≠(z 0).1)
          ·
            have b71 : plus l z d 71 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 71 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 6 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_71)
            by_cases h_7 : (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1)
            ·
              have b7 : plus l z d 7 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 6 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_7)
              exact peel_all [15,143] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b7,b71]) rfl
            ·
              have b7 : plus l z d 7 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 6 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_7) (eq.mp a))
              exact peel_all [5,9,24,30,33,36,41,47,48,58,65,96,103,108,129,135,143,153,168,204,236,256] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b15,b16,b18,b20,b23,b24,b29,b32,b48,b51,b54,b64,b67,b71,b76,b84,b102,b118,b128]) rfl
          ·
            have b71 : plus l z d 71 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 71 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 6 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_71) (eq.mp a))
            by_cases h_7 : (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1)
            ·
              have b7 : plus l z d 7 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 6 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_7)
              exact peel_all [5,6,9,15,24,30,33,36,41,47,48,58,65,96,103,108,129,135,142,153,168,204,256] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b7,b12,b15,b16,b18,b20,b23,b24,b29,b32,b48,b51,b54,b64,b67,b71,b76,b84,b102,b128]) rfl
            ·
              have b7 : plus l z d 7 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 6 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_7) (eq.mp a))
              exact peel_all [5,6,9,24,30,33,36,41,47,48,58,65,96,103,108,129,135,142,153,168,204,236,256] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b16,b18,b20,b23,b24,b29,b32,b48,b51,b54,b64,b67,b71,b76,b84,b102,b118,b128]) rfl
        ·
          have b20 : plus l z d 20 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 19 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_20) (eq.mp a))
          exact peel_all [5,6,9,24,30,33,36,40,47,48,58,65,96,103,108,129,135,153,168,204,236,256] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b16,b18,b20,b23,b24,b29,b32,b48,b51,b54,b64,b67,b76,b84,b102,b118,b128]) rfl
    ·
      have b64 : plus l z d 64 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 64 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 63 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_64) (eq.mp a))
      by_cases h_78 : (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1)
      ·
        have b78 : plus l z d 78 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 13 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_78)
        by_cases h_14 : (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1)
        ·
          have b14 : plus l z d 14 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_14)
          exact peel_all [29,157] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b14,b78]) rfl
        ·
          have b14 : plus l z d 14 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
          exact peel_all [5,9,24,28,30,33,36,47,48,58,65,96,103,108,128,135,153,157,204,236,256] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b14,b15,b16,b18,b23,b24,b29,b32,b48,b51,b54,b64,b67,b76,b78,b102,b118,b128]) rfl
      ·
        have b78 : plus l z d 78 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 13 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_78) (eq.mp a))
        by_cases h_14 : (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1)
        ·
          have b14 : plus l z d 14 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_14)
          by_cases h_99 : (∃ i,(z i).2.val=34 ∧ (z i).1≠(z 0).1)
          ·
            have b99 : plus l z d 99 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 99 = true ↔ (∃ i,(z i).2.val=34 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 34 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_99)
            by_cases h_35 : (∃ i,(z i).2.val=34 ∧ (z i).1=(z 0).1)
            ·
              have b35 : plus l z d 35 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 35 = true ↔ (∃ i,(z i).2.val=34 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 34 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_35)
              exact peel_all [71,199] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b35,b99]) rfl
            ·
              have b35 : plus l z d 35 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 35 = true ↔ (∃ i,(z i).2.val=34 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 34 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_35) (eq.mp a))
              exact peel_all [5,6,9,24,29,30,33,36,47,48,58,65,70,96,103,108,128,135,153,156,199,204,236,256] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b14,b15,b16,b18,b23,b24,b29,b32,b35,b48,b51,b54,b64,b67,b76,b78,b99,b102,b118,b128]) rfl
          ·
            have b99 : plus l z d 99 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 99 = true ↔ (∃ i,(z i).2.val=34 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 34 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_99) (eq.mp a))
            by_cases h_35 : (∃ i,(z i).2.val=34 ∧ (z i).1=(z 0).1)
            ·
              have b35 : plus l z d 35 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 35 = true ↔ (∃ i,(z i).2.val=34 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 34 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_35)
              exact peel_all [5,6,9,24,29,30,33,36,47,48,58,65,71,96,103,108,128,135,153,156,198,204,236,256] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b14,b15,b16,b18,b23,b24,b29,b32,b35,b48,b51,b54,b64,b67,b76,b78,b99,b102,b118,b128]) rfl
            ·
              have b35 : plus l z d 35 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 35 = true ↔ (∃ i,(z i).2.val=34 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 34 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_35) (eq.mp a))
              exact peel_all [5,6,9,24,29,30,33,36,47,48,58,65,70,96,103,108,128,135,153,156,198,204,236,256] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b14,b15,b16,b18,b23,b24,b29,b32,b35,b48,b51,b54,b64,b67,b76,b78,b99,b102,b118,b128]) rfl
        ·
          have b14 : plus l z d 14 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
          exact peel_all [5,6,9,24,28,30,33,36,47,48,58,65,96,103,108,128,135,153,156,204,236,256] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b14,b15,b16,b18,b23,b24,b29,b32,b48,b51,b54,b64,b67,b76,b78,b102,b118,b128]) rfl
