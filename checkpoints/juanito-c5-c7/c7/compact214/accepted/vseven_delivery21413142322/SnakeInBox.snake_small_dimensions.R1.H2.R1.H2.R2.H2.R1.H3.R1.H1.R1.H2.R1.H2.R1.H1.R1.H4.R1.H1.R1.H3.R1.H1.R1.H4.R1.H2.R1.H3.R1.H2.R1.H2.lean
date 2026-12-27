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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 72022507954179)) (.fork (leaf 56875785) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 4456951) (leaf 138003676356763)) (leaf 445120127705))) (.fork (.fork (.fork (leaf 4260105) (leaf 120407194820635)) (leaf 44562194537)) (.fork (.fork (leaf 54303183) (leaf 841863304062557165278745624596)) (leaf 11545476112387)))) (.fork (.fork (.fork (.fork (leaf 679) (leaf 99517815234611)) (leaf 58384681)) (.fork (.fork (leaf 5021876) (leaf 141302345490641)) (leaf 464584073995))) (.fork (.fork (.fork (leaf 4407743) (leaf 132506252353681)) (leaf 52615184480)) (.fork (.fork (leaf 55433817) (leaf 1079557465668652625655670014100)) (leaf 65426780774423))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 9 19 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(endC h 19 true (by decide))⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 104, 128] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 15 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 96210421866511)) (leaf 57465681)) (.fork (.fork (leaf 4522457) (leaf 139105066262651)) (leaf 457201197817))) (.fork (.fork (.fork (leaf 4301323) (leaf 124801482793059)) (leaf 49393565744)) (.fork (.fork (leaf 54876693) (leaf 980510172086854270676569718796)) (leaf 48933703852041)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 105015642808479)) (leaf 39058595863)) (.fork (.fork (leaf 51353703) (leaf 698225385127853240133640929290)) (leaf 472101184289))) (.fork (.fork (.fork (leaf 4432411) (leaf 136904835899561)) (leaf 411695833851)) (.fork (.fork (leaf 56187573) (leaf 1168690358751333830316596461656)) (leaf 68727060930605))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(monoC true 26 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 23 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩,(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 24 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,(incC true 27 55 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(incC false 18 36 9 (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 89619258433539)) (leaf 57105189)) (.fork (.fork (leaf 4489631) (leaf 138005018599603)) (leaf 452637237995))) (.fork (.fork (.fork (leaf 4276531) (leaf 123709622460617)) (leaf 47245819920)) (.fork (.fork (leaf 54548973) (leaf 911196409186092210183895384112)) (leaf 37933755179011)))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 102814874558491)) (leaf 58384727)) (.fork (.fork (leaf 48142047) (leaf 141304358904033)) (leaf 467671458581))) (.fork (.fork (.fork (leaf 4407803) (leaf 134702322327605)) (leaf 54628696190)) (.fork (.fork (leaf 55958169) (leaf 1129071441495734758279360872520)) (leaf 66528305913909))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(monoC true 24 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩,⟨⟨(monoC false 7 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 18 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 96218744217647)) (leaf 57990033)) (.fork (.fork (leaf 4555177) (leaf 140203907735727)) (leaf 461496689413))) (.fork (.fork (.fork (leaf 4358529) (leaf 131403384938543)) (leaf 51004375112)) (.fork (.fork (leaf 55204413) (leaf 1020129090227928585098253926428)) (leaf 57731273482279)))) (.fork (.fork (.fork (.fork (leaf 4227457) (leaf 119310502125765)) (leaf 42548682827)) (.fork (.fork (leaf 53188935) (leaf 812149115899509319876720771140)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4440547) (leaf 137997233119323)) (leaf 441898509007)) (.fork (.fork (leaf 56515293) (leaf 1223161534459014884902752075886)) (leaf 70926889590849))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel))⟩,(monoC true 29 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel))⟩,(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 7 14 3 (by decide +kernel))⟩,⟨⟨(monoC true 21 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 85218258296859)) (.fork (leaf 57039645) (leaf 1267728283084220674326203465856))) (.fork (.fork (leaf 4473257) (leaf 138004481728715)) (leaf 451026428647))) (.fork (.fork (.fork (leaf 4260143) (leaf 122610110881991)) (leaf 45636067449)) (.fork (.fork (leaf 54483429) (leaf 846815668756404478836625424406)) (leaf 35737953542185)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 101716972740661)) (leaf 58384713)) (.fork (.fork (leaf 47421063) (leaf 141303956283609)) (leaf 466060649233))) (.fork (.fork (.fork (leaf 4407775) (leaf 132507191861423)) (leaf 53689057392)) (.fork (.fork (leaf 55794309) (leaf 1104319288916514748262704726078)) (leaf 66526426865737))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(limitC h true),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩,(endC h 35 true (by decide))⟩,⟨⟨(monoC false 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 96214717030447)) (leaf 57662313)) (.fork (.fork (leaf 4538769) (leaf 139105067229307)) (leaf 458812007165))) (.fork (.fork (.fork (leaf 4342043) (leaf 127008827564131)) (leaf 50064736314)) (.fork (.fork (leaf 55040553) (leaf 1010224359954776731096469012504)) (leaf 56628540203047)))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 113812943986823)) (leaf 41743278143)) (.fork (.fork (leaf 52271319) (leaf 757673105447744466510940487698)) (leaf 473711993635))) (.fork (.fork (.fork (leaf 4440493) (leaf 136905641074869)) (leaf 437334549187)) (.fork (.fork (leaf 56351433) (leaf 1188499817268455153417153937504)) (leaf 69826975162423))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel))⟩,(monoC true 27 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩,(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 29 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨⟨(monoC true 20 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 95115071168557)) (leaf 57269049)) (.fork (.fork (leaf 4497955) (leaf 139100905971885)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 4292929) (leaf 123710025097375)) (leaf 48453926946)) (.fork (.fork (leaf 54712833) (leaf 935920755438411884356153589818)) (leaf 44532435656713)))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 103915996749877)) (leaf 58399683)) (.fork (.fork (leaf 50436087) (leaf 653673446877058986333161201670)) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4424133) (leaf 136903761928345)) (leaf 402299445987)) (.fork (.fork (leaf 56122029) (leaf 1143928535577249675705230409806)) (leaf 67626072694811))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,(monoC true 31 11 (by decide))⟩,⟨⟨(monoC false 19 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,(incC false 12 24 5 (by decide +kernel))⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 99513654517813)) (leaf 58186665)) (.fork (.fork (leaf 4972718) (leaf 140204578660475)) (leaf 463107498759))) (.fork (.fork (.fork (leaf 4407711) (leaf 132503030833321)) (leaf 51675545682)) (.fork (.fork (leaf 55269957) (leaf 1049843277800734667185996234792)) (leaf 62129454243881)))) (.fork (.fork (.fork (.fork (leaf 4243787) (leaf 119311441666201)) (leaf 43354087511)) (.fork (.fork (leaf 53762445) (leaf 827006209981051255601953816590)) (leaf 476933612333))) (.fork (.fork (.fork (leaf 4456849) (leaf 138001394393243)) (leaf 443509318355)) (.fork (.fork (leaf 56695539) (leaf 1228113899115955198964373258352)) (leaf 70927023824991))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 40 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(monoC true 22 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 80823165411331)) (.fork (leaf 56908557) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 4465183) (leaf 138004481663099)) (leaf 445388595929))) (.fork (.fork (.fork (leaf 4260129) (leaf 121510599237829)) (leaf 45099130993)) (.fork (.fork (leaf 54335955) (leaf 846815667870933741150711365654)) (leaf 22541129293829)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 100615582834823)) (leaf 58384693)) (.fork (.fork (leaf 5218508) (leaf 141303956250849)) (leaf 464852542219))) (.fork (.fork (.fork (leaf 4407755) (leaf 132506789388457)) (leaf 53286355050)) (.fork (.fork (leaf 55761537) (leaf 1084509830362490931463398277174)) (leaf 65427989127267))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 9 19 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel))⟩,(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,(endC h 25 true (by decide))⟩,⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 17 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 96211495673895)) (leaf 57629541)) (.fork (.fork (leaf 4522489) (leaf 139105067032699)) (leaf 458543538941))) (.fork (.fork (.fork (leaf 4325665) (leaf 124802288115811)) (leaf 49796268086)) (.fork (.fork (leaf 54909465) (leaf 990414902064898750246649135120)) (leaf 51129505521691)))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 109411541508227)) (leaf 40132468775)) (.fork (.fork (leaf 51714195) (leaf 732911281978543932467369525284)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4440475) (leaf 136905372803273)) (leaf 425253479199)) (.fork (.fork (leaf 56318661) (leaf 1183547452611514839356069757022)) (leaf 69823350956079))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel))⟩,(monoC true 27 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 18 37 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bothC h 18 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 26 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,(incC false 27 54 11 (by decide +kernel))⟩,⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 92919001325703)) (leaf 57236277)) (.fork (.fork (leaf 4489713) (leaf 138005152948451)) (leaf 455321920243))) (.fork (.fork (.fork (leaf 4276601) (leaf 123709622509721)) (leaf 48051224604)) (.fork (.fork (leaf 54680061) (leaf 931005867666333557035696324664)) (leaf 40134925950981)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 103915459813421)) (leaf 58384753)) (.fork (.fork (leaf 49682331) (leaf 141304358969585)) (leaf 470356140827))) (.fork (.fork (.fork (leaf 4424089) (leaf 134705544077493)) (leaf 397601252055)) (.fork (.fork (leaf 55990941) (leaf 1143928535060736335292688089166)) (leaf 66528440279127))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(monoC true 25 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 16 32 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,(endC h 55 true (by decide))⟩,⟨⟨(monoC false 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,(incC false 9 18 3 (by decide +kernel))⟩,⟨⟨(monoC true 18 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 97318524526761)) (leaf 58022805)) (.fork (.fork (leaf 4555257) (leaf 140204577906811)) (leaf 461765157637))) (.fork (.fork (.fork (leaf 4407687) (leaf 131404458745903)) (leaf 51272843340)) (.fork (.fork (leaf 55237185) (leaf 1049828770395719859609753681960)) (leaf 61029808201775)))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 119311039013063)) (leaf 42817151055)) (.fork (.fork (leaf 53582199) (leaf 822053844696854088489839919116)) (leaf 476665144109))) (.fork (.fork (.fork (leaf 4440571) (leaf 138001260044443)) (leaf 442166977231)) (.fork (.fork (leaf 56548065) (leaf 1228113899115946189564484649072)) (leaf 70927023743041))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩,(monoC true 29 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 7 14 5 (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 87421443301511)) (leaf 57072417)) (.fork (.fork (leaf 4473337) (leaf 138005018271867)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 4276489) (leaf 123709085573265)) (leaf 46843117578)) (.fork (.fork (leaf 54516201) (leaf 886434585716887172541300916262)) (leaf 35738356211759)))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 101716973658265)) (leaf 58384719)) (.fork (.fork (leaf 47781555) (leaf 141304224751841)) (leaf 466329117457))) (.fork (.fork (.fork (leaf 4407791) (leaf 133606435217507)) (leaf 54225993848)) (.fork (.fork (leaf 55827081) (leaf 1119166711812874212685653246020)) (leaf 66527500754985))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,(monoC true 24 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,(endC h 38 true (by decide))⟩,⟨⟨(monoC false 5 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 17 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 96217938911367)) (leaf 57826173)) (.fork (.fork (leaf 4538825) (leaf 140202699514015)) (leaf 460154348287))) (.fork (.fork (.fork (leaf 4358465) (leaf 129207986053219)) (leaf 50601672770)) (.fork (.fork (leaf 55073325) (leaf 1010224360840251973481320742936)) (leaf 56630687948871)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 118207768879239)) (leaf 42280214599)) (.fork (.fork (leaf 52631811) (leaf 767577834835439091427274178582)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 4440517) (leaf 136905641238745)) (leaf 440421933773)) (.fork (.fork (leaf 56482521) (leaf 1193447346517305449837751713954)) (leaf 70922862583841))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,(monoC true 28 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩,⟨⟨(monoC true 21 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 95118829920301)) (leaf 57432909)) (.fork (.fork (leaf 4506025) (leaf 139104664461493)) (leaf 455858856691))) (.fork (.fork (.fork (leaf 4292987) (leaf 123710025212113)) (leaf 48722395174)) (.fork (.fork (leaf 54843921) (leaf 950815326183454880137596502112)) (leaf 44535523156041)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 105015105871919)) (leaf 38521659407)) (.fork (.fork (leaf 50993211) (leaf 688339998553290462583100424198)) (leaf 470893077275))) (.fork (.fork (.fork (leaf 4424177) (leaf 136903762043033)) (leaf 405521064685)) (.fork (.fork (leaf 56154801) (leaf 1148880900271092482364478193744)) (leaf 67626341195803))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(monoC true 26 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel))⟩,(carry (missingC h 18 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 22 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel))⟩,(incC false 14 29 7 (by decide +kernel))⟩,⟨⟨(monoC true 19 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 99516876496949)) (leaf 58219437)) (.fork (.fork (leaf 5014111) (leaf 140204578857083)) (leaf 464315605771))) (.fork (.fork (.fork (leaf 4407731) (leaf 132505178546321)) (leaf 51944013910)) (.fork (.fork (leaf 55401045) (leaf 1064700371882249584611865968782)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 120406925860891)) (leaf 43756789853)) (.fork (.fork (leaf 53942691) (leaf 831958574674898568059919335440)) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4456873) (leaf 138003407790235)) (leaf 443777786579)) (.fork (.fork (leaf 56728311) (leaf 1247918824308831417896466317432)) (leaf 72019286728707))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel))⟩,(monoC true 30 11 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 8 16 6 (by decide +kernel))⟩,⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 76425118900227)) (.fork (leaf 56892171) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 4456953) (leaf 138004481400955)) (leaf 445254361817))) (.fork (.fork (.fork (leaf 4260111) (leaf 120409073868827)) (leaf 44964896879)) (.fork (.fork (leaf 54319569) (leaf 841863304062557166928214392852)) (leaf 18143082831881)))) (.fork (.fork (.fork (.fork (leaf 681) (leaf 99517816021045)) (leaf 58384687)) (.fork (.fork (leaf 5218380) (leaf 141303419248849)) (leaf 464718308107))) (.fork (.fork (.fork (leaf 4407751) (leaf 132506252353737)) (leaf 52883652708)) (.fork (.fork (leaf 55450203) (leaf 1084492905179650891422031331382)) (leaf 65427854778423))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel))⟩,(endC h 22 true (by decide))⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 96211495673871)) (leaf 57613155)) (.fork (.fork (leaf 4522465) (leaf 139105066770555)) (leaf 457335431929))) (.fork (.fork (.fork (leaf 4309329) (leaf 124801751244899)) (leaf 49527799858)) (.fork (.fork (leaf 54893079) (leaf 990405230067978467210733617168)) (leaf 48934106603603)))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 107211444477955)) (leaf 39729766433)) (.fork (.fork (leaf 51533949) (leaf 713101823203087120943374598160)) (leaf 472235418401))) (.fork (.fork (.fork (leaf 4440461) (leaf 136905372803241)) (leaf 414783218435)) (.fork (.fork (leaf 56302275) (leaf 1178595087991454503742496931932)) (leaf 68727732084845))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(monoC true 27 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 24 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bothC h 15 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 25 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩,(incC false 20 40 10 (by decide +kernel))⟩,⟨⟨(monoC true 20 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 91819355463811)) (leaf 57219891)) (.fork (.fork (leaf 4489697) (leaf 138005018599635)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4276553) (leaf 123709622493337)) (leaf 47380054034)) (.fork (.fork (leaf 54663675) (leaf 931005867666333555936184696888)) (leaf 40133315338245)))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 102815008776219)) (leaf 58384743)) (.fork (.fork (leaf 48715557) (leaf 141304358969569)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4424081) (leaf 134702859460661)) (leaf 395990442709)) (.fork (.fork (leaf 55974555) (leaf 1134023806189555049689116655690)) (leaf 66528440279095))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,(monoC true 25 5 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨⟨(monoC false 10 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(incC false 8 17 2 (by decide +kernel))⟩,⟨⟨(monoC true 18 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 97318524526737)) (leaf 58006419)) (.fork (.fork (leaf 4555249) (leaf 140204444672183)) (leaf 461630923525))) (.fork (.fork (.fork (leaf 4366867) (leaf 131403384971311)) (leaf 51138609226)) (.fork (.fork (leaf 55220799) (leaf 1025081454921766890906921844766)) (leaf 57731273482311)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 119311039013061)) (leaf 42686259806)) (.fork (.fork (leaf 53565813) (leaf 817101480593356630685620125706)) (leaf 475457037097))) (.fork (.fork (.fork (leaf 4440549) (leaf 137997233135739)) (leaf 442032743119)) (.fork (.fork (leaf 56531679) (leaf 1228109365533442170262822191216)) (leaf 70926889607277))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(incC true 7 14 4 (by decide +kernel))⟩,⟨⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 86322064891931)) (.fork (leaf 57056031) (leaf 2832537685053138941085243776625896084418019386))) (.fork (.fork (leaf 4473271) (leaf 138004750229731)) (leaf 451160662759))) (.fork (.fork (.fork (leaf 4268551) (leaf 123709085524113)) (leaf 46173003905)) (.fork (.fork (leaf 54499815) (leaf 846815668756404478836625522758)) (leaf 35737953558581)))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 101716973494325)) (leaf 58384717)) (.fork (.fork (leaf 47601309) (leaf 141304224686305)) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4407779) (leaf 133606032564323)) (leaf 53823291506)) (.fork (.fork (leaf 55810695) (leaf 1119161876109595754168954421316)) (leaf 66526426882121))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(monoC false 4 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 17 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 96216999387271)) (leaf 57809787)) (.fork (.fork (leaf 4538777) (leaf 140200551768223)) (leaf 460020114175))) (.fork (.fork (.fork (leaf 4342049) (leaf 128107668906183)) (leaf 50198970428)) (.fork (.fork (leaf 55056939) (leaf 1010224360840251973481186525208)) (leaf 56630687899719)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 117110136316053)) (leaf 41877512257)) (.fork (.fork (leaf 52451565) (leaf 762606125262424593148619816980)) (leaf 473846227747))) (.fork (.fork (.fork (leaf 4440501) (leaf 136905641205941)) (leaf 437468783299)) (.fork (.fork (leaf 56367819) (leaf 1188499817268455153417690808416)) (leaf 69827109511271))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(monoC true 28 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩,(incC true 19 38 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (missingC h 29 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 30 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 95118293082253)) (leaf 57285435)) (.fork (.fork (leaf 4506001) (leaf 139103322218709)) (leaf 455724622579))) (.fork (.fork (.fork (leaf 4292977) (leaf 123710025113807)) (leaf 48588161060)) (.fork (.fork (leaf 54729219) (leaf 945862961526514563876414799934)) (leaf 44535120453641)))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 103915996946589)) (leaf 38118957065)) (.fork (.fork (leaf 50812965) (leaf 668530540958528860065840054278)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 4424165) (leaf 136903762026649)) (leaf 403910255337)) (.fork (.fork (leaf 56138415) (leaf 1148876064014398190837610709072)) (leaf 67626206978075))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(monoC true 25 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 4] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩,(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 21 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩,(incC false 13 27 6 (by decide +kernel))⟩,⟨⟨(monoC true 19 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 99516339658901)) (leaf 58203051)) (.fork (.fork (leaf 5014110) (leaf 140204578791547)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 4407727) (leaf 132503030849709)) (leaf 51809779796)) (.fork (.fork (leaf 55384659) (leaf 1059748007188411278803332268172)) (leaf 62129454243913)))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 119311441764505)) (leaf 43488321625)) (.fork (.fork (leaf 53926305) (leaf 827006209981051255601953849414)) (leaf 478275953455))) (.fork (.fork (.fork (leaf 4456857) (leaf 138001528610971)) (leaf 443643552467)) (.fork (.fork (leaf 56711925) (leaf 1242968575345848894931856703606)) (leaf 72018749857795))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩,(monoC true 30 10 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 15 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨⟨(monoC true 22 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 83022725570691)) (.fork (leaf 56924943) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4473241) (leaf 138004481728683)) (leaf 450892194535))) (.fork (.fork (.fork (leaf 4260137) (leaf 122609573945543)) (leaf 45501833335)) (.fork (.fork (leaf 54352341) (leaf 846815668756404478286534066198)) (leaf 35736342732817)))) (.fork (.fork (.fork (.fork (leaf 6425) (leaf 100617059360903)) (leaf 58384705)) (.fork (.fork (leaf 47235773) (leaf 141303956250857)) (leaf 465926415121))) (.fork (.fork (.fork (leaf 4407759) (leaf 132506789388489)) (leaf 53554823278)) (.fork (.fork (leaf 55777923) (leaf 1084509830362490931464203714614)) (leaf 66524816023605))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,(incC true 13 26 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(limitC h false),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩,(endC h 31 true (by decide))⟩,⟨⟨(incC false 2 5 1 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel))⟩,(incC true 23 47 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (missingC h 54 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 17 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 96214716899343)) (leaf 57645927)) (.fork (.fork (leaf 4530727) (leaf 139105067163771)) (leaf 458677773053))) (.fork (.fork (.fork (leaf 4334095) (leaf 125906229502117)) (leaf 49930502200)) (.fork (.fork (leaf 55024167) (leaf 1010214688548219814063071363096)) (leaf 56628003282983)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 109412615250051)) (leaf 40266702889)) (.fork (.fork (leaf 52091073) (leaf 747749031476021552104815771662)) (leaf 473577759523))) (.fork (.fork (.fork (leaf 4440477) (leaf 136905372803301)) (leaf 435857973953)) (.fork (.fork (leaf 56335047) (leaf 1188490447982663666200514658400)) (leaf 69826438291503))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 18 37 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (missingC h 27 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩,(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 28 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩,(incC true 28 56 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨⟨(monoC true 20 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 95115071037483)) (leaf 57252663)) (.fork (.fork (leaf 4489729) (leaf 138005287166179)) (leaf 455456154355))) (.fork (.fork (.fork (leaf 4292897) (leaf 123709890928797)) (leaf 48185458718)) (.fork (.fork (leaf 54696447) (leaf 931005867666333557036501762104)) (leaf 43435743043599)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 103915460059181)) (leaf 58384761)) (.fork (.fork (leaf 50059209) (leaf 141304358985919)) (leaf 470490374939))) (.fork (.fork (.fork (leaf 4424105) (leaf 136901614280857)) (leaf 400688636641)) (.fork (.fork (leaf 56007327) (leaf 1143928535577245169356555534414)) (leaf 67626072629275))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(monoC true 25 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,(endC h 59 true (by decide))⟩,⟨⟨(monoC false 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,(incC false 11 23 4 (by decide +kernel))⟩,⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 99513654485043)) (leaf 58039191)) (.fork (.fork (leaf 4563499) (leaf 140204578398331)) (leaf 462973264647))) (.fork (.fork (.fork (leaf 4407707) (leaf 131405666967751)) (leaf 51407077454)) (.fork (.fork (leaf 55253571) (leaf 1049843277800734667185862017064)) (leaf 61029942616163)))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 119311307448473)) (leaf 42951385169)) (.fork (.fork (leaf 53746059) (leaf 827006209981051255051862458382)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4440573) (leaf 138001260109979)) (leaf 443375084243)) (.fork (.fork (leaf 56679153) (leaf 1228113899115955198962762645616)) (leaf 70927023808577))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,(monoC true 29 11 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 21 42 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩,⟨⟨(monoC true 22 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 87421711769627)) (leaf 57088803)) (.fork (.fork (leaf 4489617) (leaf 138005018534011)) (leaf 452503003883))) (.fork (.fork (.fork (leaf 4276521) (leaf 123709622395033)) (leaf 46977351692)) (.fork (.fork (leaf 54532587) (leaf 901291679798411096616602468428)) (leaf 35738356228129)))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 101717107974297)) (leaf 58384725)) (.fork (.fork (leaf 47961801) (leaf 141304224751857)) (leaf 467537224469))) (.fork (.fork (.fork (leaf 4407799) (leaf 134702322065461)) (leaf 54494462076)) (.fork (.fork (leaf 55941783) (leaf 1124119076801887445821395845190)) (leaf 66527500755017))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(endC h 41 true (by decide))⟩,⟨⟨(monoC false 6 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 18 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 96218610196615)) (leaf 57842559)) (.fork (.fork (leaf 4538833) (leaf 140202833862815)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 4358523) (leaf 131403384741935)) (leaf 50735906884)) (.fork (.fork (leaf 55089711) (leaf 1015176725534081272640691126410)) (leaf 56631493189671)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 118211393151111)) (leaf 42414448713)) (.fork (.fork (leaf 53002939) (leaf 792339658304644129070137147440)) (leaf 475188568873))) (.fork (.fork (.fork (leaf 4440541) (leaf 137997098901595)) (leaf 440556167885)) (.fork (.fork (leaf 56498907) (leaf 1198399711211152762293703704676)) (leaf 70926621089857))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,(monoC true 28 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 33 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel))⟩,(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩,⟨⟨(monoC true 21 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 95119232573485)) (leaf 57449295)) (.fork (.fork (leaf 4522393) (leaf 139104933028021)) (leaf 457066963705))) (.fork (.fork (.fork (leaf 4292991) (leaf 123710025212121)) (leaf 48856629288)) (.fork (.fork (leaf 54860307) (leaf 965653078595662189055595044870)) (leaf 48933166964745)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 105015105904687)) (leaf 38655893521)) (.fork (.fork (leaf 51173457) (leaf 688339999733882083300511727622)) (leaf 471966950177))) (.fork (.fork (.fork (leaf 4424185) (leaf 136904298930329)) (leaf 408608449269)) (.fork (.fork (leaf 56171187) (leaf 1148880900271092483464258715728)) (leaf 68726792233005))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 23 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(incC true 27 55 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel))⟩,(incC false 16 33 8 (by decide +kernel))⟩,⟨⟨(monoC true 19 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 99517413531813)) (leaf 58383297)) (.fork (.fork (leaf 5021748) (leaf 140204713140347)) (leaf 464449839883))) (.fork (.fork (.fork (leaf 4407735) (leaf 132505178595473)) (leaf 52212482138)) (.fork (.fork (leaf 55417431) (leaf 1074605100974805312646807699506)) (leaf 62129856897071)))) (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 120407060602907)) (leaf 43891023967)) (.fork (.fork (leaf 53959077) (leaf 841863303177095435342177665044)) (leaf 7147429601283))) (.fork (.fork (.fork (leaf 4456945) (leaf 138003542139035)) (leaf 444985893593)) (.fork (.fork (leaf 56859399) (leaf 1247920940039696207939779362936)) (leaf 72020360470531))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 15 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 9 19 4 (by decide +kernel))⟩,⟨⟨(monoC true 23 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 72022507954179)) (.fork (leaf 56875785) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 4456951) (leaf 138003676356763)) (leaf 445120127705))) (.fork (.fork (.fork (leaf 4260105) (leaf 120407194820635)) (leaf 44562194537)) (.fork (.fork (leaf 54303183) (leaf 841863304062557165278745624596)) (leaf 11545476112387)))) (.fork (.fork (.fork (.fork (leaf 679) (leaf 99517815234611)) (leaf 58384681)) (.fork (.fork (leaf 5021876) (leaf 141302345490641)) (leaf 464584073995))) (.fork (.fork (.fork (leaf 4407743) (leaf 132506252353681)) (leaf 52615184480)) (.fork (.fork (leaf 55433817) (leaf 1079557465668652625655670014100)) (leaf 65426780774423))))) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 96210421866511)) (leaf 57465681)) (.fork (.fork (leaf 4522457) (leaf 139105066262651)) (leaf 457201197817))) (.fork (.fork (.fork (leaf 4301323) (leaf 124801482793059)) (leaf 49393565744)) (.fork (.fork (leaf 54876693) (leaf 980510172086854270676569718796)) (leaf 48933703852041)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 105015642808479)) (leaf 39058595863)) (.fork (.fork (leaf 51353703) (leaf 698225385127853240133640929290)) (leaf 472101184289))) (.fork (.fork (.fork (leaf 4432411) (leaf 136904835899561)) (leaf 411695833851)) (.fork (.fork (leaf 56187573) (leaf 1168690358751333830316596461656)) (leaf 68727060930605)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 89619258433539)) (leaf 57105189)) (.fork (.fork (leaf 4489631) (leaf 138005018599603)) (leaf 452637237995))) (.fork (.fork (.fork (leaf 4276531) (leaf 123709622460617)) (leaf 47245819920)) (.fork (.fork (leaf 54548973) (leaf 911196409186092210183895384112)) (leaf 37933755179011)))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 102814874558491)) (leaf 58384727)) (.fork (.fork (leaf 48142047) (leaf 141304358904033)) (leaf 467671458581))) (.fork (.fork (.fork (leaf 4407803) (leaf 134702322327605)) (leaf 54628696190)) (.fork (.fork (leaf 55958169) (leaf 1129071441495734758279360872520)) (leaf 66528305913909))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 96218744217647)) (leaf 57990033)) (.fork (.fork (leaf 4555177) (leaf 140203907735727)) (leaf 461496689413))) (.fork (.fork (.fork (leaf 4358529) (leaf 131403384938543)) (leaf 51004375112)) (.fork (.fork (leaf 55204413) (leaf 1020129090227928585098253926428)) (leaf 57731273482279)))) (.fork (.fork (.fork (.fork (leaf 4227457) (leaf 119310502125765)) (leaf 42548682827)) (.fork (.fork (leaf 53188935) (leaf 812149115899509319876720771140)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4440547) (leaf 137997233119323)) (leaf 441898509007)) (.fork (.fork (leaf 56515293) (leaf 1223161534459014884902752075886)) (leaf 70926889590849))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 85218258296859)) (.fork (leaf 57039645) (leaf 1267728283084220674326203465856))) (.fork (.fork (leaf 4473257) (leaf 138004481728715)) (leaf 451026428647))) (.fork (.fork (.fork (leaf 4260143) (leaf 122610110881991)) (leaf 45636067449)) (.fork (.fork (leaf 54483429) (leaf 846815668756404478836625424406)) (leaf 35737953542185)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 101716972740661)) (leaf 58384713)) (.fork (.fork (leaf 47421063) (leaf 141303956283609)) (leaf 466060649233))) (.fork (.fork (.fork (leaf 4407775) (leaf 132507191861423)) (leaf 53689057392)) (.fork (.fork (leaf 55794309) (leaf 1104319288916514748262704726078)) (leaf 66526426865737))))) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 96214717030447)) (leaf 57662313)) (.fork (.fork (leaf 4538769) (leaf 139105067229307)) (leaf 458812007165))) (.fork (.fork (.fork (leaf 4342043) (leaf 127008827564131)) (leaf 50064736314)) (.fork (.fork (leaf 55040553) (leaf 1010224359954776731096469012504)) (leaf 56628540203047)))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 113812943986823)) (leaf 41743278143)) (.fork (.fork (leaf 52271319) (leaf 757673105447744466510940487698)) (leaf 473711993635))) (.fork (.fork (.fork (leaf 4440493) (leaf 136905641074869)) (leaf 437334549187)) (.fork (.fork (leaf 56351433) (leaf 1188499817268455153417153937504)) (leaf 69826975162423)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 95115071168557)) (leaf 57269049)) (.fork (.fork (leaf 4497955) (leaf 139100905971885)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 4292929) (leaf 123710025097375)) (leaf 48453926946)) (.fork (.fork (leaf 54712833) (leaf 935920755438411884356153589818)) (leaf 44532435656713)))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 103915996749877)) (leaf 58399683)) (.fork (.fork (leaf 50436087) (leaf 653673446877058986333161201670)) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4424133) (leaf 136903761928345)) (leaf 402299445987)) (.fork (.fork (leaf 56122029) (leaf 1143928535577249675705230409806)) (leaf 67626072694811))))) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 99513654517813)) (leaf 58186665)) (.fork (.fork (leaf 4972718) (leaf 140204578660475)) (leaf 463107498759))) (.fork (.fork (.fork (leaf 4407711) (leaf 132503030833321)) (leaf 51675545682)) (.fork (.fork (leaf 55269957) (leaf 1049843277800734667185996234792)) (leaf 62129454243881)))) (.fork (.fork (.fork (.fork (leaf 4243787) (leaf 119311441666201)) (leaf 43354087511)) (.fork (.fork (leaf 53762445) (leaf 827006209981051255601953816590)) (leaf 476933612333))) (.fork (.fork (.fork (leaf 4456849) (leaf 138001394393243)) (leaf 443509318355)) (.fork (.fork (leaf 56695539) (leaf 1228113899115955198964373258352)) (leaf 70927023824991)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 80823165411331)) (.fork (leaf 56908557) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 4465183) (leaf 138004481663099)) (leaf 445388595929))) (.fork (.fork (.fork (leaf 4260129) (leaf 121510599237829)) (leaf 45099130993)) (.fork (.fork (leaf 54335955) (leaf 846815667870933741150711365654)) (leaf 22541129293829)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 100615582834823)) (leaf 58384693)) (.fork (.fork (leaf 5218508) (leaf 141303956250849)) (leaf 464852542219))) (.fork (.fork (.fork (leaf 4407755) (leaf 132506789388457)) (leaf 53286355050)) (.fork (.fork (leaf 55761537) (leaf 1084509830362490931463398277174)) (leaf 65427989127267))))) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 96211495673895)) (leaf 57629541)) (.fork (.fork (leaf 4522489) (leaf 139105067032699)) (leaf 458543538941))) (.fork (.fork (.fork (leaf 4325665) (leaf 124802288115811)) (leaf 49796268086)) (.fork (.fork (leaf 54909465) (leaf 990414902064898750246649135120)) (leaf 51129505521691)))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 109411541508227)) (leaf 40132468775)) (.fork (.fork (leaf 51714195) (leaf 732911281978543932467369525284)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4440475) (leaf 136905372803273)) (leaf 425253479199)) (.fork (.fork (leaf 56318661) (leaf 1183547452611514839356069757022)) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 92919001325703)) (leaf 57236277)) (.fork (.fork (leaf 4489713) (leaf 138005152948451)) (leaf 455321920243))) (.fork (.fork (.fork (leaf 4276601) (leaf 123709622509721)) (leaf 48051224604)) (.fork (.fork (leaf 54680061) (leaf 931005867666333557035696324664)) (leaf 40134925950981)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 103915459813421)) (leaf 58384753)) (.fork (.fork (leaf 49682331) (leaf 141304358969585)) (leaf 470356140827))) (.fork (.fork (.fork (leaf 4424089) (leaf 134705544077493)) (leaf 397601252055)) (.fork (.fork (leaf 55990941) (leaf 1143928535060736335292688089166)) (leaf 66528440279127))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 97318524526761)) (leaf 58022805)) (.fork (.fork (leaf 4555257) (leaf 140204577906811)) (leaf 461765157637))) (.fork (.fork (.fork (leaf 4407687) (leaf 131404458745903)) (leaf 51272843340)) (.fork (.fork (leaf 55237185) (leaf 1049828770395719859609753681960)) (leaf 61029808201775)))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 119311039013063)) (leaf 42817151055)) (.fork (.fork (leaf 53582199) (leaf 822053844696854088489839919116)) (leaf 476665144109))) (.fork (.fork (.fork (leaf 4440571) (leaf 138001260044443)) (leaf 442166977231)) (.fork (.fork (leaf 56548065) (leaf 1228113899115946189564484649072)) (leaf 70927023743041))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 87421443301511)) (leaf 57072417)) (.fork (.fork (leaf 4473337) (leaf 138005018271867)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 4276489) (leaf 123709085573265)) (leaf 46843117578)) (.fork (.fork (leaf 54516201) (leaf 886434585716887172541300916262)) (leaf 35738356211759)))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 101716973658265)) (leaf 58384719)) (.fork (.fork (leaf 47781555) (leaf 141304224751841)) (leaf 466329117457))) (.fork (.fork (.fork (leaf 4407791) (leaf 133606435217507)) (leaf 54225993848)) (.fork (.fork (leaf 55827081) (leaf 1119166711812874212685653246020)) (leaf 66527500754985))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 96217938911367)) (leaf 57826173)) (.fork (.fork (leaf 4538825) (leaf 140202699514015)) (leaf 460154348287))) (.fork (.fork (.fork (leaf 4358465) (leaf 129207986053219)) (leaf 50601672770)) (.fork (.fork (leaf 55073325) (leaf 1010224360840251973481320742936)) (leaf 56630687948871)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 118207768879239)) (leaf 42280214599)) (.fork (.fork (leaf 52631811) (leaf 767577834835439091427274178582)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 4440517) (leaf 136905641238745)) (leaf 440421933773)) (.fork (.fork (leaf 56482521) (leaf 1193447346517305449837751713954)) (leaf 70922862583841)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 95118829920301)) (leaf 57432909)) (.fork (.fork (leaf 4506025) (leaf 139104664461493)) (leaf 455858856691))) (.fork (.fork (.fork (leaf 4292987) (leaf 123710025212113)) (leaf 48722395174)) (.fork (.fork (leaf 54843921) (leaf 950815326183454880137596502112)) (leaf 44535523156041)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 105015105871919)) (leaf 38521659407)) (.fork (.fork (leaf 50993211) (leaf 688339998553290462583100424198)) (leaf 470893077275))) (.fork (.fork (.fork (leaf 4424177) (leaf 136903762043033)) (leaf 405521064685)) (.fork (.fork (leaf 56154801) (leaf 1148880900271092482364478193744)) (leaf 67626341195803))))) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 99516876496949)) (leaf 58219437)) (.fork (.fork (leaf 5014111) (leaf 140204578857083)) (leaf 464315605771))) (.fork (.fork (.fork (leaf 4407731) (leaf 132505178546321)) (leaf 51944013910)) (.fork (.fork (leaf 55401045) (leaf 1064700371882249584611865968782)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 120406925860891)) (leaf 43756789853)) (.fork (.fork (leaf 53942691) (leaf 831958574674898568059919335440)) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4456873) (leaf 138003407790235)) (leaf 443777786579)) (.fork (.fork (leaf 56728311) (leaf 1247918824308831417896466317432)) (leaf 72019286728707))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 76425118900227)) (.fork (leaf 56892171) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 4456953) (leaf 138004481400955)) (leaf 445254361817))) (.fork (.fork (.fork (leaf 4260111) (leaf 120409073868827)) (leaf 44964896879)) (.fork (.fork (leaf 54319569) (leaf 841863304062557166928214392852)) (leaf 18143082831881)))) (.fork (.fork (.fork (.fork (leaf 681) (leaf 99517816021045)) (leaf 58384687)) (.fork (.fork (leaf 5218380) (leaf 141303419248849)) (leaf 464718308107))) (.fork (.fork (.fork (leaf 4407751) (leaf 132506252353737)) (leaf 52883652708)) (.fork (.fork (leaf 55450203) (leaf 1084492905179650891422031331382)) (leaf 65427854778423))))) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 96211495673871)) (leaf 57613155)) (.fork (.fork (leaf 4522465) (leaf 139105066770555)) (leaf 457335431929))) (.fork (.fork (.fork (leaf 4309329) (leaf 124801751244899)) (leaf 49527799858)) (.fork (.fork (leaf 54893079) (leaf 990405230067978467210733617168)) (leaf 48934106603603)))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 107211444477955)) (leaf 39729766433)) (.fork (.fork (leaf 51533949) (leaf 713101823203087120943374598160)) (leaf 472235418401))) (.fork (.fork (.fork (leaf 4440461) (leaf 136905372803241)) (leaf 414783218435)) (.fork (.fork (leaf 56302275) (leaf 1178595087991454503742496931932)) (leaf 68727732084845)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 91819355463811)) (leaf 57219891)) (.fork (.fork (leaf 4489697) (leaf 138005018599635)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4276553) (leaf 123709622493337)) (leaf 47380054034)) (.fork (.fork (leaf 54663675) (leaf 931005867666333555936184696888)) (leaf 40133315338245)))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 102815008776219)) (leaf 58384743)) (.fork (.fork (leaf 48715557) (leaf 141304358969569)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4424081) (leaf 134702859460661)) (leaf 395990442709)) (.fork (.fork (leaf 55974555) (leaf 1134023806189555049689116655690)) (leaf 66528440279095))))) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 97318524526737)) (leaf 58006419)) (.fork (.fork (leaf 4555249) (leaf 140204444672183)) (leaf 461630923525))) (.fork (.fork (.fork (leaf 4366867) (leaf 131403384971311)) (leaf 51138609226)) (.fork (.fork (leaf 55220799) (leaf 1025081454921766890906921844766)) (leaf 57731273482311)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 119311039013061)) (leaf 42686259806)) (.fork (.fork (leaf 53565813) (leaf 817101480593356630685620125706)) (leaf 475457037097))) (.fork (.fork (.fork (leaf 4440549) (leaf 137997233135739)) (leaf 442032743119)) (.fork (.fork (leaf 56531679) (leaf 1228109365533442170262822191216)) (leaf 70926889607277))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 86322064891931)) (.fork (leaf 57056031) (leaf 2832537685053138941085243776625896084418019386))) (.fork (.fork (leaf 4473271) (leaf 138004750229731)) (leaf 451160662759))) (.fork (.fork (.fork (leaf 4268551) (leaf 123709085524113)) (leaf 46173003905)) (.fork (.fork (leaf 54499815) (leaf 846815668756404478836625522758)) (leaf 35737953558581)))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 101716973494325)) (leaf 58384717)) (.fork (.fork (leaf 47601309) (leaf 141304224686305)) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4407779) (leaf 133606032564323)) (leaf 53823291506)) (.fork (.fork (leaf 55810695) (leaf 1119161876109595754168954421316)) (leaf 66526426882121))))) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 96216999387271)) (leaf 57809787)) (.fork (.fork (leaf 4538777) (leaf 140200551768223)) (leaf 460020114175))) (.fork (.fork (.fork (leaf 4342049) (leaf 128107668906183)) (leaf 50198970428)) (.fork (.fork (leaf 55056939) (leaf 1010224360840251973481186525208)) (leaf 56630687899719)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 117110136316053)) (leaf 41877512257)) (.fork (.fork (leaf 52451565) (leaf 762606125262424593148619816980)) (leaf 473846227747))) (.fork (.fork (.fork (leaf 4440501) (leaf 136905641205941)) (leaf 437468783299)) (.fork (.fork (leaf 56367819) (leaf 1188499817268455153417690808416)) (leaf 69827109511271)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 95118293082253)) (leaf 57285435)) (.fork (.fork (leaf 4506001) (leaf 139103322218709)) (leaf 455724622579))) (.fork (.fork (.fork (leaf 4292977) (leaf 123710025113807)) (leaf 48588161060)) (.fork (.fork (leaf 54729219) (leaf 945862961526514563876414799934)) (leaf 44535120453641)))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 103915996946589)) (leaf 38118957065)) (.fork (.fork (leaf 50812965) (leaf 668530540958528860065840054278)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 4424165) (leaf 136903762026649)) (leaf 403910255337)) (.fork (.fork (leaf 56138415) (leaf 1148876064014398190837610709072)) (leaf 67626206978075))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 99516339658901)) (leaf 58203051)) (.fork (.fork (leaf 5014110) (leaf 140204578791547)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 4407727) (leaf 132503030849709)) (leaf 51809779796)) (.fork (.fork (leaf 55384659) (leaf 1059748007188411278803332268172)) (leaf 62129454243913)))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 119311441764505)) (leaf 43488321625)) (.fork (.fork (leaf 53926305) (leaf 827006209981051255601953849414)) (leaf 478275953455))) (.fork (.fork (.fork (leaf 4456857) (leaf 138001528610971)) (leaf 443643552467)) (.fork (.fork (leaf 56711925) (leaf 1242968575345848894931856703606)) (leaf 72018749857795)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 83022725570691)) (.fork (leaf 56924943) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4473241) (leaf 138004481728683)) (leaf 450892194535))) (.fork (.fork (.fork (leaf 4260137) (leaf 122609573945543)) (leaf 45501833335)) (.fork (.fork (leaf 54352341) (leaf 846815668756404478286534066198)) (leaf 35736342732817)))) (.fork (.fork (.fork (.fork (leaf 6425) (leaf 100617059360903)) (leaf 58384705)) (.fork (.fork (leaf 47235773) (leaf 141303956250857)) (leaf 465926415121))) (.fork (.fork (.fork (leaf 4407759) (leaf 132506789388489)) (leaf 53554823278)) (.fork (.fork (leaf 55777923) (leaf 1084509830362490931464203714614)) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 96214716899343)) (leaf 57645927)) (.fork (.fork (leaf 4530727) (leaf 139105067163771)) (leaf 458677773053))) (.fork (.fork (.fork (leaf 4334095) (leaf 125906229502117)) (leaf 49930502200)) (.fork (.fork (leaf 55024167) (leaf 1010214688548219814063071363096)) (leaf 56628003282983)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 109412615250051)) (leaf 40266702889)) (.fork (.fork (leaf 52091073) (leaf 747749031476021552104815771662)) (leaf 473577759523))) (.fork (.fork (.fork (leaf 4440477) (leaf 136905372803301)) (leaf 435857973953)) (.fork (.fork (leaf 56335047) (leaf 1188490447982663666200514658400)) (leaf 69826438291503)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 95115071037483)) (leaf 57252663)) (.fork (.fork (leaf 4489729) (leaf 138005287166179)) (leaf 455456154355))) (.fork (.fork (.fork (leaf 4292897) (leaf 123709890928797)) (leaf 48185458718)) (.fork (.fork (leaf 54696447) (leaf 931005867666333557036501762104)) (leaf 43435743043599)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 103915460059181)) (leaf 58384761)) (.fork (.fork (leaf 50059209) (leaf 141304358985919)) (leaf 470490374939))) (.fork (.fork (.fork (leaf 4424105) (leaf 136901614280857)) (leaf 400688636641)) (.fork (.fork (leaf 56007327) (leaf 1143928535577245169356555534414)) (leaf 67626072629275))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 99513654485043)) (leaf 58039191)) (.fork (.fork (leaf 4563499) (leaf 140204578398331)) (leaf 462973264647))) (.fork (.fork (.fork (leaf 4407707) (leaf 131405666967751)) (leaf 51407077454)) (.fork (.fork (leaf 55253571) (leaf 1049843277800734667185862017064)) (leaf 61029942616163)))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 119311307448473)) (leaf 42951385169)) (.fork (.fork (leaf 53746059) (leaf 827006209981051255051862458382)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4440573) (leaf 138001260109979)) (leaf 443375084243)) (.fork (.fork (leaf 56679153) (leaf 1228113899115955198962762645616)) (leaf 70927023808577))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 87421711769627)) (leaf 57088803)) (.fork (.fork (leaf 4489617) (leaf 138005018534011)) (leaf 452503003883))) (.fork (.fork (.fork (leaf 4276521) (leaf 123709622395033)) (leaf 46977351692)) (.fork (.fork (leaf 54532587) (leaf 901291679798411096616602468428)) (leaf 35738356228129)))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 101717107974297)) (leaf 58384725)) (.fork (.fork (leaf 47961801) (leaf 141304224751857)) (leaf 467537224469))) (.fork (.fork (.fork (leaf 4407799) (leaf 134702322065461)) (leaf 54494462076)) (.fork (.fork (leaf 55941783) (leaf 1124119076801887445821395845190)) (leaf 66527500755017))))) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 96218610196615)) (leaf 57842559)) (.fork (.fork (leaf 4538833) (leaf 140202833862815)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 4358523) (leaf 131403384741935)) (leaf 50735906884)) (.fork (.fork (leaf 55089711) (leaf 1015176725534081272640691126410)) (leaf 56631493189671)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 118211393151111)) (leaf 42414448713)) (.fork (.fork (leaf 53002939) (leaf 792339658304644129070137147440)) (leaf 475188568873))) (.fork (.fork (.fork (leaf 4440541) (leaf 137997098901595)) (leaf 440556167885)) (.fork (.fork (leaf 56498907) (leaf 1198399711211152762293703704676)) (leaf 70926621089857)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 95119232573485)) (leaf 57449295)) (.fork (.fork (leaf 4522393) (leaf 139104933028021)) (leaf 457066963705))) (.fork (.fork (.fork (leaf 4292991) (leaf 123710025212121)) (leaf 48856629288)) (.fork (.fork (leaf 54860307) (leaf 965653078595662189055595044870)) (leaf 48933166964745)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 105015105904687)) (leaf 38655893521)) (.fork (.fork (leaf 51173457) (leaf 688339999733882083300511727622)) (leaf 471966950177))) (.fork (.fork (.fork (leaf 4424185) (leaf 136904298930329)) (leaf 408608449269)) (.fork (.fork (leaf 56171187) (leaf 1148880900271092483464258715728)) (leaf 68726792233005))))) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 99517413531813)) (leaf 58383297)) (.fork (.fork (leaf 5021748) (leaf 140204713140347)) (leaf 464449839883))) (.fork (.fork (.fork (leaf 4407735) (leaf 132505178595473)) (leaf 52212482138)) (.fork (.fork (leaf 55417431) (leaf 1074605100974805312646807699506)) (leaf 62129856897071)))) (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 120407060602907)) (leaf 43891023967)) (.fork (.fork (leaf 53959077) (leaf 841863303177095435342177665044)) (leaf 7147429601283))) (.fork (.fork (.fork (leaf 4456945) (leaf 138003542139035)) (leaf 444985893593)) (.fork (.fork (leaf 56859399) (leaf 1247920940039696207939779362936)) (leaf 72020360470531))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x441fd83fd07fe100420c84a1094a12a420184050822118c00b8019004e051401d8045051a0a4c14c829f055a0b240b7817105d205cc0bb817b05ee0bfc0c58195033e06a4024825b04d6096411e860d027e050413981390c2610241c386170c1e0aa42108423084e097418781bf063207240e981dd03ce07c430d82030c2a0d8c30e81ab061206840cb818d06020be40be82f102f20a5c0ba840d09020bac15f82e7052210cc30f8219041e0d44102834b05860d0c16084cb03e60b2c0f4836b03be08d41b9832704760de415a823f07be091c1298611059e14742cf85bd0b9e118424a82a507160fa42b7858d05160fdc14082cd09ae17fa30fc009002a001c00984a3094a0b240248259047a08dc30a83630c3e13cc30c82c506b60d94117836d046a0b2c11d853d06fa0b4230fc0010016002400a8003001e001c00983fb07fa0ffc20084a3094a100c202841108c60a341498299053e0ab4164816f02e20ba40b9817702f60bdc17f818b032a067c0d4804904b208f411b86130812185c154830f037e0c640e481d303ba079c0f8861b040618541b1861f05960db41b58365046a0d6c1bc82c50a4e0b3a30ac0010016000c00783fb07fa0ffc2008403080a1044231828d05260a6414f82ad02de05c4174817302ee05ec17b82ff031606540cf81a90c26102430b82a9061e06fc18c81c903a607740f381f10c36080c10f82190c29184e000800b0006003c1fd83fd07fe100420184050822118c146829305320a7c15682c902de05c417481730c260be4180818d032e06840d581b5037e0c640e481d303ba079c0f8861d06c6087c10c8615040607ec0f981e903be07540e5831b038206dc18881ad0552068c228845303320a5414b818f05da0c0c17d82f28c3b00040058009002a001c00984010946129423182ad0592012412c823d046e187430884f10c2e0aa430d83110406070418d81cb03aa077c0f481f30c3e0b2c1b6836b06ca08d41bc82cf0a4e149416282bf06b60d0c10c820f0409187e0048015000e004c25084a30592012412c85290996133416782c3058a0de41a88235043208bc1b2835a8c3b00040058009002a001c00980050802128c2528463055a0b240248259047a08dc27984ef07be185c15a82a90622070418d81cb065207840f581f503fa081410782190c320b141ad8365045e0db411a82cb047614f41be82d08c33002400a800700261294024853b099a0b44165837d06d608ec11a460f8002002c00480150006003c003801307f60ff41ff84010942128c2528403080a1044231828d05260a6414f82ad059205bc0b882e902e605dc0bd82f705fe062c0ca819f0352012412c860f0812185c154830f037e0c640e481d303ba079c0f8861b0406186416285270a76133425682cb05860d4410c821f06c60dac11a823b06f20df416784f305a1186e000800b0006003c1fd83fd07fe100420184050822118c146829305320a7c156816f02e20ba40b9817703f60d040f982bf03d212040ef829703aa0bc40e582f906360c040e0818d0622065c0d581a08c33002400a80070026128425282c900920964106821706b20d8c30c82cb0a5214f426582c306a208641ad8365045e08d411d837906fa0b3c27982d08c33002400a80050592012412c823d046e0db41b58365046a0d6c11d8379043208fc1be820f0486092412682050c3213cc1ef82d1056a14e419382bf03be0d0c0f981e88c3300040058009002a001c002801107f60ff41ff84010722105c20184050822118c00b801f00420514018803500720a341498299053e0ab40b7817105d205cc0bb817b05ee0bfc0c58195033e096c131860d028209cc09c82cf0c2214941f283e7057e159c1a0834307520ec41d78265069607cc16081e903be0cb40ea81cb06420c6c0e0831103560c240d082a5032e113c222818d06020be40be82f102f20a5c0ba842d08c20bac1738291086618642d28277091a122c15b82b10af215c413f827b0b6616b405c80e101a9186600b801f04b6098c306813f0282034c08780e1023202fc08385c30886169a30bc0010016002400a8003001e001c009800507f60ff41ff84010946129420184050822118c146829305320a7c15682c902de05c4174817302ee012412c823d046e148c28685030906114c16582c5057e0a5c1b682f106ca0be41ad8301043206341078197040a06841a181ab03e606d40f481bf03be0c640e481d3064e077415a81e707be07c4167834106f2080c11a861506d60d8a307c0010016002400a8003000e004c1fd83fd07fe100425184a50822118c00f8299053e0ab416482630ac60184039804f0ac213bc278861106c6087c10c861305f20c040c68197034206ac0da81bf063207240e981dd03ce07c40fc82010416085430a820303f607cc0f481df03aa072c18d81c106220aa428685030c1e0b2c162823306ae0da41b04615800e004c25084a3041a0d4410b82c306b212b416246138002002c001800f07f60ff42018405051a0a4c0b7817105d205cc0bb817d05e20bb414b840f052918460048015000e004c2528049045a08cc30882cf0a7e14a416882cb06fa0dac11d82348c23002400a800700261294024825906ee0de41be823505a20dac29e82ca8c1f002400a80490a4614dc16782d106fa0dda306c13d0275) (ReplayFast.packedGroup 4 0x132c0f982cb03d20dac0ef823506e60c9c11d82b5047e0f7c12386110c320b341fb83c70add1866000800b0006003c1fd83fd07fe100420184050822118c00b801f051a0a4c14c829f055a0b240b7817105d205cc0bb817b05ee0bfc0c58195033e06a412d82630c1a050430984090c2e0aa418781bf063207240e981dd03ce07c430d861506c618740d581a1032e063418082f905e20a5c206861f0432083c1a582c10c32135c26f85ac8c3300040058009002a000c00780070026001400883fb07fa0ffc200837f0722128425284a9080610142088463002e006400f814500620a341498299053e0ab4164816f02e20ba40b9817702f60bdc17f818b032a067c0d4804904b6098c12c860d028209cc09c861308120e941c386170c1e0aa4213825d061e06fc18c81c903a607740f381f10c36080c30a83630c3a06ac0d08197031a0c0417c817d05e205e414b8175081a120417582bf05ce0a44219861f0432083c1a8820506960b0c1a182c1095a132c0f982cb03d20dac0ef832d046a0c9c11d8379056a08fc1ef824b0c220b3c29a85190a3a035407d8107025603840828119026e02d405c80bb0186033407b810f026a16942d18277091a122c20f8575056e17c41cb861908ba16cc24e85410c0d1866000800b0006003c0038013000a)) (q (ReplayFast.packedGroup 2 0x514146829305320a7c15682c902de05c4174817302ee05ec17b82ff031606540cf81a9009209ac12c823d0c1a04fc13981390c2610241c386170c1e0aa4211830f037e0c640e481d303ba079c0f8861b040618541b1861d035606840cb818d06020be4178829709020afc30f8219041e0d4410282c30686) (ReplayFast.packedGroup 1 0x40058003001e001c009800500220fec1fe83ff0802106425084a5080610142088463004e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x1100000001000000001000200008000012081000000020401810241000260 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1100000001000000001000200008000012081000000020401810241000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x5dc12d82630c2204fc0a082730272185c0de831704060d241a082c103e2079c0ee81d303920c7c18c82b1037e123c18781a9033e06540c5818305f205f41788179052e05d420682eb05ce0a44219848b0b4a043c08c81070b5a112c2d4461f8002002c00480150006003c0038013000a00441fd83fd07fe10041ca83a70832128420184050822118c00f802700760114146829305320ab4164816f02e20ba40b981770092098c13582590c2204fc0a083890c2a0f9427984ff0a0214942408483059e0a5c154837905e2187c11a82f9047e0dac0c18241048e0d8c0c585650ade0d640ca8281079a0a2c10b819f041a06a4101830f03f606fc0f9831903d207240ef81d303aa077419081e7056207c40fc82010692082c1a782c1042a0b0c24783570bd60d84089836902320dc408682cd09ae13ac2ff46158002002c00480150006003c0038013000a0fec1fe83ff0802128c2528403080a1044231828d05260a6415682c902de05c4174817302ee185c0de8317038e18541b2861b0552183430e83f307be0ad419281dd03ce07c430782cb0c420afc28284810c260b1414b836305e20d6417c8217030608340c58203032a07ec0cf81f3035207a418781df037e0c9c0e483188c43002400a80070026128425182c900920d04101820d042e1884162853b095a0b44161837d06a208ec10c8235043e0dac1b146218002002c0038013000a00441fd83fd07fe10041d384190942100c202841108c60094013814500760a341498299055a0b240b7817105d205cc0bb817b05ee06040c48193033a01241358259047a184409f814104e60e2409c835b06b208641b1820f06a20dac102834b058608d41b98343058208ec0f9823f06fa07a4120824705a2077c2b2856f064e0a041e68269071a0724166831909ae13ac26f8553037e17fc18780df060e038415280bf088a111c29985c48c1f002400a800700261284251850f0996133415f82c3058a0d041ad820304320d4230ec0010016002400a8003001e001c0098005002210041c283a70832128425184a508c6007c013803b055a0b24024826304d6184409f81410712185c0de8317038e07440ed81e503de166402e809d00e60284030806300ca019c03880910ac615942058281079a18742b7838d0c1e133c31082cb0a5214f428784cb099a0b3c16882bf05860b141be833f06ee0804119834f045a085c1b183588c4300040058009002a003c00380130802128c201840508c6005c00f82ad0592012412d826304b218440a08617037a0c5c0e381d103b607940f7862106fa0b4429d85390a7e0b1415f82cf067e0de4100823504160dac10a836306ae0d641b0821706d208341b88349059a0b0426b855309be17fc06f813501c204dc05b812b0b5e10342d646218012005400380130942128c164823b046a0dac1b1821f0432187c15f86210a52132c26682c3058a0d4410186188c3f00040058009002a000c007800700260fec1fe83ff0802128c20184050822118c146829305320ab4164816f02e20ba40b981770a4a141424082cf058a0a5c1bb82f104660be41b4818306c2062c1ab8195042a067c10581a904020c3c0fc81bf03e20c640f381c903ba074a310c0010016002400a8007002610042518463055a0b2430b81bd062e071c0e881db03ca07bc15f833f0402082c10a8621059e187c1bb853b04660b141b4836106ad1886000800b0012005400780070026128c2018405002e007c164825b04c618440a08527058a0d641ab821706c208341b4834906e20b0416684df09ae15342ff80df026a038409b80b7025616bc20685ac8c3f001c00984a10946129416482cf0c160ddc256823305860da41a78361043a085a30ec04505161672306c009002a000c007800500220e141d38419003e009c0a2804504c609ac308813f04e60e2409c84ef0812158c30680970156108c05080b3011e02b405885650ade0f34145859c8c3700040058009002a000c0078007002600140088401070a0e9c20c84a3094a118c00f8027028a011415682c90092098c1358611027e09cc1c481390c2e06f418b81c703a2076c0f281ef03ee07fc10482130a4614dc286850309060b4416582c506fa0d5411d835f046a0d9c1b5823106c60d6410b820d0406186415f84ef08120b3c2b1860d06ea02ac211837b0166090412380b10aca15bc1e6828b0b391866000800b000a100423182ad0592185c0de8317038e07440ed81e503de0cfc1a0820103e2082c0f3821503ba0d5c1928361056a0da41ef823306ee0b3a30bc0010016000c00783fb07fa0ffc201840508220a34149829902de05c4174817302ee05ec17b81810312064c0ce81a703660c340d482a9033e114c0ca829703160bc40c182f88c2b002400a8007002612940248259047a08dc117836d046a0b2c11d853d06fa0b42309c009002a001c00984a5009214e428782d105960df41b5823b0469184609e813a8c1f000400580070026001400883fd07fe0e0420c84a5027e05042b584410ad11836000800b0012005400180070026001400883fb07fa0dfc1c88385072a0e9c20b84a10946007c017803104c6158c0308085012e0294039808b0142029c027805100ae01ec03f808f014615841ed83dd09de0f5c2c7857504ee15f41da82750aee159c1d9838f0ac9) (ReplayFast.packedGroup 4 0x71c0e881db03ca07bc30a84f309e20d6c10c820f040a187c15f833f068608040f9820b03d208540ef835703aa0d840e58369063608cc0e0860d047e08ec1bb8235059e0dac291836305520d641888217035608340d0861b032e10ac216818d05220a5c0c282e705f60bac179817902e91836000800b001200540078007002600140088401074e105c20c84a108c6005c00c801d003e009c01d8045055a0b24024825b04c609ac12c8611027e05041c48617037a0c5c0e381d103b6079430a83e507ce13cc1208243048e09442b285670ade0a041e283cd0766097414583f90c1a13e429184f7059e0de411a837106d60b341b184d706b2085c106834f04060d2416183410582129c27581f1066e137c19885ff020604d4082813701d604ac2e085ad08d611b413082bb057a16241d185868c1b00040058007002610041ca84a108c60ab4164804904b208f430881410c2e06f418b82a90c3608341a8821705860d641b1836b06e60b3426b84eb0c1a137c26c82c105620d2c18f834103a607c40f381dc8c1b0004005800f0806101400b801f04b6098c30881410bfe037c09a80e1026e02dc09585ad0b56103421d85ae8c370004005801107f60ff41ff8401070a0e5420184050822118c00b801f028a0a341498299055a05bc0b882e902e6)) (q (ReplayFast.packedGroup 3 0x184416585290a1e143426584cd059e0afc15482c3058a0de419f8235040208bc1a78365042e0d6c1ac821906c60d44116861b046609741bb8567048608fa308c0010016002400a8007002600140088401074e105c25084a308c6006415682c90092096411e82370c2e06f418b81c703a2076c0f281ef0c2a0f941f384f309e20db41b28611058a149c2828503095a0b3c15f82a905860de419f823504020dac1a78363042e087c10e821906c20d441b4861b046609741bb8567048608fa308c0010016002400a83fb07fa0ffc2008385080610142088463028a0a341498299055a0b240b7861104e604e430b81bd062e) (q (ReplayFast.packedGroup 1 0x2c0048015000e004c002801108020e9c20b84a1094612942318019055a0b2402482590c2e06f418b81c703a2076c0f281ef0c2a0f941f384f309e2) (ReplayFast.packedGroup 0 0x2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x1100000001000000001000200008000012081000000020401821241000220 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1100000001000000001000200008000012081000000020401821241000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xa341498299055a0b240b7817105d205cc0bb817b05ee06040c48193033a069c0248259047a08dc306814105520c340de8317038e07440ed81e503de187c148861d05ce146430882eb0a1e1414240817505960b1414b817906da0bcc1b282fb06b6061410c818d041e065c10281a103fa06ac0fa831103d607040f0831b0396075419481df056a07a41ef81f3059e07ec1bc8203046a08341b5821706c60d6230fc0010016002400a8003001e001c009800500220e4425184a508c6105400f8029028a00c401a800d05920124131860d027e0504139844d087e04e421784350b6a035c07e8109023a03840828119024e02d405c80ed021e047c21586130b4609dc20f861f081a12042d6859f0b4e0afc13d826d08ea11ac268833f0b96189c24386250b660864295821f06c618a427982d106fa08ec11a822f06d60d94165835b099a0b12314c009002a001c00984a3094a0b2402482590c2e0d941ad82c50a4e133416782cb06f208d41b546278002002c0038013002212a42318415028a18340a08273089a10fc09c842f086a16d406b813101c204dc061812f0b9e12542ef4625800e004c00884a1082a0514306814104e6113421f8139085e10d42da80fd023a041409380f30242123423782c10bc20d241a882c309c217ba311c015000e004c00884a9082a0514306814104e6113421f8139085e10d42da80d701c2033428584b70be1187e000800b001200540078007002600441fd83fd07fe100425184a50952100c202841108c610540138145051a0a4c14c82ad059205bc0b882e902e605dc024826b04b208f411b860d028209cc226843f027210bc21a85b501ae038405b80bb0182032c06682970b5e0bc429285390a1e141417c82cb0bda0b140c1836d03160d940ca835b033e08640d4820f061e08140df81fd063207d40e481eb03a607840ee81e703e207e4100820b042a0d5c1b08369046608e430f84450c420df416883e507ce13cc2e482cf0b7a0de42f88235091a0dac160836306920d6410b820c8c430014164823b06ee08d4167836b07be0d8c15a8359064e085c0ef820d03d2080c0fd81f28c3f00040058009002a001c009800500220e442508463082a007c0148145006a00ec00682630c1a04fc0a08273089a10fc09c842f086a16d406b80fd023a03840828127016a03b4079811f0b5a167c2d3827b04da11d423584d10b9617bc14084e10c3e0b3c27983df05a20ad41bd832904920c842b882b08c3f012412c860d027e0de41bb8371047e0df4166825705a20fdc1f583c70b291876000800b00120054001800f000e004c002801107f60ff41ff840106fe128c2528403080a10442318415028a0034146829305320ab4164816f0092096411e82370c1a0504139844d087e04e421784350b6a03f408280e301d20a442d082e70b760bac22f8507086205d4162817902fa0be40c1818b032a067c0d4830f037e0c640e481d303ba079c0f8861b0a4a143c24082cb052e0db4179836505f60d6c0c28219031a083c0cb8205034207f40d581f5062207ac0e081e10636072c0ea832903be0ad40f483df03e60b3c0fd8379040608d4106836b042e0d8c1ac461b8002002c0048015001e001c0098011094212a420184050822118c20a801f0052051401c82630c1a04fc0a08273089a10fc09c842f086a16d406b80fd023a03840828127016a02dc05c80c30192032c079811f057e16bc1a0840d0b5a16cc2cf85a704fe122413684d10c32173c255848f08e217bc2f2853d0bd9186600480150592012424c852d05820d2c107821906b60d941178617046a13cc11d837d05a11856000800b00120054001800f000e004c00883fb07fa0ffc200837f072212842518403080a10442318415003e00ac0a28031051a0a4c14c82ad059205bc131860d028209cc226843f027210bc21a85b5023a049c08f856300c2021404b807301160284027805900f601fc04685610ab211f41ed83dd09de13c41ec83d704de163c2ba827707420e6c309829105ce0bac0ba817902fa0be40c1818b032a067c0d4860f0552184418781bf063207240e981dd03ce185421d840f0b4e0a5c23682f30b0a0bec15e8185031a065c0d081ab0622070418d81cb03aa077c0f4833b03fa081410782190c2e0d94110835b04360b141a984ad0585185e0048015000e004c252804904b208f411b822f06da08d416583790a520b3a30ac001001600540078007002600441bf84a30952100c2028463082a007c0a2800d05920124131860d028209cc226843f027210bc21a85b501ae03f408e80e1020a049c05a80b70172030c07180e9023e16842d785bb085a103422f85070b5a16cc2cf82c50912173c2c284990a5a0af416082d106720df40fd823b069608d4107822f04320d941ad460f8002002c001800f00220dfc2018415028a0034306814104e6113421f8139085e10d42da80fd020a038c22885a10c1d184e0088415003e0514131860d028209cc226843f027210bc21a85b502120464087842b0b491846000800b001e00442018405082a007c0a282630c1a04fc0a08273089a10fc09c842f086a16d406b811d01c2049c05b811f08b2116c2d3840d0b5d183e00a800f002210540a2860d028209cc226843f027210bc21a85b501fa041407484f909ea16ea306c13d0275) (ReplayFast.packedGroup 6 0x9cc226843f027210bc21a85b501ae038405a80b70c3a0e0c213825d0c2e186430f85af07ba13bc20483d7081a158c2cf8061010a025c136807301160284025805700fe02342ad858f0ab209d41ce857a8c2f000c0078011082a007400f814504c618340a08273089a10fc09c842f086a16d408e8127023e18741c1843b0816169c13086148c33000c007861d070611f423f861e8c3b00040058009002a000c0078007002600141fd83fd07fe100425184a508061014208846300360a341498299055a0b240b7817105d205cc0bb817b05ee06040c48193033a069c024861d07320e1c12f83930c1e0aa418681bd062e071c30c82c50c2e13cc29084ef07be0ad419281dd03ce07c40fc8201041608541ab83610c2214e4287848105a20b2c14b837d06d20bc411982f90c42060c0e4818b063206540df819f061e06a2308c0010016000c007801106fe100c20a8145001a18340a08273089a10fc09c842f086a16d407e810501c603a430882bf0c4a10b420785a10c36117c2dd46258002002c00a800f000e004c00883fb07fa0ffc20084a5080610142088463082a0514146829305320ab4164816f02e20ba40b981770092096411e82370c1a0504139844d087e04e421784350b6a035c07e80e1020a02dc07582970b5e0bc421d82f90306062c0ca819f03520c3c0df831903920c9c0ef81e903e60d0c102820f04320d6c1b2836d0596145428885c08c2f0b2430b83650c491866000800b00120054001800f002600441bf8403082a007c0128027028a0034131826b0c1a0504139844d087e04e421784350b6a035c07e811d01c2041409380bb0182038c074811f0a1614ec28285070c2216ec2d0843b081e169c22284070b7a09a42e446258002002c0048003001e00441fd83fd07fe10041bf8391080610142088463082a007400f8145006a0a341498299055a05bc0b882e902e605dc131860d027e0504139844d087e04e421784350b6a0474093811f06b60864107820503fa07d40f581e103ae073418e81c30626189421d840f08fe16ac2d3829704f61114236826105e20be40c1818b032a067c0d4830f037e0c640e481d303ba079c0f881f90c320ac4190832303aa0ca418d81df056a07040f4831103e60cec1848343057a0a9415f838b071a0f0c1d483db07ae15b42ba805500e601aa30cc0010012000c003801307020e4425084a5059211dc24782c106960d240fd8341041a0d440f982bf042e0b0c19983db07b20d6426582bb06c60b2c2bf836b049e08d411f823a8c4b00040058009002a003c003801300220fec1fe83ff08020dfc2528403080a10442318415003e0514006828d05260a6415682c902de05c417481730092098c12c860d028209cc226843f027210bc21a85b501ae03f408480e1020a046405b80e302260a542d082ed02fa0be40c1818b032a067c0d4830f037e0c640e481d303ba079c0f881f90c4a186414b85af05e613fc28085250a1e0bec16782cb030a0de40c68235032e0dac0d0836303560d6418882170382083418d834906460b04158848f0bcd1866000800b00120054001800f000e004c00884a1095210442318415003e00a40a2803904c6183409f814104e6113421f8139085e10d42da80d701fa04740708105024e02d405c80c30192032c07480f3023e10b420684810b3e16b42d3861104da13442dd845f0a0e16cc13f84890c32173c2478471095617942f7853d0bd918662348619056207ec19081f303aa07a40ef46258006003c0088415003e00a40a282630c1a0504139844d087e04e421784350b6a035c07e811d026203840828127026e02d405c80e9023e04bc312842d081a12042cf85ad0c2209b423a86270b76177424d845f0b651896000800b00120054001800f000e004c002801107f60ff41ff8401082e128c2528403080a10442318415003e051414c82ad0592012413182590c1a0504139844d087e04e421784350b6a035c08e80e1024e02dc08f82970b5e0bcc292850f08fa0bec16782cb0ac206141bc80750152063411a808b0166065c1b58089015e06841b1859903560c2c1ac83e507ce0c4410b8567038208341d4831b06920a9419182c1088a0ac424885ac8c3b00040058009000600441fd83fd082a007400f8145006600d4131860d028209cc226843f027210bc21a85b5023a049c08f861d0ac61854030809704c201cc05085ad009a013c02c808d04f6157c2ae85610ab209e41d583c107ba0f642c5461d8002002c00480150006003c0038013000a00441fd83fd07fe100420b84a3094a12a420184050822118c20a8145007a0a341498299055a0b240b7817105d205cc0bb817b05ee06040c48193033a069c0d881bb062a07140e781d903c607b40248259047a08dc306814104e6113421f8139085e10d42da80d701c202d405d80cd0812102c30f84fb0a4614dc28685030906114c27a860f05960b1415f82970856184c1b6833d05e216f41b282f905060d6c0c186230be208640c5859f091a083c0ca84450582067c1a3834b0352082c1a081b3042a07c40de835703ce0c5c1b081dd038e0da40e983250466072415a831907be06fc16781b506ee0c2411f82a504860e341d485668c3f00040058009002a000c00780070026001400883fb07fa0ffc20084a3094a100c202841108c6)) (q (ReplayFast.packedGroup 3 0x12942548403080a10442318415003200740168145005e00c4146829305320ab4164816f02e20ba40b981770092096411e82370c1a0504139844d087e04e421784350b6a035c07080b50176033430e8383084e097430b84fb0a6e1434281848308a613d430785bd05960b1414b86130be20db417882770c46123413a836505f2167c160855b06b6060c130804b010608640c5861500e6022c107819508120e9403580790696067c15f81a9068206cc0f881bd03ce0c5c0ee81c7064a0ad42ba82710ae5185e000800b00120054001800f000e004c00883fb0942128c2018405082a006400f8029028a00bc131860d0282) (ReplayFast.packedGroup 0 0x40058009002a000c0078007002600441fd83fd07fe10041bf83910946)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x1100000001000000002000200008000012081000000020401810241000260 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1100000001000000002000200008000012081000000020401810241000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x2304cd)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x2000000000000000000000000000000020000000000 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x7f40fa81eb03c20ca40e5831b03820c440d581a1032e06340c282fb0c4a0afc2d78343081a10b40f985ad0b3e07a413d826d03be0c9c0e4831f063206fc18781a9033e06540c5818305f205f40bc817505d60b9c14885a504ee11d415883bb0ae2164404980a101351896000800b00120054001800f000e004c00283fb07fa0ffc20084a3094a0f841de83bf080610142088463002e007c0a18031051a0a4c14c82ad056a05bc0b882e902e605dc024825b04c6096430a827302721494287850509020b3c16582c5052e0de417882f3046a0be40bc836b030605d4113818b05d60d6c0ca82e70432067c148820f035210ac2d2830f04ee06fc18c81c906420c9c0ef81e903e607ec101834b041a0b0410b848b06b20ac411283bb06d216441198255047e0dda30cc0010016000c1fd83fd003e098c2b08563009e01cc03046278002002c0018007000a00441fd83fd082e0efc1cc838707061584027807500e6022c03780890b220ec42b3461f8002002c002801107f60ff41ff8401077a100c202841108c6005c00f8143051a0a4c14c82ad056a05bc0b882e902e6096c1318615028209cc09c860f0432083c10281fd03ea07ac0f0832903960c6c0e08311035606840cb818d030a0bec0bf86230c3e0a7c21f8435089a10bc2da80d701fa042408e80e1020a046409380b5016e02e406180e301d203b4079810f023e189c1c383930c220be40c1818b032a067c0d4830f037e0c640e48321064e0ac40ef81e903e607ec1a582c1091e18642d5840d08760a5c14a82f305d9189e000800b0012000c00780070026001400883ff080212841de8403080a10442318017003e0a6415682b504b6098c30a813f0282189c31283db08120f64308856305f202140c1808b031601f40ca819f03520c3c0df831903920c9c0ef81e9066a07cc0fd820306a20b0c314862108b611642d7840d0b4d18a600083810722185409f8141099e13542c082ba8c4b0024001800f000e004c00284a3094a0f8400f82630b32189402e840b00e601842b146278012000c00780070026001425184a507c2005c12d847d08fe166402e807300be01bc2ac83bb0c4d187e000800b0006003c1fd83fd07fe100c2028411051a0a4c14c816f02e20ba40b981770602187c17c848105e20a5a313c0010016002400a8003001e001c009800500220fec1fe84a3094a0f841de83bf0806101400b801f028600c4022828d052605bc024825b04c618540a0827302720a7c21f844d085e16d406b80fd0212047407081050232049c05a80b70172030c07180e901da03cc0878113023e189427f85010a4a14e4287850509020b3c16882cb058a0a5c1be835705e60ddc111817904660d9c0ba836906de0bac11282e706b20a4410b842b0b4a083413b83490b220b0414583ef0bd6137c16646258002002c0078007002612842018405002e007c12d82630c2a04fc0a082bf0b5e0d0420682030b4e0d4422c84d10c420b0a311c0090006003c0038013000a128c25283e1003e098c1c2861d00c6023c03980a100ba025c2cc84090ac51886000800b0006003c0038013000a00441fd83fd06fe12a41de8403080a118c00b801f0052050c006828d052605bc12d82630c2a09cc09c862105220b9c175817502f20bbc1798297081a103c21685ad0b3e168414a826d0b76102422f82bf0b660d04244834b0582123c24c85ce8c43000400580090006003c0038013000a00441ff84010722128425184a507c20ef420184050822118c00b801f0052050c01880350076003414c82ad04b6098c30a814104e604e421585a30b4a106c13b85af081a169c2d6859f08d609ec13684750b9617bc1408621063206fc18781a9033e06540c5818305f21844204859900ba01cc02f80690c3518860008003001e00141c883bd003e0ad413181c906420c9c15881df0ae207a404981f301420d0c04b82bf0812158a30fc0010016000c007800507f60ff41ff8401077a100c202841108c60a341498299055a0ad40b7817105d205cc0bb817b05ee0bfc180818b05f20654308819f081206a415f830f068606fc0f9831903d207240ef83268c3b008c30a813f074e0e241dc82670ac9186e000800507220ef400b801f005200ac0a18031006a096c1318615028209cc09c829f0ab2113421783bb04de16d406b8109023a038408c8127016a043c08f859f0b4a16b4136827704f615c230cc005077a005c00f814304b6098c30a814104e604e41c28393053e0ac4226842f091e16d42d6811d024e047a30bc017003e096c13185a30521185609e813a8c2700040058003001e0fec1fe83ff08061014208828d05260a640b7817105d205cc0da830f03560aa40d0845108a6065c14a8297031a0bb40c282fb05e51846000800b0006003c1fd83fd08061014146829302de05c4174817302ee05f417882ed052e103c14a460f801200540038013000a128c25283e10092087c112860f059614a429e84cd059e0b44162837d06b60ddc11382330459183e0048015000e004c00284a307c201241b482330c1e0b3c29f852705a20b141be835b0476089c11a836a8c1f002400a80070026128c024825906f20ddc11a837d06d60b44113853b06b60b12306c009002a001c0098005094a0f8402485230a6e143416782d105960df41b483770465) (ReplayFast.packedGroup 6 0x128c25283bd080610142088463002e007c013828d05260a6415682b502de05c4174817302ee05ec17b804904b6098c1358259047a185409f81410c42086c108862b01a6043c0708119016e041c0848629053e0bfc0c58195033e06a40d981bd062e071c19281dd03ce07c40fc82010416085430b82a90c3e186c18783e507ea13c40df8619057e0c6420581c90b5e0c9c20681df03d207cc1a18205069a083c1a982c104320b0c25684cb058a0b2c1ad822706d608d41b9823b047e091c2b78449078e16b426f82cc8c2f00040058009002a000c0078007002600141fd83fd07fe100425184a507c20ef420184050822118c146829305320ab415a816f02e20ba40b9817700920964291850d0a06120c2288453059e0b2c162829706f20bc411a82f906d6089c1ad8219041e08140fe861703ea063c0f5819903c2068c19481ad039606dc18d81c08c53001400883bd002e050c12d8615028209cc09c843f089a10bc2da462b8002002c00480150006003c0038013000a00441fd83fd07fe100425184a507c20ef420184050822118c00b8143051a0a4c14c82ad056a05bc0b882e902e605dc024825b04b218540a08273027218ac15485230a6e1434281848308a2114c16782cb058a0a5c1bc82f1046a0be41b58183044e062c1ad81950432067c10781a9040a06cc0fe81bd03ea0c5c0f581c703c20c9419481dd0396079c18d81f1038206dc0d681a30332063c30b829f087e113421785b501ae03f407081050176033407180e90c5207ec1a081f3057e07a420481df0c260c9c0df81c90631185e000800b0006003c00283fb07fa0ffc20083bd080610142088463051a0a4c14c82ad056a05bc0b882e902e60c04181818d05f6065c17981a105da06ac14a81b5081206fc15f8319068607240f9832703d2077a315c0010016002400a8007002600141fd83fd07fe100425183bd080610142088463051a0a4c14c82ad056a05bc0b882e902e605dc0bd82f7030206240c9819d034e0c340de8317038e0c940ee81e703e207e4100820b042a18ac17f818b032a067c0d4830f037e0c640e4832703be07a40f981fb0406083410b861b0c2e187c3068503044a0d6416246178002002c0048015000e004c002801107f60ff41ff84010832128425184a509520ef41df8403080a10442318017003e009c0a1828d05260a6415682b502de05c4174817302ee012412d826304d6096411e8615027e050413981390c42086c10882070a6a0f941fa84f1057e0d141a181f5040a0d340f5820f06a60b040f0821905860ca425684cb03960b14165831b06b60704113831106d606ac184823506e6068411d8197047e063412383010ade0be422483c7071605f417882cd054a05e414b84df088a11842238175085a16b417580d505ce03841488617017603342d2848d083e17c42de461b8002002c00480150006003c0038013000a0fec1fe83ff0802128c25283e1077a100c202841108c60a341498299055a0ad40b7817105d205cc0bb804904b21494287850509020b3c16582c5052e0de4178823505f20dac1808227031a0d6c0cb82190342083c0d58205062207f40e081f5063607ac0e581e1065118ae00480150006003c0038013000a004425184a507c20ef400b81430092096c12c8615028209cc09c829f087e113421785b501ae03f408e80e1020a049c05a80b7017202ec06180c9019a038c074811f0c560fd4278861b0a4a143c282847f09060b3c16582c50c4a0de41028235041e0dac10c822706b518ae000800b00120054001800f000e004c002801106fe128c25483bd077e100c00b801f0286003412d82630c2a09cc09c861f0c1a13e427d85370a06114427a8225058a16ec1ac85a1042e10ac2d2820d0b7a0d242f8848d0581186e000800b00120054001800f000a0ef42018405056a188410d8211040e14d41f283f509e2186415f840b06820d1431481f50b5e07ac30d81e1065118860048015000e004c00284a3094a0f8402482590c4208a4110835d044e0b1429384cd059e0b2c1bc823506d518a6000800b00120054007800700260014008837f0946129425483e1077a0efc2018017003e050c006804904b6098c12c861504e604e427c84fb0a46143428184f5059e0b2c16285bb06f2168411a842b0b4a0dac2de82270be20d6c24682190582083c1a5461b8002002c00a8003001e001c009800500220dfc25184a9077a100c2318017003e00a40a18039001a096c1318615027e050413981390c4208a42068453085a169c2d6859f0c4a186c22c826d0b4216ec22f85070b660b1413f848906ba18a410d85cf042212641a682c08c43002400a80070026001425283e10092096411e8237045e0db411a82cb06f214a41674629891e11a42f2461b8002002c003800500220fec1fe83ff080210641de83bf080610142088463002e007c0138143006200e4146829305320ab40b7817105d205cc0bb817b05ee06040c48193033a096c131826b0c2a04fc13981390b4a09dc23a861b0142026404d809f0ade16441c583c50776166c158827f064216cc18c8461037e0a9418783068c370234049861a8c4b0004005800f000a0fec1fe83ff08020e441de83bf080610142088463002e007c0148143006200d4146829305320ab415a816f04b6098c30a82730272)) (q (ReplayFast.packedGroup 3 0xaa2313c009002a18541f283f509e2189a30ac0010016002400a800500220fec1fe83ff08020ef420184050822118c0a1828d05260a6415682b502de05c4174817302ee05ec17b81810312064c0ce81a70c2a09cc09c862104360844103861d0c5610d4219829f0522185c17382a905d60c3430d8175037a05e418b817d038e0be4192830103ba06340f3819703e206840fc81ab04020c4410581c1042a0c6c30f81cb09e20ca415f81e1068a07d40f5461d800a004420c802704d6185409f83890c3a188c04783e507ea028404c856e8c5700040058009002a000c00780070026001400883fb07fa0ffc20084190942) (ReplayFast.packedGroup 2 0x800b000e004c00283ff0802128425183bd0822118c14c82ad056a18541c3861105f2060c0c58195033e06a40d98613037a06fc18b8319038e0724192832703ba077c0f381e903e207cc0fc81fb0402080c105820d042a085c313860f04320d4416184ad058a0d64112860d0c3e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x1100000001000000000000200008000022081000000020401801241000260 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1100000001000000000000200008000022081000000020401801241000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x188c14f860f098a04242fa81190229188e00880170032007c01181450076096c131860d027e09cc09c84bb074e0e2413383850c461594148825d050216942fa8129026e04ca313c0010016002400a80070026001420084a3094a118c15682cd0c4e0aa418781bf063207240e981dd03ce07c40fc82010416085430b823b06e208b411386190432083c102861507be18a415a850f0a0a0c9c16582c503be0da40f4822503e60d640fd8217041a080a30ac009002a001c00984a109460b34167837706de08ac1128615058a1414256861b058613c41a882bf04060d0230ac00700261284252835706b2088c10b8367069e0b2c26582c28c2f00040058009002a000c00780070026001400884010832128425184a508c6007c013814500620ab4166804904c609ac12c823d06e6183409f814104e604e425d823f06fa091c30b82d10a7a14ec29c853105960b141b58357044e088c1ad836704320dbc10782050c5218441b88369044a0d6410b820d069e080c1a482c303f60d0416084a703e60afc2a881e907b610241eb81df03aa0c9c0e582b5063618540e0827707320c442fb861d0ac606ac08a84230156068408c80b3032e0424058818d0b3a0c042b783890c1d18a60048015000a13bc1ef82bf056a0d0c19381f303d2077a30bc009002a001c00984a109461294166804904b20f9427984f1059e0de41b8822d044e186410c8617040608341a88217058612b426582c505960d641b482248c2f00040058009002a000c00780070026001400883fb07fa0ffc20084190942128c2528403080a10442318017003e009c0a28045051a0a4c14c82ad02de05c4174817304b6098c135860d027e05041398139097607ec1a081f3057e07a427f85010a1e141423f81df05960b140ea83690396089418d83590382085c188820d069e06ac1a482c303420b042538197031a061418082fb05e605e41768175052a0bac1c382e7052210ac26085a5021e046c08c81270212048c30785e907120a2c2b746278002002c00480150006003c0038013000a00441fd83fd07fe100420c84a10946129420184050822118c00b801f0046009c0a2803b008a0a341498299055a0b340b7817105d205cc024825b04c609ac12c860d027e05041398139097618940de8317038e07440ed81e503de14dc28685030906114416582c50c4e0b3c1bc83710c2e085c10682030c5207c40f381dd03a6072418c81bf036a06ac0d08197031a061418082fb05e605e41768175052a0bac204838705ce0afc148833f085608041a4820b069e0b0410a82c309820d5c25385a50446043c0948367023204dc1b7810902660ddc11f837d0482091c16883e50c1e0e9c1c482670aca15bc140828b0be9183e3068141053e1134307462980120054166804903f20d0410082bf041613c410a82d106ae0df4111837706de0d9a313c0010016002400a80050802118c15682cd009218940de8317038e13cc27783df05a20afc15a837d064a08ec0ee837103ce185c0f882170682083410146258002002c001800f07f60ff41ff8403080a10441468293053205bc0b882e902e605dc0bd82f7030206240c9819d034e06cc18681a90552067c2298195052e062c178818305f1188e0028011082e012411f837d04860b441f283e70acd188600282cd009209640e9832703ba0ad40f383df03e20b3c1a0837904060dc41a8822d0432089c1ad461f800a0b34024825906920d2c1a88341043207c41ad81e7044e0774116832506e20ad41bc83df059d1856000800506fe0e441ef8575059e092c11f83768c3b00040058009002a000c003801307f60ff41ff837f0722128425184a50822007c0188299059a0124131856300c2021404b80a500e6022c05080a7009e015c03d807f011a023c051856107b60f7427784f107ae163c2ba82770c220dc430982f90306062c0ca819f0352186c162861d042e0d64112822b06d20dbc16585290a7a0b3c168837d06ed1876000800b0006003c00883fb07fa0ffc2008403080a10442318017003e008c0a2828d05260a64156816f02e20ba40b9825b04c618340a08273027212ec106820303f607cc0f481df03aa072c18d81c1036e06b40d18199031e061c17e861d055211442298295052e0bb417a82f305de0bec0ba830305d61854173843f089a099c148860f085616940848119021d1876000800b000e004c00884010942118c00b8023028a0ab412d860d028209cc09c84bb061e0c440df81ab063206840e4819703a606340ee832d0602079c0f881f904020d3c16184a70c2a113426282670b6e1564084839d02320adc08a84c90be5185630a829e8c3700040058009002a001c00984010942129423182ad059a0124293853b0a06133425682cf05a20aa416582c306fa0c3c1bb81bf06de0c641b381c90446074c10e81dd042e079c1a781f1040207e230cc0070026128c252821f06b608941628369099a0b2a30bc009002a001c00984a3094a143428182cb058a0da411283588c2b001c017860d027e0e9c1c483950aca15f41db83b304ea15da309c0010016000c00783fb07fa100c202828d052605bc0b882e902e605dc0be82f105da0a5c20782948c23002400a804904b208ec1bc837d059e14fc168460f8022005c0a2825b0c1a09cc09c84bb085e16d2306c13d0275) (q (ReplayFast.packedGroup 6 0x8f41b98627052e120431182010c1a149c29d84cd095a0b2c161836b069e089c10b821d04460d9c1b7861306e2186410c83510c4a0afc27784f1059e0b441be83768c27002400a804904b21834293853b04760de41be82cf09e60b42312c0010016000c00783fb07fa0ffc2008403080a1044231828d05260a64156816f02e20ba40b9817702f60bdc31281bd062e189c14b84530552188c101834906820b040f881e703ba074c0e4831f063206fc18781a9033e06540c5818305fe0be40be861302f20e1c0ba861505d60b9c148460d800e004c25182c50002002c001800f000e004c00883fb07fa0ffc20084a1094a100c202841108c6008c0a2803b051a0a4c14c82ad059a05bc0248259047a0dcc11782290c1a04fc0a08273027212ec313829708a61204154835d0436186c0e981dd03ce07c431082c30996129c30782cb074e0e241338395070a0dac113835b0432083c10286290c3a0afc1a0834304060d2c0f9820d058207a410b81df06b20754112836906e208ec1bc823f059e090428c854b0a3a159414086170bea1304261829105620b9c19082eb063205d40df8179061e05f40d482f9033e060c0ca818a8c2f0004005800700260e442508463001a03fc08a8105023203b407980f7020e17bc3038617090a123c2e5461d80120054001800f000a004420c801f004e0514022826304d61834139813909e2102430e8563084602ac05980ad016215bc145859c8c43002400a8003001e001c00984a5059a012431382970902188c1008353069e081410b862906b20894115836f0c420afc278861106e20da416585290a7a0b3c168837d06ed18860048015000e004c25282cd0092096411e837306820d0c10181f306a207a410c81df06b61884113852906d60b2a307c0010016000c0078007002600441fd83fd07fe10042528403080a10442318017003e0514146829305320ab4166816f0092096c1318259047a0dcc306814104e604e425d8627052e10b4206845309020aa426584a705960dac113835b0432083c10286290c1e187c15f83410686080c1a581f3041a0b040f4821703be0d640ea822503960da418d837103820de418882cf0356146428e854b0342065c0c6830105f205f43098179070e05d417582e7052213042d280d301f2043c09480e1020a046409b80b901ee041c09986070c2e17dc24f84b50b65187e000800b00120054001800f07fe1004208846305320ab41668627052e114c15484f108121844309837105f20da41808225031a0d640cb8217034208340d58203062207ec0e081f3063607a40e581df03a9183e000800b000e004c1c884a108c6005c00f8145001a096c131860d027e050413981390c4e0a5c216840d053e183c226842f098a035c07e811d01c2041409380b501da03cc08f859f0c2e169c23584d10bde11c42e5461b8002002c001800f000e004c00883fb07fa0ffc20083910942100c202841108c6005c00f800d051a0a4c14c82ad02de05c4174817302ee05ec17b825b04c6183409f81410c4a06f418b8627052e103422984810552072418f8319037e0c3c0d4819f032a062c0c182ff05f205f4309817908120e1c0ba82bf05d60b9c14886150582186c25e82b1072a0a7c307843f089a035c07e811d01c2041409380cb01da03cc08f861f0b4e131423584d10b9617ba30dc003001e004400b801f028a00e412d82630c1a09cc09c84bb0c4e0a5c216840d09021694069810f0252038408c8137017203240658107021204cc30b860f072a0ac423c861f098e17cc29884b5099216cc13f85e48c3f00040058009002a001c0098401094212a42088463055a18940de8317038e188c16183530c3e14a429385ec8c1f00443068141053e10fc30746158022005c00f814504b6098c306814104e604e425d8627052e10b426085a5021e046408381090c2e123c1588395053e10fc3074617802e007c12d82630c1a04fc0a08627052e10342d6844b0b51188e000800b0006003c1ff84010822118c14c82ad0c4a06f418b81c703a2076c0f281ef0c4e0a5c2298481055207e419f81f1057e079c20481dd0c26074c17c81c903060c640c581bf032a0c3c0d4819e8c4f00040058009002a000c00780070026001400883fb07fa0ffc200837f0722106425184a5080610142088463002e006400f8027028a0a341498299055a0b340b7817105d205cc0bb804904b6098c1358259047a0dcc306813f04e604e417882f90306062c0ca819f0352189c290853f0a52149c292852305960b14154836b061e089c0df835b063208640e4820f03a608140ee81e703e207e4100820b042a0d5c111836706de08e431181fb068207cc15f81e907b613c420483d703be1844168832706e20dec15a8369048e092c2ba822507320d6430e8563042e108c12e8061012e02ac1068073014202cc1a4804b011a02c4160855b0a960e742ce8559071215ba311c0010016002400a8007002600441fd83fd07fe10042508403080a1044231828d05260a6415682cd02de18340a08203069608341a882c1042e0b0c2a58359094e08941b483710476184411f84f104820afc1a181f303d2077c0ea81cb06420c6c0e08311035606840cb818d030a0c0417d82f302f205d417582e70c46130c26082b107260a42311c011028a183413981390976) (ReplayFast.packedGroup 0 0x480150006003c003801309421294166804904b2)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x102100000001000000000000200008001012081000000020401801241000260 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x102100000001000000000000200008001012081000000020401801241000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x441fd83fd07fe10041c084190942129420184050822118c00f8025004e0514146829305320a7c156816f02e20ba40b9817702f60bdc17f818b032a067c024826304d6183409f814104e60f1c09c861504360844103861707e20f8c27783df057e0ad41a2832703ea077c0f581e903c207cc1948343039608141a6831b06a6184416081c10586089c18884cb03560c2416581a106d6065c11a818d04760c0411f837d05f2091412382d105e215ac2b78297088209a41c6842d081a14bc15285b3089e111c08885c30232042a310c0010016002400a8003001e001c009800507f60ff41ff8401094a100c202841108c60a341498299053e0ab40b7817105d205cc0bb80490c2a086c30b861b0406083410b861d044a148c29b850d08a60b44165829706fa0da4178823b04660be411a837706020dac167818d044e13bc1ef81970c220afc15a81a1040a0d0c0d581f3036a07a40df81df06320c9c0e4461b8002002c001800f07f60ff41ff8401080610142088463051a0a4c14c829f055a05bc0b882e902e605dc0fd81f303d2077c0ea81cb063607040db81ad034606640c7830305f6186c154848308a2114c14b82f105e60be41768301052a06342048197057e06841a081ab03e206d40f381bf03ba0c640e981c88c3700040058003001e0fec1fe83ff0802100c202841108c60a341498299053e0ab40b7817105d205cc0bb817b05ee0bfc0c58195033e06a41878311037e06ac18c81a10392065c0e9818d03ba0c040f382f903e205f4178834105da0a5c240840f057e102414a46178002002c00480150006003c0038013000a00441fd83fd07fe100420c84a9080610142088463002e00840138035051a0a4c14c829f055a05bc0b882e902e605dc12d826b0c1a04fc0a083c70c2a086c1f583e507ce0fdc27984f10ade019c04c824700e6028411f804f00b6023404a823b0ac208d41c38559079e16542cb827b07960f241cf84cf0b1a0ea41328617044e1844102861b0c420afc24084830c320a5c154821705e2083417c8203060207ec0c681f3032e07a40d081df0356075418881cb06360702310c0010016002400a8007002600441fd83fd07fe100425084a3094a100c202841108c6005c00f828d05260a6414f82ad02de05c4174817302ee05ec17b82ff031606540cf81a904b6098c306814106820d0c101834b03e6083416081e9042e077c0ea81cb0636070430e82250c3e0b141ad821906a20b0c26582cb06d208cc1bb82cf0a4614642a582a9061e0c440df830906320a940e4844f088a074c2d681dd01f60ccc08282bb01ee146c303461f801200540038013094a149c26682cf05960ddc11983688c3b001c00984a10946087c1ac8219058a0d4425682c28c3700040058015001e0fec1fe83ff0802100c202841108c6005c00f828d05260a6414f82ad02de05c4174817302ee05ec17b82ff031606540cf81a9036606f418b81c703a2076c0f2825b04c618340a081f1066e079c19882bd03ba0aec23681d308d607242d4831901aa06fc07081b5061e02fc18482a9054a13ec27b844f0b8518660048015000e004c25184a50a4a143c28282cf05960b141bb835904660da41124617801200540038013094a08b41b5823305960ddc29482ce8c2b00140088419004e0124135860d027e0f1c11082270c2a185c11a823b047e0df412382d107ca0fdc2b74617800e004c25184a5045e0dac11482cb06ba13341624615801200540038013094612940248259047a08dc29e853b05960b141b6822906b9184e000800b00120054001800f000e004c00883fb07fa0ffc200837f07020e4425084a3080610142088463002e007c0a28031051a0a4c14c829f055a05bc0b882e902e605dc12d82630c1a050413981390976158c0308085012e01cc04580a1009e01ec03e807f011a15842ac847d07b613bc27883d907ae163c2ba827707420e7430782270442086c308820503fa07d40f581e103ae073418e81c3037206bc0d2819b03220c1417e8613052a116c21d840f08a20a5c15482f106260be40d68301034606340cc8197031e068418181ab05f60c4417981c102f20c6c0ba81cb05d6075417381df052207a419a842b0b4a106c0f980f903f604141a580e7058216c424b857f0575184e000800b00120054007801107f60ff41ff8401080610142088463002e007c0a2828d05260a6414f82ad02de05c4174817304b6098c3068273027212ec176817d05f20c040c68197034206ac309829705e60bd417d82ef060605d40c782eb03320b9c0d18291035a10ac2d281b70626034c0e082a901c20c6c27d850309ea02ec06280c70396174c0ea832f056e13242ea84670b79184e000800b002a000c007801300220fec1fe83ff0802100c202841108c6005c00f8145051a0a4c14c829f055a05bc12d82630c1a09cc09c84bb085a114c1548311062607040d6831b0346072c0cc81d5031e077c197830303d20adc17d81f3099205fc0fd82ef069605d416082eb09320b9c14885a501a6038406280c70bb214242e94611800e004c25084a3041e0d4c10c82c306b612b4162460f801200540038013094a012411682330c1e0b3c29f852905a20b2c1be836b047608d2307c009002a001c00984a5009209641bb837906fa08d4168836b0a7a0b2a306c13d0275) (ReplayFast.packedGroup 4 0x120c16882cb052e0aa41be82f10476186417c823507be0c041b582b5031a089c0cb8611034208140d581fd062207d40e081eb0636078419481ca8c3b00040058009002a000c007800700260fec1fe83ff08020dfc1c884a10946129420184050822118c146829305320a7c156816f02e20ba40b9817702f60bdc17f818b032a067c0d486150436185c30d8203041a085c30e82250c420aa418781bf063207240e981dd0c46183c1138611040a0d2c0fe82c103ea07ac0f0860d05f20c040c68197034206ac18881c10636072c0ea832903be0ad40f481f306860afc1ed840907ae184c1cc8575049608fc30f82c506b608641a882c309960b2c1b4823304720ddc1bd82cf0a7e0b42306c00100160024001800f000e004c00883fb07fa0e041c884a1094612942018405002e007c0a2828d052605bc0b882e902e605dc024825b04c6183409f814104e604e425d86170c36080c10682170c3a08940be82f102f20bb414b8175085a103c175829505ce10241d2838705220afc2cc84c1068601742d281f300e603e4094833300be01b408281370ab203dc099862505a20df430f82c506b608641a882c30996182c28c854b0a3a181c28d82bb07920f442c14625802205143068273027212ec29885510bed188e000800b001200540038013000a)) (q (ReplayFast.packedGroup 1 0x141fd83fd07fe10042528403080a1044231828d05260a6414f82ad02de05c4174817302ee012430a821b0c2e186c101820d042e187429c850f0902) (ReplayFast.packedGroup 0 0x40058009002a000c00780070026)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x102100000001000000001000200008002012081000000020401811241000260 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x102100000001000000001000200008002012081000000020401811241000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (q (ReplayFast.packedGroup 2 0x4c002801107fa0ffc1c08385074e106425184a5079a007c013826304d6183409f8141071215940318087011e01cc04580a100a6017403b80970132158c204860f0b320fc41f1856f0ad60e3422085688c1f001400883a708320f34013826b0c1a04fc1c48565011e028404c83e507ee15ba306c13d0275) (ReplayFast.packedGroup 0 0x100160024001800f000e))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x1000000000002002081000000020401821241000220 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000002002081000000020401821241000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x105425c801f028a00d400682630c1a0504139844d087e04e421785b501ae03f4084811d01c2041408c8127016e038c074810f023e184c2d585a704f61034222846d0c4616bc27c84f70b7618742d285a08c4700040058009002a000c0078007002600441bf83910942100c23184150972007c0a2800d04c6183409f814104e6113421f8139085e16d407e8109020a046407180e901da03cc08781150a4a120c310861d0b4a17d42d0861b0b76124c26985cb0bdd18760028011082a12e400f81450062098c306814104e6113421f8139085e16d407e81090262041408c813701d6043c09782770c3a135424985c10bb611542d146218002002c00884050822105425c81450c1a04fc0a08273089a10fc09c842f0b6a035c07080bd088216fa30ec0010016001c009801106fe0e44250840308c6105425c8145001a183409f814104e6113421f8139085e16d407e811d020a049c07180e901da03cc09085cb0bc217bc26084d30b4216ea309c0010016001c009801107221284231841509720514006860d027e0504139844d087e04e421785b501fa041407680f308d613442e585ee8c230004005800f0022100c20284150972007c0148145006a098c306813f028209cc226843f027210bc2da80d7023a038409380b5016e047c30b86190b5e10b420685ad0b4e167c13d845904da184425a86128c230004005801106fe100c20a84b9003e00940a28031001a098c306814104e6113421f8139085e16d407e8109020a046407180e9021e1854308826908be16ec2d085a504ee187c050808d0c3a0f3c2ac461f8012001c00980050022106425184a5004e09ac306813f078e026404e856f07ee0fc42cc461d80020e4420a808d012615c42ac461b8022105425c8027028a0114135860d028209cc226843f027210bc2da81090232045c14586088c3300040058009002a001c009801109521044231841509720514306814104e6113421f8139085e16d406b80e10196143c28285ec8c2f00040058009002a001c009801109521044231841509720514306814104e6113421f8139085e16d406b80e10196143428185ec8c2b00040058007002600442548463082a12e400f8029028a00d4131860d028209cc226843f027210bc2da80d7023a038409380b50172030c08f8121085a10342d685a70b66167c13d846b091209b430885cf09321782308c011082a12e40a2860d028209cc226843f027210bc2da81090232045423a84ab0be5184e000800b001200540078007002600442548403080a104423184150972007c01481450072098c306814104e6113421f8139085e16d406b811d01c2049c05a80b70172030c06480cb023e14c428584c9095e17b428685af081a16b42d9859f04fe122413685e5091e173a307c0010016002400a8003001e001c009800500220fec1fe83ff06fe0e4420c84a1094612a420184050822118c20a84b9003e009c0158145006201141468293053205bc024826304d6183409f814104e60f1c226843f027210bc2da80d70212038408c80cb021e04542b18061010a025c055807301160284059804f00a2016c03d807f011a025405685610ab211f41ed84ef09e20f641eb83cf04de163c2ba827707420e6c1ce860f075210942b7828b0bea17dc26285310a1612d426484af0bda0b4416282b70b4a145c1be829104760b9c11a82eb045e05d4114817906ba05f410d82f90c26060c0cf81950315183e000800b002a001c009801107f60ff41ff84010722128425184a50952100c202841108c6105425c801f004a0514020800d051a0a4c14c82ad02de0124131860d027e050413983c7089a10fc09c842f0b6a03f4084811d020a046409380ed01e6043c08f829d0c1e10a41f68269071a16342c9828707aa133c21b86110a62142c26484af05a20b1415b85a506fa0a4411d82e7046a0bac1178175045205e41ae817d04360be40c1818b032a067c0d481b3037a0c5c0e381d10656079c30984c5099617bc16585cb06d611ac11385ab06b6124c23d821905820af4107834b03f60ce2309c0010016002400a80070026004420084a109521044231841509720514156860d028209cc226843f027210bc2da80d701c202fc06582c30bda0d4c2868511040a0aa42e381fd054a07d418481eb06220cbc0e081d503960c6a308c00100160014008837f0722100c23184150972007c0a2800d008e098c0b6816b02d2059c306814104e6113421f8139085e16d406b80fd0212047407081050232049c05d80e301da045408f82c70be60b9426281650b9a058c157816102be05740ad8611083e16f421584070b4210ec2d346118002002c008837f082a12e400f81450542098c306813f028209cc226843f02720a6c21785b501ae03f408e80e1020a049c05d80e9023e0a3c0a38149029605340a7815105a60b540a982d70c2216ec2de8459080e169a308c001001600540038013000a004420c84a908061044231841509720514306813f028209cc1e3844d087e04e4153842f0b6a035c07080c50196115c28382ab0bda174c289851105660ae415182e305b2056416d82e105ba055c16f81548c1f001400884170832105425c8027028a00f4022826b0c1a04fc0a08273078e113421f8139085e16d40848119022a15bc2b3828b050617da306c13d0275) (q (ReplayFast.packedGroup 5 0x4005801106fe100c20a84b9003e051400682630c1a04fc0a08273089a10fc09c842f0b6a03f408e8131020a049c09b80e301d2047c09685a10c5a186c2d585ad08b211942dd85d1098618aa30dc48f0c3518b600a800f0022105425c81450c1a0504139844d087e04e421785b501fa041407484f909ea16ea30dc0010016002400a800f000e004c00884a10806101420a84b9003e0514131860d027e0504139844d087e04e421785b501ae03f4084811d01c2041408c8127016e03a40798115023e18ac2dd851908b2134c2d385ef081a11cc2d785f50a72186a315c0010016002400a800f0022100c20284150972009c0a2804504d618340a08273089a10fc09c842f0b6a035c08480e1023202dc08a811708be12cc30a85f90b5e0a2c29285390c1118a600a8003001e001400884150972007c0a2803704c618340a08273089a10fc09c842f0b6a035c07e8109023a03840828119024e02ec06880e701d603bc08a811f08b610ec207845108fe16ac2d38477091e111431085c10a3a181429885f90c4a16f420f85b104fa178a313c00b002a000c0078011082a12e400f8145006a098c306814104e6113421f8139085e16d406b80fd0212047407081050232049c06880eb022a047c09086130b56169c13d840d088a11b423284070c4e116c228847f0c42170428e84d50c0a178429885510bf1189e000800b001200540078007002600441bf83910942100c2028463082a12e40a2800d0c1a04fc0a08273089a10fc09c842f0b6a035c07e8109026203840828119026e02dc07180e901da03cc08a812f0b42189c2dd84f90a32134c2d785ef0a72172c249861b0bea17e426485da8c4f00040058015001e00442018405082a12e40a2802f0c1a0504139844d087e04e421785b501ae042409880e1023204dc05b80c7022a04bc25984f50be617e42d785430bb6140427e82750bad183e00580150006003c0038013000a004420a84b9003e00ac0a2803504c618340a08273089a10fc09c842f0b6a035c07e8109023a03840828119024e02ec0758115023e048430784090816184426284cb0c3a156413786130b56169c13d840d088a11b420386230be617e42a185e109aa18942de845709ea18842e04625802a003c008841509720094013814504d618340a08273089a10fc09c842f0b6a035c07080c104d213ec2ab85c88c4705143068273027214c426484b30c451876000800b0012001c009800500220ff41ff83810832128c252860d027e05041e3805f01020234039808b0142014c02e80770c3e0f941c6859907c615ac22085688c4700040058015001e00441bf8403080a) (ReplayFast.packedGroup 4 0x16bc2e0847d0c32133c30e861f098a156405083cf04de02542c98623051617e2317c0010016000c00780070026001400883fd07fe0e0420c84a5082a12e400e801f028a098c306813f028209cc1e3844d087e04e421785b501fa0474082812701d6047c313860f0842108c22d843b081611442d386290ac61114130862100c202142e080730116133c029805500ee15ac2b483d30ad9189e000800b00120054001800f000e004c00884a90822118c20a84b90036007c0128027028a098c135860d028209cc226843f027210bc2da80d7023a038409380bb0182032c08f8399070e097c1c986270c2e186430a845b0876103c2d38629088a101c2f6850b0a76141c2de82690b911856000800b001e00441bf8403080a105425c801f028a0034131860d027e0504139844d087e04e421785b501ae03f408e80e1020a049c05b80e301d2047c2d085af081a169c22c85bb08be12cc30a4629802a004c008841509720514306814104e6113421f8139085e16d407e810501d6145428885c08c4b004420a84b9028a18340a08273089a10fc09c842f0b6a035c08480e1023202ec08a85f90c4a16f2313c00b000e004c00884150972007c0a282630c1a0504139844d087e04e421785b5023a049c08f84c5095a132c313862b087618a420385a68c57))) (q (q (ReplayFast.packedGroup 3 0x12e400c801f0052051401882630c1a0504139844d087e04e421785b501ae04240708119016a02dc08786270c1e109c12e862f0c32184430a85af07ba10241eb85a5097e10342b182770b3e018413680730096015c2bd855a8c27004420a84b90032007c015814504c618340a08273089a10fc09c842f0b6a042408c810f0c4e183c12e862f098a184c137862b097a1692314c0010016000c00780110806101420a84b90032007c0158145006a0114131860d027e050413983c7089a10fc09c842f0b6a035c07e8109023a03840828119024e02dc0758115023e189c307842304ba18bc2d585a70c5209ec20684450c42) (ReplayFast.packedGroup 2 0x18bc30c84fb0a1a13d430b862d0b7a13142d08623097a169230cc0070026001400884150972006400f814504c618340a08273089a10fc09c842f0b6a0474093811f0c4e183c12e862f0c32131426586130b56169c314840d088a115c22a86250c36188a30cc00100160024001800f00220fec2018405082a)) (q (ReplayFast.packedGroup 1 0x54007801106fe100c20a84b90032007c0a2800d04c618340a08273089a10fc09c842f0b6a035c07e810901c2041408c80bb01c6043c313860f04ba) (ReplayFast.packedGroup 0 0x800b0012))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x102100000001000000002000200008002012081000000020401811241000260 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x102100000001000000002000200008002012081000000020401811241000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x2304cd)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x2000000000000000000000000000000020000000000 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x10042518403080a10442318017003e0514146829305320ab40b7817105d205cc0bb817b05ee012412d82630c1a050413984d7027212ec30d81bd062e071c0e881db0c42145c294850f099a18941628235045e08a41ae821b06a618bc160834906960d443158219059e0d6c113822d04660ddc11f837d048e093c16883e509e20afc1a081f103ce0cc40ee81d303920c7c18c81bf061e06a40cf81950316060c17f82f902fa0bc40bc82ed052e05d4216840d081e0bac14a82e7074a0e1c1488637020e047c08c8127021e04742d185a5083a12f41588395053e138c2db46378002001400883810722106400b801f004e00d4022825b04c609ac306813f0282135c30c862d0b5a0aec08e827b09b2160c09382b1087204941ca856f053e0a2c27186028c5f0004005800f0806101400b801f04b6098c306814109ae151426f860101be04d40708137016e04ac2d685ab081a10ec2d74635802a001c00984a10c1a050426b80dd01fe045407081050232032c06780ed01e6041c084810d0c32187416186110c66189411a862d03a607740f381f10c6a145c31882c10a8a137c30046318c420d24318821906a118d63108635058218bc1a4462d8002002c1fd83fd07fe100420184050822118c146829305320ab40b7817105d205cc0bb817b05ee186c0de831703920c7c316831909ca138c0df82b1061e0e540d4829f033e0bfc0ca818a8c6b001c00984a9002e007c020825b04c618340a084d70a8a137c2d68601088a11b414385fa8c6700040058009002a001c00984a90822118c29e853b0bd918c60048015000e004c25180490c4a08d411782290c5e143c26682c506b60d74113821b045a0d4c119834b0c560d0416782bf06ee13c41be82d08c5f00040058009002a001c00984a50952104423182cb0bda0dac28282270442086c1a9834b0c560d0430a84f1057d18b6000800b00220fec1fe83ff0802100c202841108c6005c00f8145051a0a4c14c82ad02de05c4174817302ee05ec17b825b04c6183409f814104e6135c09c84bb0c3606f418b81c9063e0c640df830f0352067c0ca818b03060bfc17c82f1052e10342d685a709b210f415883950b6e0a7a315c0010016002400a80050802118c156861b037a0c5c0e384ef07be0afc15a8341064a07c40f381dc8c4b002400a804904b208ec1bc837d059e13cc168461d8002002c0038013072212a42318017003e0104006825b04c618340a084d709ce132c30b85cb09b216b42fe85ff088a11b414385550bf5189e000800b00120054001800f000e004c002801107f60ff41ff84010946129420184050822118c146829305320ab40b7817105d205cc0bb80490c1a050430d81bd062e071c27c85230a6e1434281848308a2114c27b84f505960b1414b82f105f2189c16784f309de0f7c16882bf056a0df4192823b03ba08d40f3836b03e2089c1a0835b0432083c314834b09ce129c160861d0c4a188a313c01100920964306814106f208d41b5822706b608641078629094e187431346298002002c0038013094212a42088463002e007c020825b04c618340a084d70c420b0c2f68351019603c41a480e1020a0b0406a80df0202151426f86010b5a0a1c222846d0bf5189e000800b0012005400883fb07fa0ffc2008391080610142088463002e0514006828d05260a64156816f02e20ba40b9804904b618340a0827309ae04e425d861b037a0c5c31084e7094e189431182c106920d2c106821706b208941b4823306ee08fc1be824705a20f9427882bf068207c40f381dd03a6072418f8319037e06d40d581a1032e06340c2830105f60bcc0bc82ed02ea0a54175838705ce0a442158627097a0ac41ca829f0b6e03f408280ed01e6172c30b4627800a004420c8017003e009c0a2804504b6098c135860d027e050413984d7027212ec2fa85a50516043c2b78119071204242db829e8c4b0004005801106fe0e442018463002e006c00f8145001a096c131860d04e604e425d80ff0266041409b80e301d203b407981290b76185c2d085cb04be10ac25e85a48c470004005801106fe100c0a2800d0c1a09cc09c84bb0a8a184c2fa81030982041407180e90b4216ea310c0010016000c00783fb07fa0ffc2008403080a1044231828d05260a64156816f02e20ba40b9861b037a0c5c0e381d103b607940f781f9067e07c40f381dd03a6072418c81bf036a06ac0d08197031a061417d861f05f2060c0c58195033e06a418782a90906114422982bf052e102417982ed0529187e000800b0006003c1fd83fd08061014146829302de05c4174817302ee05f417882ed052e120420782bf08120a5230ec60d0282135c23586190b8203ec08280ea8c3700040058003001e0fec1fe83ff08061014208828d05260a640b7817105d205cc0bb817b05ee06040c48193033a069c0d9830d03520aa40cf8453032a0a5c0c582f103060be230cc017003e096c131860d0282135c26d846b0b55185e0038013002212843068141094e17ba30ac0010016002400a800700261284254841108c6012416186110bda0d44167853b04320b4410f837d044a0ddc11983688c2718340a084d70a8a137c2ff46118002002c0048015000e004c254841108c614a429385ec8c1f00440a2860d04e604e425d85f70a8e17ca306c13d0275) (ReplayFast.packedGroup 6 0x183409f814104e6135c09c84bb0c2618ec23f84d9097a16ac2ff84590206041407180e90b4216ea310c00100160054001800f000a00441fd83fd07fe100420c8403080a10442318027008a0a341498299055a05bc0b882e902e605dc024826b0c1a04fc310828b0a8a153c16086050c4a0d242408235041a0a5c1b5821705e2089c1ac82f906b6089410c8369041e08cc1a581fb03e607a40ef81d5064e072c15a831b07be0704167831106ee06ac11f837d0342091c168819707ca06342b7830107120a7a30ec0d101ea038408280d901b6037c080861c8c2700440a2860d028209cc26b8139097617e426484b1095e18ec26c85ff0c26037c07080b68c770004005839108c6003431d80e101b2036c2e586168c7702d406180cf0c7518ae0048015009207ec1a1834b057e083c278821905a20d6c1be8227047608d41b5463b83e60ce40f4863b065a0ada309c0010016003c2018405002e007c12d82630c1a050426b85ab0b5a10ec20685ae8c770004005839108c6003431d8103020a03b407985cb0c2d18ee000800b000e004c2548463002e010412d860d0282135c2ff860309ba0a1c2fd82bd088a0eb42e7859e8c1f035c07e811d01c2041409380cf01da03cc092861c8c6700440a2860d04e604e425d85550a6217e230ac00100120054001800700260dfc1c884a109460514018804904b2183413981390c420804161834f042e087411183670462185429d85390a6e14fc2988633058a0aa4065835906ba0384112821b01aa035c06e836906a618b43078233040a074c31d827703ba0b3c0f3837906ee07c411a823f06d6092c113835b04320d4410181fb068207cc15f81e907b60f5c0ef8575064e0ad230ac0010016002400a8003000e004c0088381072212a42088463028a00ec306813f028209cc09c84bb0c2a086c1a982050c26147c26784d109d2189411a836b044e18ac06a8107023e038408c81270196043c08a811d0bda142c28285030c1e0aa431c81d30c76077416781e706ea07c431882c10a8a130c26085f909c60a0431e820303f60d040f982bf06660f6c27883d905760b442c0824f06f518ae0058009002a001c00980110946005c00f8025004e051412d826304d618340a0827309ae04e425d86210b56169c26f854909da10342228413080e0b041a4835104320d6c162850b0a06141c2fc80dd01c202ec06085bd04d21722309c009002a001c00984a30c4e0aa431a86130c3218ac29285050c4a0b14314823504320dac113835a8c5700040058009002a0ffc200841108c600ec14c82ad0c1a04fc310862f05820d241a5835103f618ac10c81f3043e07a411281df06d2075411981cb04720c6c0e08311035606840cb818d0c36038406b863f0c5a138c14081d303ba079c0f883410c3e0afc17c84f106020b4414f837b074e0e2412085648c370004005800f0806101400b801f04b6098c306814109ae02dc065861b09b216b42d5840d087616ba31fc001001200540018381072200d4024860d0282135c06b80df0c5a074c0ee81e7066607c415d8341057e0f6c27883d905a20df41bd8377049e0b3c2bf854f04f617fa30ac009002a001c00984a304420d7411382c506d6149c31282348c23004400b8023028a096c306814104e6135c09c84bb04ce10bc2dc461b8002002c00a80070026001400883fb07fa0ffc20084190952100c202841108c6009c0a28045051a0a4c14c82ad02de05c4174817302ee05ec17b81810312064c0ce826b0c1a04fc13981390976186c0de83170c2217b430a82cf0c62142c28383e506ee07c411f81e7048e07740e981c9063e18b418c82b101ae06fc1ca80e1061e02ec0d48307033e06540c5818305fe0be414f82f109c610bc14b85f9085a0a2c2de856f08c20e2c152462f8002002c0078007002612a42018405002e007c020825b04c618340a084d709be18bc2d685ab050e1034222846d087617ec2d78101020a0392309c0010016002400a8003000e004c1bf839109521044231803100760354083811f0256038408c8127026e032c087811d026a18442f686250a16141411a860f06d609dc113822104360d4c102863903a607740f381f10c620b0426086130986138c140863b059e0dd431e820303f60d040f982bf03d20f6c27883d703be0b44193837b056a092c2ba463d8002002c004801507f60ff41ff8401080610142088463051a0a4c14c82ad02de05c4174817302ee05ec17b860d027e0d4430a821909e2087c15f822506860da40f9823303d20ddc0ef823f03aa09040e5831b03820c440d581a1032e063431e82b106420c640df830f0352067c0ca818b05fe0a7c1d383890ac918f6000800b07f60ff41ff8403080a10441468293053205bc1c9839505220a7c173830105d60be40ba817d02f118ee0048015000a13bc1ef82bf056a0d0c19381f303d2077a31cc0010016000c007800500220fec1fe83ff0802100c202841108c6005c00f8145051a0a4c14c82ad02de05c4174817302ee05ec17b825b04c618340a0827309ae04e425d861b037a0c5c0e4831f063206fc18781a9033e06540c5818305fe0be40be82f102f20bb414b8175085a103c175829505ce0e1c14885a3097a10741588395053e138c2db46378002002c00480150006003c0038013000a00441fd83fd07fe)) (q (ReplayFast.packedGroup 3 0xd7431a821b042218cc30c80d501f6047c09580e1020a049c09b80d101da03cc08e81350c2e1844307854f0c4218140e4848106320a5c0df82f1061e0be40d48183033e06540c5460f8002002c008839108c60514006860d028209cc26b8139097617d42ff847309b6172a30cc011028a1834139813909761864307862d0c22074c0ee81e70c3a18842fc85f5099212cc25884af0c2607ec312862f05820d34315462580120054001800f002e007c12d82630c1a04fc0a084d70a4a11fc312823506d6089c1ad8219041e0d2c16084df0c4611642d546138002002c001800f00220dfc2018017003e0514006825b04c6) (ReplayFast.packedGroup 2 0x9002a001c00984a10c1a145429e850d09960aa431b82c28c1b000400580150006003c003801300220fec1fe83ff0802128c2528403080a1044231828d05260a64156816f02e20ba40b981770092096411e82370c1a0504165836d0452185427384eb095a129c31382c50552)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x202100000001000000000000200008001012081000000020401801241000260 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x202100000001000000000000200008001012081000000020401801241000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x430511)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x200000000000000000000000000000002000000000000000000000000000000 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000000000000000000000000002000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x3f0509)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x2000000000000000000000000000000020000000000000000000000000000 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have b54 : plus l z d 54 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 54 = true ↔ (∃ i,(z i).2.val=53 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 53 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j17.mpr trivial)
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
      exact peel_all [113,241] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b56,b120]) rfl
    ·
      have b56 : plus l z d 56 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 56 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 55 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_56) (eq.mp a))
      by_cases h_124 : (∃ i,(z i).2.val=59 ∧ (z i).1≠(z 0).1)
      ·
        have b124 : plus l z d 124 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 124 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 59 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_124)
        by_cases h_60 : (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1)
        ·
          have b60 : plus l z d 60 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 60 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 59 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_60)
          exact peel_all [121,249] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b60,b124]) rfl
        ·
          have b60 : plus l z d 60 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 60 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 59 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_60) (eq.mp a))
          exact peel_all [5,6,9,24,30,33,36,47,48,58,65,96,103,109,112,120,135,153,204,236,241,249] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b16,b18,b23,b24,b29,b32,b48,b51,b54,b56,b60,b67,b76,b102,b118,b120,b124]) rfl
      ·
        have b124 : plus l z d 124 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 124 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 59 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_124) (eq.mp a))
        by_cases h_60 : (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1)
        ·
          have b60 : plus l z d 60 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 60 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 59 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_60)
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
              exact peel_all [41,169] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b20,b84]) rfl
            ·
              have b20 : plus l z d 20 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 19 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_20) (eq.mp a))
              exact peel_all [5,6,9,24,30,33,36,40,47,48,58,65,96,103,109,112,121,135,153,169,204,236,241,248] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b16,b18,b20,b23,b24,b29,b32,b48,b51,b54,b56,b60,b67,b76,b84,b102,b118,b120,b124]) rfl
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
              exact peel_all [5,9,24,30,33,36,41,47,48,58,65,96,103,109,121,168] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b15,b16,b18,b20,b23,b24,b29,b32,b48,b51,b54,b60,b84]) rfl
            ·
              have b20 : plus l z d 20 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 19 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_20) (eq.mp a))
              exact peel_all [5,6,9,24,30,33,36,40,47,48,58,65,96,103,109,112,121,135,153,168,204,236,241,248] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b16,b18,b20,b23,b24,b29,b32,b48,b51,b54,b56,b60,b67,b76,b84,b102,b118,b120,b124]) rfl
        ·
          have b60 : plus l z d 60 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 60 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 59 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_60) (eq.mp a))
          exact peel_all [5,6,9,24,30,33,36,47,48,58,65,96,103,109,112,120,135,153,204,236,241,248] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b16,b18,b23,b24,b29,b32,b48,b51,b54,b56,b60,b67,b76,b102,b118,b120,b124]) rfl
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
      exact peel_all [5,6,9,24,30,33,36,47,48,58,65,96,103,109,113,135,153,204,236,240] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b16,b18,b23,b24,b29,b32,b48,b51,b54,b56,b67,b76,b102,b118,b120]) rfl
    ·
      have b56 : plus l z d 56 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 56 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 55 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_56) (eq.mp a))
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
          exact peel_all [41,169] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b20,b84]) rfl
        ·
          have b20 : plus l z d 20 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 19 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_20) (eq.mp a))
          exact peel_all [5,6,9,24,30,33,40,47,48,58,65,96,103,109,112,135,153,169,204,236,240] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b16,b20,b23,b24,b29,b32,b48,b51,b54,b56,b67,b76,b84,b102,b118,b120]) rfl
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
          exact peel_all [5,9,24,30,33,36,41,47,48,58,65,96,103,109,112,135,153,168,204,236,240] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b15,b16,b18,b20,b23,b24,b29,b32,b48,b51,b54,b56,b67,b76,b84,b102,b118,b120]) rfl
        ·
          have b20 : plus l z d 20 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 19 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_20) (eq.mp a))
          exact peel_all [5,6,9,24,30,33,40,47,48,58,65,96,103,109,112,135,153,168,204,236,240] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b16,b20,b23,b24,b29,b32,b48,b51,b54,b56,b67,b76,b84,b102,b118,b120]) rfl
