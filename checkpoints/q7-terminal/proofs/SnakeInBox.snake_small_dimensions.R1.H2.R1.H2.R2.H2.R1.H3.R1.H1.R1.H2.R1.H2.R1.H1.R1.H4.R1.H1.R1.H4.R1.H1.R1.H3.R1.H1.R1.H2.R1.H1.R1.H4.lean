import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4588025) (leaf 4211067))) (.fork (leaf 4522433) (.fork (leaf 46734412128261) (leaf 4489617)))) (.fork (.fork (leaf 39729766433) (.fork (leaf 466329117457) (leaf 16084282273381965851))) (.fork (leaf 56007327) (.fork (leaf 136902151184565) (leaf 871577492225609516479488327712))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),⟨(incC true 23 47 9 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨(monoC true 18 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 442166977231))) (.fork (leaf 56628540203047) (.fork (leaf 57842559) (leaf 130303738880045)))) (.fork (.fork (leaf 141304224768221) (.fork (leaf 62129454243881) (leaf 52615184480))) (.fork (leaf 55597677) (.fork (leaf 42548682827) (leaf 1228109365533442170262822191216))))) :=
  ⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 7 14 5 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 16 5 (by decide)),⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16404059292234702979) (.fork (leaf 139104396091565) (leaf 4292881))) (.fork (leaf 54516201) (.fork (leaf 931005867666333557036501762136) (leaf 72018749857795)))) (.fork (.fork (leaf 138005018271867) (.fork (leaf 130303738617901) (leaf 125908377247941))) (.fork (leaf 65427854876711) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 10 5 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 434381398715) (.fork (leaf 114912724033677) (leaf 4292977))) (.fork (leaf 141304358904001) (.fork (leaf 59930162339885) (leaf 141303956250857)))) (.fork (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 689))) (.fork (leaf 113811198713999) (.fork (leaf 475457037097) (leaf 4588029))))) :=
  ⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(monoC true 20 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54225993848) (.fork (leaf 55794309) (leaf 43219853397))) (.fork (leaf 4489677) (.fork (leaf 66528440279127) (leaf 138005018599635)))) (.fork (.fork (leaf 472101184289) (.fork (leaf 38118957065) (leaf 4473219))) (.fork (leaf 4538825) (.fork (leaf 120409073868827) (leaf 56728311))))) :=
  ⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),⟨(monoC true 17 6 (by decide)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 27 55 8 (by decide +kernel)),⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 46732801187861) (.fork (leaf 4399639) (leaf 125909316427875))) (.fork (leaf 54860307) (.fork (leaf 95119231787051) (leaf 1247920940039696207939779362936)))) (.fork (.fork (leaf 139105066770555) (.fork (leaf 4407763) (leaf 124807926014083))) (.fork (leaf 57731273482311) (.fork (leaf 85222285795459) (leaf 452503003883))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 12 4 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99516876496949) (.fork (leaf 69825498701911) (leaf 601))) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 467537224469) (leaf 67627146567755)))) (.fork (.fork (leaf 460020114175) (.fork (leaf 673) (leaf 54139323))) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 44535523155985) (leaf 89618989211651))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 19 38 6 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 4 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506029) (.fork (leaf 455724622579) (leaf 42817151055))) (.fork (leaf 53598585) (.fork (leaf 1138971334737397541162416439372) (leaf 4506097)))) (.fork (.fork (leaf 470893077275) (.fork (leaf 67626072629275) (leaf 99509627953203))) (.fork (.fork (leaf 107213323526147) (leaf 4243787)) (.fork (leaf 141304358510783) (leaf 4563499))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),⟨(incC true 16 32 7 (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 5 4 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54696447) (.fork (leaf 4260137) (leaf 132505178579145))) (.fork (leaf 58384681) (.fork (leaf 4374829) (leaf 1158785629363652716748094996564)))) (.fork (.fork (leaf 51809779796) (.fork (leaf 4588005) (leaf 55450203))) (.fork (leaf 42334217805837) (.fork (leaf 435992208065) (leaf 114912723574861))))) :=
  ⟨⟨⟨(monoC true 11 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 19 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57285435) (.fork (leaf 141304224686273) (leaf 62125695672337))) (.fork (leaf 56367819) (.fork (leaf 124801751244899) (leaf 54352341)))) (.fork (.fork (leaf 4587983) (.fork (leaf 62127843418129) (leaf 476933612333))) (.fork (leaf 15976165094388424707) (.fork (leaf 106115288719541) (leaf 43756789853))))) :=
  ⟨⟨⟨(monoC true 25 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 20 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 94018647187587) (.fork (leaf 139104664330421) (leaf 4571523))) (.fork (leaf 4538779) (.fork (leaf 48453926946) (leaf 129207851573347)))) (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 4374827) (leaf 58384741))) (.fork (leaf 139105067229307) (.fork (leaf 1153833264669805403740172337234) (leaf 4571585))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(endC h 49 true (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 49796268086) (.fork (leaf 4538769) (leaf 55220799))) (.fork (leaf 134702591025205) (.fork (leaf 40132468775) (leaf 138003407790235)))) (.fork (.fork (leaf 112706183635021) (.fork (leaf 871577491081897872010833952800) (leaf 4440533))) (.fork (leaf 69827243728991) (.fork (leaf 66527500754985) (leaf 55614063))))) :=
  ⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42682916941) (.fork (leaf 31339772813353) (leaf 53565813))) (.fork (leaf 4424177) (.fork (leaf 57465681) (leaf 132503030849709)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524))) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 16480603444543774819) (leaf 130307497500845))))) :=
  ⟨⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56548065) (.fork (leaf 732911281978543932467369525284) (leaf 1044890912811712427400822308902))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 4243837) (leaf 51407077454)))) (.fork (.fork (leaf 4473317) (.fork (leaf 453979579121) (leaf 42334217707533))) (.fork (leaf 623) (.fork (leaf 53205321) (leaf 121510062301325))))) :=
  ⟨⟨⟨(monoC true 21 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62125695672361) (.fork (leaf 4473321) (leaf 1010214688548219814063071363096))) (.fork (leaf 106115691372719) (.fork (leaf 42686259806) (leaf 58203051)))) (.fork (.fork (leaf 668530540958528860065840054278) (.fork (leaf 55528894341157) (leaf 4587981))) (.fork (leaf 69826975162455) (.fork (leaf 136905641205941) (leaf 106113677861009))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57662313) (.fork (leaf 575) (leaf 140203907735727))) (.fork (leaf 4440475) (.fork (leaf 464852542219) (leaf 99515801968661)))) (.fork (.fork (leaf 127008828317795) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323))) (.fork (.fork (leaf 4243795) (leaf 1247920940039705221736103870584)) (.fork (leaf 58384725) (leaf 140204578660475))))) :=
  ⟨⟨⟨(monoC true 27 10 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),⟨(incC true 22 44 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 117111747322053) (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100))) (.fork (leaf 4972718) (.fork (leaf 53008689) (leaf 112713566101581)))) (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 57105189) (leaf 68727060930605))) (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 138001260109979))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4325729) (.fork (leaf 45636067449) (leaf 443643552467))) (.fork (leaf 124805644050563) (.fork (leaf 58022805) (leaf 4235779)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4211071) (leaf 66527500738601))) (.fork (leaf 53823291506) (.fork (leaf 641) (leaf 69827109511271))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),⟨(monoC true 29 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588017) (.fork (leaf 57613155) (leaf 22541129293829))) (.fork (leaf 132503030833297) (.fork (leaf 53332555767837) (leaf 4374813)))) (.fork (.fork (leaf 4456905) (.fork (leaf 120406926319643) (leaf 464449839883))) (.fork (leaf 129207986053219) (.fork (leaf 448207512287) (leaf 137997098901619))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588027) (.fork (leaf 70927023825015) (leaf 52212482138))) (.fork (leaf 56630687948871) (.fork (leaf 95117218521101) (leaf 110511187435657)))) (.fork (.fork (leaf 437334549187) (.fork (leaf 121509793800269) (leaf 68727597867061))) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 141303956250817) (leaf 18143888236565))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69826572574823) (.fork (leaf 16516663028424859803) (leaf 138004481728715))) (.fork (leaf 124801482776611) (.fork (leaf 132505178595533) (leaf 931005867408065628105368862776)))) (.fork (.fork (leaf 58399683) (.fork (leaf 140204578824383) (leaf 747768376060085868192602570766))) (.fork (leaf 112711552868493) (.fork (leaf 53959077) (leaf 56628540153895))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 31 11 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4211023) (.fork (leaf 473577759523) (leaf 583))) (.fork (leaf 101716972740661) (.fork (leaf 4538827) (leaf 56908557)))) (.fork (.fork (leaf 4424129) (.fork (leaf 133605897822307) (leaf 55073325))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 4497955) (leaf 58384761))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),⟨(incC true 28 56 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204713140347) (.fork (leaf 4243835) (leaf 4555201))) (.fork (leaf 55530505150469) (.fork (leaf 4506001) (leaf 101716973494325)))) (.fork (.fork (leaf 593) (.fork (leaf 138003407855771) (leaf 4432411))) (.fork (leaf 70926889525345) (.fork (leaf 16079778123998781467) (leaf 136905372803273))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479488393248) (.fork (leaf 665) (leaf 473846227747))) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 52883652708) (leaf 455456154355)))) (.fork (.fork (leaf 635) (.fork (leaf 437603017411) (leaf 121509793341517))) (.fork (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352)) (.fork (leaf 57449295) (leaf 106114751783085))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 80823433846787) (.fork (leaf 69826572574767) (leaf 132507057627309))) (.fork (leaf 56531679) (.fork (leaf 54532587) (leaf 72019286728707)))) (.fork (.fork (leaf 138004481663099) (.fork (leaf 940910596906454227163330347068) (leaf 4210967))) (.fork (leaf 55401045) (.fork (leaf 615) (leaf 767577834835439090877182820374))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 21 7 (by decide)),⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 15 4 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 114912724033613) (.fork (leaf 4309361) (leaf 68726792233005))) (.fork (leaf 16516627844052246619) (.fork (leaf 1010224360840251973481320841240) (leaf 139100905971885)))) (.fork (.fork (leaf 124801482793059) (.fork (leaf 5014110) (leaf 4407759))) (.fork (leaf 58186665) (.fork (leaf 4325759) (leaf 54494462076))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 30 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 645) (.fork (leaf 53778831) (leaf 29140078370853))) (.fork (leaf 4506061) (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603)))) (.fork (.fork (leaf 57645927) (.fork (leaf 40134925950981) (leaf 68725718556749))) (.fork (leaf 569) (.fork (leaf 99509627953173) (leaf 4587977))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 27 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 464718308107) (leaf 46732801122309))) (.fork (leaf 54876693) (.fork (leaf 137997233119347) (leaf 58384717)))) (.fork (.fork (leaf 140204578857083) (.fork (leaf 124808194449539) (leaf 55253571))) (.fork (.fork (leaf 134702322458677) (leaf 40669405231)) (.fork (leaf 52822711) (leaf 911196408632676376074215096368))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 12 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(endC h 37 true (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57088803) (.fork (leaf 105015105675311) (leaf 67627146567723))) (.fork (leaf 16408510665058967587) (.fork (leaf 56171187) (leaf 138001394393243)))) (.fork (.fork (leaf 443509318355) (.fork (leaf 1143928535060736335292688089166) (leaf 58006419))) (.fork (leaf 4555181) (.fork (leaf 4440573) (leaf 4587989))))) :=
  ⟨⟨⟨(monoC true 24 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel)),⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 8 16 4 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 639) (leaf 1138976170883411369896697167948))) (.fork (leaf 4530727) (.fork (leaf 106114751766673) (leaf 53332555767885)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 136904835801289) (leaf 16480616639220310139))) (.fork (leaf 45631544647683) (.fork (leaf 46843117578) (leaf 448073278175))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(incC true 11 22 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4276521) (.fork (leaf 114912724066449) (leaf 4407719))) (.fork (leaf 130304007577645) (.fork (leaf 4522491) (leaf 1158785629363639204299945443412)))) (.fork (.fork (leaf 51944013910) (.fork (leaf 454248047345) (leaf 4210999))) (.fork (leaf 67627683438675) (.fork (leaf 822024830477183337389646970892) (leaf 4473241))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),⟨(incC true 15 31 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 461765157637) (.fork (leaf 140200686117039) (leaf 124802288115811))) (.fork (leaf 114912858317001) (.fork (leaf 931005867666333555936184696888) (leaf 58383297)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 70927023743073) (leaf 15971660945005240323))) (.fork (.fork (leaf 136905372803301) (leaf 55958169)) (.fork (leaf 4210959) (leaf 653))))) :=
  ⟨⟨⟨(incC true 20 41 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 53942691) (leaf 56628003282983))) (.fork (leaf 134705544077493) (.fork (leaf 99513654485013) (leaf 4596271)))) (.fork (.fork (leaf 4571547) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760))) (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 137996964552795))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel)),⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456953) (.fork (leaf 1054795642494563965795006758954) (leaf 139105067163771))) (.fork (leaf 95115071070253) (.fork (leaf 4596271) (leaf 61029942616163)))) (.fork (.fork (leaf 4571537) (.fork (leaf 599) (leaf 911196409186092209084383756336))) (.fork (leaf 96218475782191) (.fork (leaf 4210991) (leaf 56138415))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136901614280857) (.fork (leaf 871577492225609516479488393296) (leaf 53331750412365))) (.fork (leaf 473980461859) (.fork (leaf 4440493) (leaf 34637770743823)))) (.fork (.fork (leaf 4473301) (.fork (leaf 69827243728959) (leaf 455590388467))) (.fork (leaf 5218380) (.fork (leaf 53582199) (leaf 1138976170883411369896696709196))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 28 56 11 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456945) (.fork (leaf 470758843163) (leaf 89620063739907))) (.fork (leaf 16476099295160590435) (.fork (leaf 139104127393965) (leaf 463241732871)))) (.fork (.fork (leaf 125909315919971) (.fork (leaf 4571535) (leaf 54680061))) (.fork (leaf 132505178595473) (.fork (leaf 4301323) (leaf 58384669))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 4211047) (leaf 56630151028807))) (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 24740957888517)))) (.fork (.fork (leaf 1178595087991454503742496538716) (.fork (leaf 435857973953) (leaf 4391281))) (.fork (leaf 57269049) (.fork (leaf 851768033450220264447797690392) (leaf 141304224751809))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel)),⟨(incC true 3 7 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 25 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56351433) (.fork (leaf 5218911) (leaf 54335955))) (.fork (leaf 62128917192781) (.fork (leaf 476799378221) (leaf 70927023808625)))) (.fork (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 85221614641283))) (.fork (leaf 472369652513) (.fork (leaf 38655893521) (leaf 4538755))))) :=
  ⟨⟨⟨(monoC true 20 7 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel)),⟨(incC true 30 61 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 17 8 (by decide)),⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 27 55 10 (by decide +kernel)),⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132507191861423) (.fork (leaf 4489627) (leaf 1109271653573446052925511303232))) (.fork (leaf 48185458718) (.fork (leaf 990414902064898750246649135120) (leaf 1247920940039705221737177612408)))) (.fork (.fork (leaf 4571563) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (leaf 125907840344261) (.fork (leaf 61029808365607) (leaf 117110136316053))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452771472107) (.fork (leaf 14844413698051) (leaf 4424117))) (.fork (leaf 139103053717709) (.fork (leaf 121510062301381) (leaf 4227441)))) (.fork (.fork (leaf 467805692693) (.fork (leaf 141304358969537) (leaf 26941189365777))) (.fork (.fork (leaf 62129722466349) (leaf 15935667331822084195)) (.fork (leaf 1208304440598833875863278518376) (leaf 1010224360840251973481186525208))))) :=
  ⟨⟨⟨(incC true 14 28 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 24 49 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 460288582399) (.fork (leaf 138001260044443) (leaf 681))) (.fork (leaf 62128917192783) (.fork (leaf 124805778268291) (leaf 475322802985)))) (.fork (.fork (leaf 4522493) (.fork (leaf 4235779) (leaf 55777923))) (.fork (leaf 43085619283) (.fork (leaf 66524279119913) (leaf 53746059))))) :=
  ⟨⟨⟨(incC true 19 38 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54428711542787) (.fork (leaf 138005152948451) (leaf 68725987057741))) (.fork (leaf 136903761928345) (.fork (leaf 4440451) (leaf 4473289)))) (.fork (.fork (leaf 102814740209691) (.fork (leaf 56711925) (leaf 47245819920))) (.fork (leaf 133606032564323) (.fork (leaf 4374825) (leaf 132505178579089))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997098901611) (.fork (leaf 141304224768245) (leaf 1158778375661147563935220793428))) (.fork (leaf 66528037642343) (.fork (leaf 42414448713) (leaf 53401953)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 4243789) (leaf 1228113899115955196763739390064))) (.fork (leaf 128107668906121) (.fork (leaf 62129856897103) (leaf 16512158879041675419))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004481728683) (.fork (leaf 4571545) (leaf 56498907))) (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 114912858316945)))) (.fork (.fork (leaf 931005867666333557036501631032) (.fork (leaf 62128917192721) (leaf 478410187567))) (.fork (leaf 37933755179011) (.fork (leaf 131403384971311) (leaf 140204578693311))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70926889590897) (.fork (leaf 136904835899593) (leaf 55990941))) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 442032743119) (leaf 57826173)))) (.fork (.fork (leaf 134702322573365) (.fork (leaf 134702322065461) (leaf 466194883345))) (.fork (leaf 4456897) (.fork (leaf 4243813) (leaf 4424081))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(incC true 7 14 4 (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 451160662759) (.fork (leaf 139105066262651) (leaf 4522489))) (.fork (leaf 58384765) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)))) (.fork (.fork (leaf 97318524526737) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800))) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 139104127590573) (leaf 58384657))))) :=
  ⟨⟨⟨(incC true 13 26 6 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 61 true (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72020360470531) (.fork (leaf 138004481400955) (leaf 4243757))) (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4440549) (leaf 55417431)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 41743278143) (leaf 767577834835439091427274178582))) (.fork (leaf 53188935) (.fork (leaf 53328528777233) (leaf 4334095))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel)),⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 3 1 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57252663) (.fork (leaf 141304224751857) (leaf 120406925860891))) (.fork (leaf 119311039013061) (.fork (leaf 16512123694669062235) (leaf 56335047)))) (.fork (.fork (leaf 124801751228515) (.fork (leaf 5014111) (leaf 54319569))) (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 54628696190) (leaf 55810695))))) :=
  ⟨⟨⟨(monoC true 25 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 29140078338053) (.fork (leaf 4538829) (leaf 827006209981051255601953849358))) (.fork (leaf 139104933028021) (.fork (leaf 472235418401) (leaf 51132995575837)))) (.fork (.fork (leaf 38521659407) (.fork (leaf 99513654517813) (leaf 4505987))) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 112705109844037) (leaf 4407707))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),⟨(incC true 27 55 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133606166782051) (.fork (leaf 54893079) (leaf 137997233119339))) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 4506027) (leaf 4243797)))) (.fork (.fork (leaf 140204578791547) (.fork (leaf 4473299) (leaf 688339999733882083300511727622))) (.fork (leaf 124808731320451) (.fork (leaf 50467438656) (leaf 116008879808643))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 69825498701903))) (.fork (leaf 4972590) (.fork (leaf 911196409186092210184164016176) (leaf 467671458581)))) (.fork (.fork (leaf 131404458745903) (.fork (leaf 141304358969585) (leaf 26941189365801))) (.fork (leaf 62129722662957) (.fork (leaf 16404006515675783203) (leaf 460154348287))))) :=
  ⟨⟨⟨(incC true 14 28 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138001528610971) (.fork (leaf 54155709) (leaf 4571565))) (.fork (leaf 4465183) (.fork (leaf 945862961526514563876414799934) (leaf 53689057392)))) (.fork (.fork (leaf 455858856691) (.fork (leaf 43433863553039) (leaf 42951385169))) (.fork (leaf 119310501748873) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),⟨(monoC true 8 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 16 32 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132504104607917) (.fork (leaf 4407683) (leaf 16476112489837125755))) (.fork (leaf 102814740275227) (.fork (leaf 56695539) (leaf 54712833)))) (.fork (.fork (leaf 137997233135739) (.fork (leaf 95118829920301) (leaf 1158785629216065251710269030484))) (.fork (leaf 4440541) (.fork (leaf 53385567) (leaf 4522393))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 6 (by decide)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 4 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 985452865374135659451705769998) (.fork (leaf 931005867666333557035696324664) (leaf 478275953455))) (.fork (leaf 85214097530899) (.fork (leaf 119311441666247) (leaf 132506789388489)))) (.fork (.fork (leaf 55974555) (.fork (leaf 101717107974297) (leaf 441898509007))) (.fork (leaf 57809787) (.fork (leaf 39058595863) (leaf 140203773255855))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 18 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨(monoC true 28 8 (by decide)),⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 466060649233) (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708))) (.fork (leaf 133605898084451) (.fork (leaf 990405230067978467210733617168) (leaf 451026428647)))) (.fork (.fork (leaf 4473337) (.fork (leaf 58384753) (leaf 139105067032699))) (.fork (leaf 119311441764563) (.fork (leaf 124807791796355) (leaf 65427989127267))))) :=
  ⟨⟨⟨(incC true 23 47 7 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),⟨(endC h 55 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 50064736314) (.fork (leaf 85222151577731) (leaf 55237185))) (.fork (leaf 40266702889) (.fork (leaf 911196409186092210183895384112) (leaf 57072417)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 70926621089889) (leaf 56154801))) (.fork (.fork (leaf 45099130993) (leaf 57990033)) (.fork (leaf 4489645) (leaf 1257824460501553204927940493436))))) :=
  ⟨⟨⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩,⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522453) (.fork (leaf 53286355050) (leaf 55630449))) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1138976170440675999679115264076) (leaf 4489713)))) (.fork (.fork (leaf 67626072694811) (.fork (leaf 119311307448473) (leaf 107212249784323))) (.fork (leaf 14844950634499) (.fork (leaf 127008827564131) (leaf 46574649350))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4227369) (.fork (leaf 4555237) (leaf 454113813233))) (.fork (leaf 42334217674757) (.fork (leaf 130306155323469) (leaf 461630923525)))) (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 53331750395921) (leaf 58219437))) (.fork (leaf 140204578889967) (.fork (leaf 70927023808609) (leaf 4571575))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 649) (.fork (leaf 85221748859011) (leaf 30239724216359))) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 139104664461493) (leaf 577)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4522395) (leaf 56875785))) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55040553) (.fork (leaf 137996964618331) (leaf 58384737))) (.fork (leaf 138005018534011) (.fork (leaf 97318389293101) (leaf 125908377215173)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 4440501) (leaf 4260209))) (.fork (.fork (leaf 62125695688749) (leaf 106115557138605)) (.fork (leaf 46173003905) (leaf 443777786579))))) :=
  ⟨⟨⟨(monoC true 13 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53331750412305) (.fork (leaf 124806046703747) (leaf 58039191))) (.fork (leaf 4268551) (.fork (leaf 643) (leaf 53762445)))) (.fork (.fork (leaf 4440525) (.fork (leaf 69827109511223) (leaf 138005287166179))) (.fork (leaf 57629541) (.fork (leaf 53332555702301) (leaf 120406926254107))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 27 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 464584073995) (.fork (leaf 29139004465157) (leaf 47380054034))) (.fork (leaf 125909316690019) (.fork (leaf 737863646672391243276268879882) (leaf 137997098901595)))) (.fork (.fork (leaf 836910939368709853920291733522) (.fork (leaf 1158785629363652716749034913876) (leaf 70927023824991))) (.fork (leaf 633) (.fork (leaf 437468783299) (leaf 112713163448397))))) :=
  ⟨⟨⟨(incC true 22 44 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66528305913909) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909))) (.fork (leaf 4276569) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)))) (.fork (.fork (leaf 16408563441617887363) (.fork (leaf 132507057823917) (leaf 56515293))) (.fork (leaf 54499815) (.fork (leaf 931005867666333557036501762104) (leaf 7129))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩,⟨(monoC true 10 4 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70926889590881) (.fork (leaf 85218258296859) (leaf 106115288703129))) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 33538661785629) (leaf 473711993635)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 56924943) (leaf 4489665))) (.fork (.fork (leaf 49259331630) (leaf 4456849)) (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),⟨(monoC true 23 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4588025) (leaf 4211067))) (.fork (leaf 4522433) (.fork (leaf 46734412128261) (leaf 4489617)))) (.fork (.fork (leaf 39729766433) (.fork (leaf 466329117457) (leaf 16084282273381965851))) (.fork (leaf 56007327) (.fork (leaf 136902151184565) (leaf 871577492225609516479488327712))))) (.fork (.fork (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 442166977231))) (.fork (leaf 56628540203047) (.fork (leaf 57842559) (leaf 130303738880045)))) (.fork (.fork (leaf 141304224768221) (.fork (leaf 62129454243881) (leaf 52615184480))) (.fork (leaf 55597677) (.fork (leaf 42548682827) (leaf 1228109365533442170262822191216)))))) (.fork (.fork (.fork (.fork (leaf 16404059292234702979) (.fork (leaf 139104396091565) (leaf 4292881))) (.fork (leaf 54516201) (.fork (leaf 931005867666333557036501762136) (leaf 72018749857795)))) (.fork (.fork (leaf 138005018271867) (.fork (leaf 130303738617901) (leaf 125908377247941))) (.fork (leaf 65427854876711) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687))))) (.fork (.fork (.fork (leaf 434381398715) (.fork (leaf 114912724033677) (leaf 4292977))) (.fork (leaf 141304358904001) (.fork (leaf 59930162339885) (leaf 141303956250857)))) (.fork (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 689))) (.fork (leaf 113811198713999) (.fork (leaf 475457037097) (leaf 4588029))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54225993848) (.fork (leaf 55794309) (leaf 43219853397))) (.fork (leaf 4489677) (.fork (leaf 66528440279127) (leaf 138005018599635)))) (.fork (.fork (leaf 472101184289) (.fork (leaf 38118957065) (leaf 4473219))) (.fork (leaf 4538825) (.fork (leaf 120409073868827) (leaf 56728311))))) (.fork (.fork (.fork (leaf 46732801187861) (.fork (leaf 4399639) (leaf 125909316427875))) (.fork (leaf 54860307) (.fork (leaf 95119231787051) (leaf 1247920940039696207939779362936)))) (.fork (.fork (leaf 139105066770555) (.fork (leaf 4407763) (leaf 124807926014083))) (.fork (leaf 57731273482311) (.fork (leaf 85222285795459) (leaf 452503003883)))))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (.fork (leaf 69825498701911) (leaf 601))) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 467537224469) (leaf 67627146567755)))) (.fork (.fork (leaf 460020114175) (.fork (leaf 673) (leaf 54139323))) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 44535523155985) (leaf 89618989211651))))) (.fork (.fork (.fork (leaf 4506029) (.fork (leaf 455724622579) (leaf 42817151055))) (.fork (leaf 53598585) (.fork (leaf 1138971334737397541162416439372) (leaf 4506097)))) (.fork (.fork (leaf 470893077275) (.fork (leaf 67626072629275) (leaf 99509627953203))) (.fork (.fork (leaf 107213323526147) (leaf 4243787)) (.fork (leaf 141304358510783) (leaf 4563499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54696447) (.fork (leaf 4260137) (leaf 132505178579145))) (.fork (leaf 58384681) (.fork (leaf 4374829) (leaf 1158785629363652716748094996564)))) (.fork (.fork (leaf 51809779796) (.fork (leaf 4588005) (leaf 55450203))) (.fork (leaf 42334217805837) (.fork (leaf 435992208065) (leaf 114912723574861))))) (.fork (.fork (.fork (leaf 57285435) (.fork (leaf 141304224686273) (leaf 62125695672337))) (.fork (leaf 56367819) (.fork (leaf 124801751244899) (leaf 54352341)))) (.fork (.fork (leaf 4587983) (.fork (leaf 62127843418129) (leaf 476933612333))) (.fork (leaf 15976165094388424707) (.fork (leaf 106115288719541) (leaf 43756789853)))))) (.fork (.fork (.fork (.fork (leaf 94018647187587) (.fork (leaf 139104664330421) (leaf 4571523))) (.fork (leaf 4538779) (.fork (leaf 48453926946) (leaf 129207851573347)))) (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 4374827) (leaf 58384741))) (.fork (leaf 139105067229307) (.fork (leaf 1153833264669805403740172337234) (leaf 4571585))))) (.fork (.fork (.fork (leaf 49796268086) (.fork (leaf 4538769) (leaf 55220799))) (.fork (leaf 134702591025205) (.fork (leaf 40132468775) (leaf 138003407790235)))) (.fork (.fork (leaf 112706183635021) (.fork (leaf 871577491081897872010833952800) (leaf 4440533))) (.fork (leaf 69827243728991) (.fork (leaf 66527500754985) (leaf 55614063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42682916941) (.fork (leaf 31339772813353) (leaf 53565813))) (.fork (leaf 4424177) (.fork (leaf 57465681) (leaf 132503030849709)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524))) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 16480603444543774819) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 56548065) (.fork (leaf 732911281978543932467369525284) (leaf 1044890912811712427400822308902))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 4243837) (leaf 51407077454)))) (.fork (.fork (leaf 4473317) (.fork (leaf 453979579121) (leaf 42334217707533))) (.fork (leaf 623) (.fork (leaf 53205321) (leaf 121510062301325)))))) (.fork (.fork (.fork (.fork (leaf 62125695672361) (.fork (leaf 4473321) (leaf 1010214688548219814063071363096))) (.fork (leaf 106115691372719) (.fork (leaf 42686259806) (leaf 58203051)))) (.fork (.fork (leaf 668530540958528860065840054278) (.fork (leaf 55528894341157) (leaf 4587981))) (.fork (leaf 69826975162455) (.fork (leaf 136905641205941) (leaf 106113677861009))))) (.fork (.fork (.fork (leaf 57662313) (.fork (leaf 575) (leaf 140203907735727))) (.fork (leaf 4440475) (.fork (leaf 464852542219) (leaf 99515801968661)))) (.fork (.fork (leaf 127008828317795) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323))) (.fork (.fork (leaf 4243795) (leaf 1247920940039705221736103870584)) (.fork (leaf 58384725) (leaf 140204578660475))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117111747322053) (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100))) (.fork (leaf 4972718) (.fork (leaf 53008689) (leaf 112713566101581)))) (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 57105189) (leaf 68727060930605))) (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 138001260109979))))) (.fork (.fork (.fork (leaf 4325729) (.fork (leaf 45636067449) (leaf 443643552467))) (.fork (leaf 124805644050563) (.fork (leaf 58022805) (leaf 4235779)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4211071) (leaf 66527500738601))) (.fork (leaf 53823291506) (.fork (leaf 641) (leaf 69827109511271)))))) (.fork (.fork (.fork (.fork (leaf 4588017) (.fork (leaf 57613155) (leaf 22541129293829))) (.fork (leaf 132503030833297) (.fork (leaf 53332555767837) (leaf 4374813)))) (.fork (.fork (leaf 4456905) (.fork (leaf 120406926319643) (leaf 464449839883))) (.fork (leaf 129207986053219) (.fork (leaf 448207512287) (leaf 137997098901619))))) (.fork (.fork (.fork (leaf 4588027) (.fork (leaf 70927023825015) (leaf 52212482138))) (.fork (leaf 56630687948871) (.fork (leaf 95117218521101) (leaf 110511187435657)))) (.fork (.fork (leaf 437334549187) (.fork (leaf 121509793800269) (leaf 68727597867061))) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 141303956250817) (leaf 18143888236565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574823) (.fork (leaf 16516663028424859803) (leaf 138004481728715))) (.fork (leaf 124801482776611) (.fork (leaf 132505178595533) (leaf 931005867408065628105368862776)))) (.fork (.fork (leaf 58399683) (.fork (leaf 140204578824383) (leaf 747768376060085868192602570766))) (.fork (leaf 112711552868493) (.fork (leaf 53959077) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 4211023) (.fork (leaf 473577759523) (leaf 583))) (.fork (leaf 101716972740661) (.fork (leaf 4538827) (leaf 56908557)))) (.fork (.fork (leaf 4424129) (.fork (leaf 133605897822307) (leaf 55073325))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 4497955) (leaf 58384761)))))) (.fork (.fork (.fork (.fork (leaf 140204713140347) (.fork (leaf 4243835) (leaf 4555201))) (.fork (leaf 55530505150469) (.fork (leaf 4506001) (leaf 101716973494325)))) (.fork (.fork (leaf 593) (.fork (leaf 138003407855771) (leaf 4432411))) (.fork (leaf 70926889525345) (.fork (leaf 16079778123998781467) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 871577492225609516479488393248) (.fork (leaf 665) (leaf 473846227747))) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 52883652708) (leaf 455456154355)))) (.fork (.fork (leaf 635) (.fork (leaf 437603017411) (leaf 121509793341517))) (.fork (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352)) (.fork (leaf 57449295) (leaf 106114751783085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 80823433846787) (.fork (leaf 69826572574767) (leaf 132507057627309))) (.fork (leaf 56531679) (.fork (leaf 54532587) (leaf 72019286728707)))) (.fork (.fork (leaf 138004481663099) (.fork (leaf 940910596906454227163330347068) (leaf 4210967))) (.fork (leaf 55401045) (.fork (leaf 615) (leaf 767577834835439090877182820374))))) (.fork (.fork (.fork (leaf 114912724033613) (.fork (leaf 4309361) (leaf 68726792233005))) (.fork (leaf 16516627844052246619) (.fork (leaf 1010224360840251973481320841240) (leaf 139100905971885)))) (.fork (.fork (leaf 124801482793059) (.fork (leaf 5014110) (leaf 4407759))) (.fork (leaf 58186665) (.fork (leaf 4325759) (leaf 54494462076)))))) (.fork (.fork (.fork (.fork (leaf 645) (.fork (leaf 53778831) (leaf 29140078370853))) (.fork (leaf 4506061) (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603)))) (.fork (.fork (leaf 57645927) (.fork (leaf 40134925950981) (leaf 68725718556749))) (.fork (leaf 569) (.fork (leaf 99509627953173) (leaf 4587977))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 464718308107) (leaf 46732801122309))) (.fork (leaf 54876693) (.fork (leaf 137997233119347) (leaf 58384717)))) (.fork (.fork (leaf 140204578857083) (.fork (leaf 124808194449539) (leaf 55253571))) (.fork (.fork (leaf 134702322458677) (leaf 40669405231)) (.fork (leaf 52822711) (leaf 911196408632676376074215096368))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57088803) (.fork (leaf 105015105675311) (leaf 67627146567723))) (.fork (leaf 16408510665058967587) (.fork (leaf 56171187) (leaf 138001394393243)))) (.fork (.fork (leaf 443509318355) (.fork (leaf 1143928535060736335292688089166) (leaf 58006419))) (.fork (leaf 4555181) (.fork (leaf 4440573) (leaf 4587989))))) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 639) (leaf 1138976170883411369896697167948))) (.fork (leaf 4530727) (.fork (leaf 106114751766673) (leaf 53332555767885)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 136904835801289) (leaf 16480616639220310139))) (.fork (leaf 45631544647683) (.fork (leaf 46843117578) (leaf 448073278175)))))) (.fork (.fork (.fork (.fork (leaf 4276521) (.fork (leaf 114912724066449) (leaf 4407719))) (.fork (leaf 130304007577645) (.fork (leaf 4522491) (leaf 1158785629363639204299945443412)))) (.fork (.fork (leaf 51944013910) (.fork (leaf 454248047345) (leaf 4210999))) (.fork (leaf 67627683438675) (.fork (leaf 822024830477183337389646970892) (leaf 4473241))))) (.fork (.fork (.fork (leaf 461765157637) (.fork (leaf 140200686117039) (leaf 124802288115811))) (.fork (leaf 114912858317001) (.fork (leaf 931005867666333555936184696888) (leaf 58383297)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 70927023743073) (leaf 15971660945005240323))) (.fork (.fork (leaf 136905372803301) (leaf 55958169)) (.fork (leaf 4210959) (leaf 653)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 53942691) (leaf 56628003282983))) (.fork (leaf 134705544077493) (.fork (leaf 99513654485013) (leaf 4596271)))) (.fork (.fork (leaf 4571547) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760))) (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 137996964552795))))) (.fork (.fork (.fork (leaf 4456953) (.fork (leaf 1054795642494563965795006758954) (leaf 139105067163771))) (.fork (leaf 95115071070253) (.fork (leaf 4596271) (leaf 61029942616163)))) (.fork (.fork (leaf 4571537) (.fork (leaf 599) (leaf 911196409186092209084383756336))) (.fork (leaf 96218475782191) (.fork (leaf 4210991) (leaf 56138415)))))) (.fork (.fork (.fork (.fork (leaf 136901614280857) (.fork (leaf 871577492225609516479488393296) (leaf 53331750412365))) (.fork (leaf 473980461859) (.fork (leaf 4440493) (leaf 34637770743823)))) (.fork (.fork (leaf 4473301) (.fork (leaf 69827243728959) (leaf 455590388467))) (.fork (leaf 5218380) (.fork (leaf 53582199) (leaf 1138976170883411369896696709196))))) (.fork (.fork (.fork (leaf 4456945) (.fork (leaf 470758843163) (leaf 89620063739907))) (.fork (leaf 16476099295160590435) (.fork (leaf 139104127393965) (leaf 463241732871)))) (.fork (.fork (leaf 125909315919971) (.fork (leaf 4571535) (leaf 54680061))) (.fork (leaf 132505178595473) (.fork (leaf 4301323) (leaf 58384669))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 4211047) (leaf 56630151028807))) (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 24740957888517)))) (.fork (.fork (leaf 1178595087991454503742496538716) (.fork (leaf 435857973953) (leaf 4391281))) (.fork (leaf 57269049) (.fork (leaf 851768033450220264447797690392) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 56351433) (.fork (leaf 5218911) (leaf 54335955))) (.fork (leaf 62128917192781) (.fork (leaf 476799378221) (leaf 70927023808625)))) (.fork (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 85221614641283))) (.fork (leaf 472369652513) (.fork (leaf 38655893521) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (leaf 132507191861423) (.fork (leaf 4489627) (leaf 1109271653573446052925511303232))) (.fork (leaf 48185458718) (.fork (leaf 990414902064898750246649135120) (leaf 1247920940039705221737177612408)))) (.fork (.fork (leaf 4571563) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (leaf 125907840344261) (.fork (leaf 61029808365607) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 452771472107) (.fork (leaf 14844413698051) (leaf 4424117))) (.fork (leaf 139103053717709) (.fork (leaf 121510062301381) (leaf 4227441)))) (.fork (.fork (leaf 467805692693) (.fork (leaf 141304358969537) (leaf 26941189365777))) (.fork (.fork (leaf 62129722466349) (leaf 15935667331822084195)) (.fork (leaf 1208304440598833875863278518376) (leaf 1010224360840251973481186525208)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 460288582399) (.fork (leaf 138001260044443) (leaf 681))) (.fork (leaf 62128917192783) (.fork (leaf 124805778268291) (leaf 475322802985)))) (.fork (.fork (leaf 4522493) (.fork (leaf 4235779) (leaf 55777923))) (.fork (leaf 43085619283) (.fork (leaf 66524279119913) (leaf 53746059))))) (.fork (.fork (.fork (leaf 54428711542787) (.fork (leaf 138005152948451) (leaf 68725987057741))) (.fork (leaf 136903761928345) (.fork (leaf 4440451) (leaf 4473289)))) (.fork (.fork (leaf 102814740209691) (.fork (leaf 56711925) (leaf 47245819920))) (.fork (leaf 133606032564323) (.fork (leaf 4374825) (leaf 132505178579089)))))) (.fork (.fork (.fork (.fork (leaf 137997098901611) (.fork (leaf 141304224768245) (leaf 1158778375661147563935220793428))) (.fork (leaf 66528037642343) (.fork (leaf 42414448713) (leaf 53401953)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 4243789) (leaf 1228113899115955196763739390064))) (.fork (leaf 128107668906121) (.fork (leaf 62129856897103) (leaf 16512158879041675419))))) (.fork (.fork (.fork (leaf 138004481728683) (.fork (leaf 4571545) (leaf 56498907))) (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 114912858316945)))) (.fork (.fork (leaf 931005867666333557036501631032) (.fork (leaf 62128917192721) (leaf 478410187567))) (.fork (leaf 37933755179011) (.fork (leaf 131403384971311) (leaf 140204578693311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926889590897) (.fork (leaf 136904835899593) (leaf 55990941))) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 442032743119) (leaf 57826173)))) (.fork (.fork (leaf 134702322573365) (.fork (leaf 134702322065461) (leaf 466194883345))) (.fork (leaf 4456897) (.fork (leaf 4243813) (leaf 4424081))))) (.fork (.fork (.fork (leaf 451160662759) (.fork (leaf 139105066262651) (leaf 4522489))) (.fork (leaf 58384765) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)))) (.fork (.fork (leaf 97318524526737) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800))) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 139104127590573) (leaf 58384657)))))) (.fork (.fork (.fork (.fork (leaf 72020360470531) (.fork (leaf 138004481400955) (leaf 4243757))) (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4440549) (leaf 55417431)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 41743278143) (leaf 767577834835439091427274178582))) (.fork (leaf 53188935) (.fork (leaf 53328528777233) (leaf 4334095))))) (.fork (.fork (.fork (leaf 57252663) (.fork (leaf 141304224751857) (leaf 120406925860891))) (.fork (leaf 119311039013061) (.fork (leaf 16512123694669062235) (leaf 56335047)))) (.fork (.fork (leaf 124801751228515) (.fork (leaf 5014111) (leaf 54319569))) (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 54628696190) (leaf 55810695))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29140078338053) (.fork (leaf 4538829) (leaf 827006209981051255601953849358))) (.fork (leaf 139104933028021) (.fork (leaf 472235418401) (leaf 51132995575837)))) (.fork (.fork (leaf 38521659407) (.fork (leaf 99513654517813) (leaf 4505987))) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 112705109844037) (leaf 4407707))))) (.fork (.fork (.fork (leaf 133606166782051) (.fork (leaf 54893079) (leaf 137997233119339))) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 4506027) (leaf 4243797)))) (.fork (.fork (leaf 140204578791547) (.fork (leaf 4473299) (leaf 688339999733882083300511727622))) (.fork (leaf 124808731320451) (.fork (leaf 50467438656) (leaf 116008879808643)))))) (.fork (.fork (.fork (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 69825498701903))) (.fork (leaf 4972590) (.fork (leaf 911196409186092210184164016176) (leaf 467671458581)))) (.fork (.fork (leaf 131404458745903) (.fork (leaf 141304358969585) (leaf 26941189365801))) (.fork (leaf 62129722662957) (.fork (leaf 16404006515675783203) (leaf 460154348287))))) (.fork (.fork (.fork (leaf 138001528610971) (.fork (leaf 54155709) (leaf 4571565))) (.fork (leaf 4465183) (.fork (leaf 945862961526514563876414799934) (leaf 53689057392)))) (.fork (.fork (leaf 455858856691) (.fork (leaf 43433863553039) (leaf 42951385169))) (.fork (leaf 119310501748873) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132504104607917) (.fork (leaf 4407683) (leaf 16476112489837125755))) (.fork (leaf 102814740275227) (.fork (leaf 56695539) (leaf 54712833)))) (.fork (.fork (leaf 137997233135739) (.fork (leaf 95118829920301) (leaf 1158785629216065251710269030484))) (.fork (leaf 4440541) (.fork (leaf 53385567) (leaf 4522393))))) (.fork (.fork (.fork (leaf 985452865374135659451705769998) (.fork (leaf 931005867666333557035696324664) (leaf 478275953455))) (.fork (leaf 85214097530899) (.fork (leaf 119311441666247) (leaf 132506789388489)))) (.fork (.fork (leaf 55974555) (.fork (leaf 101717107974297) (leaf 441898509007))) (.fork (leaf 57809787) (.fork (leaf 39058595863) (leaf 140203773255855)))))) (.fork (.fork (.fork (.fork (leaf 466060649233) (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708))) (.fork (leaf 133605898084451) (.fork (leaf 990405230067978467210733617168) (leaf 451026428647)))) (.fork (.fork (leaf 4473337) (.fork (leaf 58384753) (leaf 139105067032699))) (.fork (leaf 119311441764563) (.fork (leaf 124807791796355) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 50064736314) (.fork (leaf 85222151577731) (leaf 55237185))) (.fork (leaf 40266702889) (.fork (leaf 911196409186092210183895384112) (leaf 57072417)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 70926621089889) (leaf 56154801))) (.fork (.fork (leaf 45099130993) (leaf 57990033)) (.fork (leaf 4489645) (leaf 1257824460501553204927940493436)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522453) (.fork (leaf 53286355050) (leaf 55630449))) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1138976170440675999679115264076) (leaf 4489713)))) (.fork (.fork (leaf 67626072694811) (.fork (leaf 119311307448473) (leaf 107212249784323))) (.fork (leaf 14844950634499) (.fork (leaf 127008827564131) (leaf 46574649350))))) (.fork (.fork (.fork (leaf 4227369) (.fork (leaf 4555237) (leaf 454113813233))) (.fork (leaf 42334217674757) (.fork (leaf 130306155323469) (leaf 461630923525)))) (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 53331750395921) (leaf 58219437))) (.fork (leaf 140204578889967) (.fork (leaf 70927023808609) (leaf 4571575)))))) (.fork (.fork (.fork (.fork (leaf 649) (.fork (leaf 85221748859011) (leaf 30239724216359))) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 139104664461493) (leaf 577)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4522395) (leaf 56875785))) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888))))) (.fork (.fork (.fork (leaf 55040553) (.fork (leaf 137996964618331) (leaf 58384737))) (.fork (leaf 138005018534011) (.fork (leaf 97318389293101) (leaf 125908377215173)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 4440501) (leaf 4260209))) (.fork (.fork (leaf 62125695688749) (leaf 106115557138605)) (.fork (leaf 46173003905) (leaf 443777786579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53331750412305) (.fork (leaf 124806046703747) (leaf 58039191))) (.fork (leaf 4268551) (.fork (leaf 643) (leaf 53762445)))) (.fork (.fork (leaf 4440525) (.fork (leaf 69827109511223) (leaf 138005287166179))) (.fork (leaf 57629541) (.fork (leaf 53332555702301) (leaf 120406926254107))))) (.fork (.fork (.fork (leaf 464584073995) (.fork (leaf 29139004465157) (leaf 47380054034))) (.fork (leaf 125909316690019) (.fork (leaf 737863646672391243276268879882) (leaf 137997098901595)))) (.fork (.fork (leaf 836910939368709853920291733522) (.fork (leaf 1158785629363652716749034913876) (leaf 70927023824991))) (.fork (leaf 633) (.fork (leaf 437468783299) (leaf 112713163448397)))))) (.fork (.fork (.fork (.fork (leaf 66528305913909) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909))) (.fork (leaf 4276569) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)))) (.fork (.fork (leaf 16408563441617887363) (.fork (leaf 132507057823917) (leaf 56515293))) (.fork (leaf 54499815) (.fork (leaf 931005867666333557036501762104) (leaf 7129))))) (.fork (.fork (.fork (leaf 70926889590881) (.fork (leaf 85218258296859) (leaf 106115288703129))) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 33538661785629) (leaf 473711993635)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 56924943) (leaf 4489665))) (.fork (.fork (leaf 49259331630) (leaf 4456849)) (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281878,121467463002502402082,534159104239995441562336990148530228,64095750325580225478420028559421,3961659608259595000986059673663,64313627772494452406802274422848,127596536630518583369,8451416384296620163979120717,8451416384296690532723298383,559878120757257931113495510918467695,147384471674,109803245691,122368679916897112195,121467414623990780036,3822993396831870252159535779973,36775956614,38386765959,38923702408,40534511753,43219193994,44830003339,45366939788,49125494925,51273240718,53957922959,54494859408,55568732305,56105668754,56642605203,57179541652,58253414549,59327287446,62548906135,64696651928,66844397721,68992143514,170744811675,65205646986681122304280148152476,1901354979486,1907260625055,127989809984170758305,15624128417435820,15575371702440109,1038482444534174224814256,8451416384314775299976958156,303476245283290184458277073,64095780548725715844149396213970,1761687081174,534384122154074030099481116688617690,122688147676,146312696029,125911208158,305741993610885359085577106872766697696,150605435105,123761889507,148996395236,145238757605,86238722273439383881367815941645631050595296612590,149531693295,64095819234351943512282986811632,37971087502987729356439623719227637,534159104239995441562336990148530423,121467608145554379005,117432083801528930567,244597424051107799771622916636940865801,252573684006177816238196290913606439178,2463393257459130793531848191648070000187452348797208,8153984033592630577723019547,4482700129461215894136961126892461297949,8560440773122258826367439138,106551312390378294972707,265865153430275555696232120871325012260,148461097253,146850484518,1840079802664,3644632100508856551023087980843,15324652449206578,1797660381493,1803565961526,15320253865824567,37808897559263344393583656522289467,1031704150026294503215422,1798198038851,150605697355,148997968207,126769088193474859345,567164715057864448183450861143331155,1846523040084,1852427899222,121503641340619854167,1834710438232,306806014093868873628156406454910215135405183326,15223485031092585,25151980588367353846827924534792554,1786386157931,14682447462109549,337644682622688423273093138116352282991,121467801659600867696,15421421283807602,15131114779873656,69235813989854400959545846600058,119089606531404501371,126764729727234609532,38682501290526603175637321275183071092642178,4721985020816235739213540194724495856006,3268289863133344097525284802951,70581075010332554258768285503884,1051739546661867618931088,567179788214572678761046820105851288,147386044825,3693336544184603035,133428318622,233962301555045857633859777429498761636,2462637529805842987774827795377175969350531116274095,147386438064,1393964740100260887103775631151765384991158,69927305056287634861903425376696,14928779943711161,122296565148254540218,127161046494980149692,1051739115552189626388925,8398524109233535368553402814,8345329897430965788102201791,126372767029025149376,8371927150906203168004215233,305740289611161949215212099532488085955,4692738435204877347167925724912043528649,1051738754028333201691091,128386126751916298710,8451413137669663191098036697,90989004122520579011121121537226811674958311461340,1041729071504341245628897,121503834854666342883,126764681347112178148,123918058929422537190,124314230557874655719,8451413137669733559842214377,244591987909763624186192053007472300522,121936281575574475243,150607008236,127161042247548441069,3367337155829698736964179202542,68800059097207241285037682954736,90989004122520579011160741663113041916900956967409,4736606528769869814110629977566932472313,69235813985132034476676201386491,15527371394191870,20402606591]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 64989092940411580392579431369779213669949124350138494043019223974924379556537861059859922312307809737813913579274176530443300018310073175143421287632931917633826830931909212007034637086406697380992840593005442932900154237378035324828087255410171168184427524554137651721231701934386698902212645378948866631489881971530878968430310172226783877186931843698186355059881456169366658159475790590861091054843920443937018055868838635291182496619855088760258934775505881220074730296731796499730459480682897944135493153532828356187118331696667103192852726748165314258616245467579972935671420218447292083574879328883845814740227724172532153666634463400975035677349995330535409919541890430798996827727883578979171510717641319812094293019128779691230725545851263174832639848867155213875427917743268562258383550517568692390747995175410343181918447843113643749455658082115237992034382729357140077876116997786560452280651405581678476623481787580448642254586903040831389415058073483244120311569098116003220030316366783791017205128489686847344924094441398048877853903267697103345443964669515869295718001542808319482365153105369040373838024829035281436421360915778397458255281734835987361320501154556348103638360242408372330255040457661387762806282695026222312598806827359935141159075130217943351275150154930810407283255570188048994570889268133415044277688642902248343011726261228831020624741739190892122698384111960525573093888366748937574174215577578507700934901461326918874724741558906185744942513603588251914310229060282337361470528941793202358119807004673169960315104844699221189929916260760556601794166580697781313177864965610827805689756959541395245204121632426535042481758481441999403762997353018682238398104222712171864939594891289849149301898036580257379573010273431684575029700777852622875339050861382528255627389535991867946663361397029309415444668959484886456264165611734221247265290672145139833779798291570401704626240303552977643678984687581657172553571779292114582594011663586834225543413856283624540501669530617769679778244857649530059097206127779025056983828536063494869708914004042964555896153663856818423010547180016878561856561376389325663265485547518265364529125676828571188578741728337652120938848822348291197670374414328320327406998375950606595723246271762617880350247024865696069951805809072305083562071205212764993806262955983709047862780551311587100351362277821253164359072315361464103575732583734515692455124372889866737343256882300263422965223083148953739146992087070854274969153097933412895491091396222493163862094087567042511679987958986853124085430698612311540774941445477610031541716680189640188229108773113757147209148732701889525677245991550859324849661740558883190608058936921920656672904632056880167965921365122026346000097952404188814096891012571450609003497801141457028470865232832005217673192568776635048790560409885587020269253884226523822716015949305826298052156443863508856607414517794528953910651251786241428400127466023486156826074285579461888460747704521694232862733151284474040202746075905269690849136469381092343997960501626560507755970385578570545216771558580414579965524970850446378338026846242384573700716079056994481304916574866088804756761701267418938031494369148801761309042512294142938717781195245636144128347540623812034334223141340680373058125234928539232823700488721118976646669325314861910816652608024081575904221426355851632294075544826666374905002555244252825523349824392854363215171964363123649833049391402)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [8533844405090736984523903488,1870148243969,41945271053836209382297112546185731,15122317612913156,70581075010332608579074835452426,15623750214062605,271179793743935201531046476141237637653,69235813991036703948119510979099,4736615763168766612058005986942802563614,4391827956366854029754321844797257650721,133427139106,14730843690865187,135576195620,69235815202176403069772645077542,69235818830280045900932190638633,297767761025218769955777777254577214010,121900248380509000252,4446932103659464068746516369982,46710264385,148457951810,1038482426519775446143568,297762730957926503398663511738679300689,24015571421208787734643801228251737,1798197318234,1785849221723,122296560900822831708,576495316749756603471949587488772726,1845984662161,1038482372476579113144978,1845986103956,1857798705813,140938351257,42269611266746657269405941041074843,305742804907268296669350351100885471902,1031694024579704590013089,37808897559263787151593374316860068,749587253472214628311168930295561578597415864314909204423301441979378930354,36843219267795362675362925625846765180785345,244597423595527730689330853911855600322,2414410473457385426903898047897985166318374012162757,30506011840789485154589468643824328,8451637450077511537241461455,14836409692426960,1312285674574777629875369380464749965480663,2504638410930206115896554092240310257160923,4391785119917771117426386468202541585118,64551381168808963453445864526563,4991683760158820886944415486692,2463369707872201145193810729929574083517702033478373,20317596274114704589216721436385055804053146179874165484,128386078372599272175,20317596274114748145359687316508379116002897446205231863,66819355034349912225277164983052,20443308798951332310040460416442566705849839656166855441,20640857052266075795688216087911161249050692746135835412,15276268031677208,300614905613042418422613088397497777534447751970,8318655609919902329097786155,8292059241888380487254250284,14735224557114159,1377623211850386526378156541195948244702007,283144549279841255679351079270186554168,4575714142308998702820921643833,5358039045545741793034449818427,559878120757249813249022404493906755,166441931261121048321747677525398451494425916303927605826386,4338039321449963725856814863187,3961699507091521129016755229526,274454940333379726998606685,266528063735506930964549791254217921374,123918058931033346912,4912455596463784758257938600801,297767842154853557047076794422966358883,303467979844908465599124328,69235813991036703948121926898537,8451637449356935600889205610,2931588308253025844315112641388,29857420400348812579478538015904621,30506536735829361033118351235912558,29857420399141067405525622757692272,24015403004543931401038843736167281,297767842154857184562459473043582358387,32291319492581300620417374741435253,4912437462133768681051288769398,4516285764802221305012859179895,321692972949234104031969997296585806712,3307908780684086572792720855929,3307908780684086572792722690938,2693854246634682870958395888508,236621000826574076888484617188686304125,3644650234838908665829292249982,3644650234838872628229737812863,3644650234838908665822849799040,3307908780684086572791647114113,3723878398533908756916214698882,3723869935610413541557664486275,4991683760158784831759117456260,4991683760158820886948710454149,3723878398533908756920509666183,4516285765982939033116906623880,4635142517454610866992379990921,4635142516864261006841076126602,4991675297235325671585865274251,4635142517454556817199781778316,3723878398533872701730916668301,4338039320564501984921908876174,3406956072347351475513652417423,4833217762395335503453114078096,3961620920271913868842934473617,3961659608259595000986596676498,4575714140242945341170752361363,4912455596463820795857493037972,4912455596463820787054957564821,4912455596463820795857494086550,4912455596463820795851050587031,3367337155829644687171580990360,29856945013239396743135804331037593,11107018054345552226680508951688139331301643164,10527187777519456040206032219439163946605876125,10125714474249002219938788087332641783094023070,14735242274247583,1762224018336,1774036620193,1810011362210,1810548298659,1834173502372,1881960846245,1894310384550,5486784809631421341623958737831,44785719597174923942692205560665000,44461201043516497215909049540088745,44947978874004137306083783570953130,44461379309302662587322272380752811,43812421430149504133847051557016492,44786076203709068153779755927016365,45435113311025921607346067968168878,4736716620114328340358944851130610750383,38803245693227757678421519636638503999542192,350936555694264008684753275828303762353,146312958898,5397653126802873961831221793716,44217812128272677170821682524656566,44217990394058842542234905365320632,44218069622222537542325996582736826,64551321932919595932099828454333,7883151592712914041070687168,139865723841,139865789378,139865985987,139866051524,2836760639152245844196677129530331121488838,42269789607494636109080268566762440,138791064521,138791326666,138790015947,138790278092,138792113101,343623854507069263137482427995545342927,343625801717446971383782336996761867217,145237447634,145238889427,43893293574614250444038526504080341,150606681046,150605370327,5556109451831402637018309694425,45515886342906384077954306606961627,45516064608692549449367529447625693,144159577054,356910374003030539140900587506875372512,43567685481380364176538565123380194,147386373091,147387093988,5437267208060006130627993768934,148459918311,5476881289317138299424765744105,44867027501375695995801217406473195,45029286778204909359192795416761325,140939924462,142014452719,4482841781572202090898263411151802995696,125539552712201343986,126332283006326477811,69235813992955435547764557419510,558093268712135992523297119877665784,127989809983096886265,8615846824533484254498001914,118693294010553799675,119053577582696928253,123125280256248845311]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 510404233067320032136333392364883350260376188176401664378772817665066876906807126885772344336244045626019441775608205293562568976263249439561292216881378024960411024735787035912330517370542038653386839715712272276651690296701283313818755982926830035961878373664658251141811023399871888227498208750393405105727937147684417380162346685854566298281751207887034074711165706119142587471198405945361485887924847278964500905420504319102030280910295368300552896788853105360269682534243745515640581402732613872990274318084891559850979338763234942081860685596890512313588505762863353299124661109129013589971762512455316167266585690297992254656534810617491060130792269560857349123220355990384916098432327056907463890607605600392800007255809714523098206623930205633444267826522529859026495711506917392680019732948308230146940609058450891393661267167680295131054079312104985259442795347447039678133171001974510400131323089288964772247024391996580209470981111112084382419129347641733524309301005925475166867311711531810003481198101190411410142627888414270977276507559536182247481199651116726424892635014335193488878492480246814000283439443021202498133108815533142409976600518545024220540723648627798152260872258733858265149996119876853321523296998113697368808877013269407571692863681025746796082634413801577068707973893324869383456006004452297045803159274210568736081948818482044919204897265698515227316599619616673455932525536654406605453457472106932711679792185324602713865547123914498829024093236463052691449588177738381099163122048130211838804737937413247487888479750416707455774977666258981412871829063937808375082018496093650098120936019742615764802737484638036502434074210076786434239564948532913820366861341063597536389624901561950607554211779850614661846768135003149857461794622512744455075939178265270069396842315060408496107559599820930439038155841984833332409067087916900307440562128648886222977891536204097498007824475379753283019844298996013544238741952716466243049234602648916199775296447319384611631402033829590989928483290098071798054187671301151890893053716781380048524818378035979354323764864001730716306085024036738378051245005139393282765910291098330475916534621958838328677447577901474261782049755691482961356248783032197318891387616599971287517761612194400552077599349187042808064223245074609542162728008955117132429117020179702636600879234577980230598293104610330880995040945255754244147516424380194753588961709483212553903523219337159425796740598749114220908664322441012239328076569060185377765690418276918035139084840018649406237261445565931917855550701602724566735978356595015258072202191389877053112866962463814109736264761534906416708823607199643254096728431337429915394221079261191377353213373844841250884312260844629072422884974750321572280991036799925044101774411567389193907632616354784101341885264331072531337680118776580259835821759821348384797132477461429637992048245425681604498956621903390887895344419468157573933733700634881646132976525090877383051930738345267840852931665852808191779028924906908840155602297914632966929085092249537858718195667694936051255969458164408110096014776830297785483134938705849423210202641285083909710492466200790260930408098392280644333773494801823086073910412014457444131544865734129292651366743566853674200891162307620671197057417287993651439220235725821398628310869105609204195060407202687984331453438911143019252186768280107284946310294911214112309112141990518019004562347546204558181042475529648586402644039394095807145246057771398105075730812723820165891780998086402372434163655022909749540990094477277859458998198640827288947725817329215711862620591546400203399670956679833953807311970148740290028175846682835746371274018106)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1363491687994655660569714736219258503382717454532015538856629250,554523564621892117937061686239761414,554523564621893003380777224298435592,92715605476679731601925156202391706787764276309822665867161761994609676,124710789224084608015,125539504332078912529,4586521565243464228630873813984763253780,125539552713275216918,4601143073207005451210001295472451392537,4586521565253371375722615702271308928028,127125013299914675233,127989761602974454818,119053577583770801190,120710959421247788071,35977481770104450542845645762856848493483048,7991968198422224904444122154,120674974607915553836,120711007802981028910,4453598765664926688139461968050586981424,298786750894781312776087301023970678516867601460,3049092192575986951805936803254530428998710,2967424424514961720574726897470906058249273,2989202495997901782236382872346539223782460,3010980567480841843898038847222172389315647,3021869603222311874728866834659988972082242,27422946894268903300566948704785476,304413576891686011279253352534727824455,3961699507091521096030601090121,297767842154864438560189097180766671947,34238985495088146722386423364817997,22554891218279445370613413905011791,38620203875945421084130078857466961,26773998937976510772478590708946002,21905774882800077508576728058008660,1393964742615279677956582763721224544425046,3005544026357473576047363135114132470994008,3049100169323353699370675084865398802060378,2983765954874533514385707160238499305460828,38803229741518084215638617454737763683701854,2967432401262328468139465179081774431310945,2836744687442572381413774947629590805648484,356911753345538916631358250414921552999,3010985219048204716938492022647257755358314,90989004122527890414204376580424069034048866063468,2447661063330048512720323292452462393123468067574898,4331965722258202627208587964369940354173,69909253375505328485190044750977,8533844406189608695457748099,69691375927705657841269740213381,1807661689774316348168214275873845123880072,1051738321682768973370512,8478009210553279853588747413,567164715056655078543100153860986008,64551342483182735785312273929369,4601143073207005451210001302069521159322,4601143073197098295116248308012542858395,69909257002875334939249959605405,8615847119681389467405227166,317876188716927786579346616863273541070505809055,68344497162750221343874805240994,29856974733472189069246165476152484,169678379259856194239903422835857777764082441056252822918312,565232676908339335781865885956936900,20179921723885797126268245183010211587017325140510872777,547040583436076360967137283765540045,118693197253530555598,1051739150345117590459600,8534839054684247048303482068,70580908382810644895949970019544,40242687687381390667784776989447387,559878120758468183801602772959040737,1393962083591657975272665940582864705295587,366887455121130308600791643515655132389,298786750894781799593531869921193022049281184998,559878120776602071095822210579633383,2439314167962716772951626198374783740024040,8425041082045989695397926121,8424816769656296485252338922,8478009210553350222332925165,311059879060554316209290791732513969392,112692685562221422453917425194896618833640752834509375247127797,20712692780744164335923763604808831992032821142488192246,6323358693356630584637124378860125372249904908293996699620061591579697648604409,4601143073197098299838614790882188072187,529029348126754341461529853155185916,4333299087964585534618404165182371763454,2504638410930206119524807686988434405168387,1041729107541934894617860,4736716620163874957330856627724289185030,1048517509358860717888775,69909257002875335211928843457801,294817087559744044178730406011473576973830296854,576495772315336434556851234006439191,8507248038050211569595913498,11010154433193766429358441881198990657906973064599984313634,8507248038050141200851735844,38803245693227757678420338630653635521320230,1051739150345126180394280,432660397084539586034087986762155703778878277671643245387087376321256525062039901672759,69909253375505382526183864833338,567244099596145945448374876422083901,567245862637950685594807562069448013,2504629105766209310339425597183171434550607,37403100767231881279788628933219664,161562561265188049732697185686776405361685330871850929067345,10730385641539330754167470590359866780734294967246116239726948226386,1834172781907,38067225435891838160488710591369944214869337,420225425039071097194449215748800419168816684100778596109282926796111161665117348795743,27585225986601521151303505958016352,329669314529093158654852810641228862819,4677450348870318467740678905837886707053,2529427459355003072871142133728968144494813825045873,69909260629505039838295317288308,8533844848983537250785596790,11391564115812518168565043403179246933326270653725131322679082718584,38437452651101819090262131823987856773027213,2513356829290989868339466459415413776418571836986769,4692071856823952525224060317288225379738,1022704964333908863510545385253615923808880807600547045771233559098761748216706524475698550173,297767842154857184562441458645072876958,20721819497376135952744834827824001739284723827071882661,10750195229504924530900638385899874640948467114,10125714474249002219938788087476767967359899051,38803245692984348953718776250015560152552879,35498386128605884699597656324034126441190845,578212478032840907416926284342531518,35498386128605884699597656324034126441190847,38803245692984348953718776664379711219471808,4736724327756878534389210805982197093828,118693197253530555845,22068054025910384210657657361929670,2529505155020585054420346851076971222657272957539796,2967432401262328474184832146917868686906838,174235018363332182238072549300831051232833347008749093524961,4722649634814009722272059883208819381732,427256007973915327916661479025711838955386001369313053282274656375870790560224684447216,314495450295464805356949021118086300111698727518577747118114466558303699471770957512621298221733475886214758512311037413830137042809492990,37484418596715551046588198447158783]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 142524307057216819221680976397629699642488782077343915043916797128264979287620322421671347511053844476591522421979096828013710155230774182864488587371069813858776863031622924807628043885335370735629756765907279476761696497397128472593572328302038255860764468623997836737657690855009543154716722443154878513607307778957742809522388810687669248332437210888301985902673179401062964846273247790859216068570432856221752487700496618450248905243183763579644440234106536625875872097506530029931326502481516515511279643879671769746355104066014071146720412366407261114388492068426651117927452683594518439091424214917325611100757794358534081010643095630115117213340781204742014888866450932284822751152631360451269682593241128206220017731260636926480215984479815392317478162830360604833615633729390890150338792543034757628657298844328114925565362111158911376673132210226717143744522056164510457424324882597036495130673190423449880939779246448224579619004308246369586382694960879486794172687717066296908703206037124994493922183205120065010584635954734221297256370985148538570382816389897233599430796205587679467358869344836156872408742905036435384642590468453084199232617246586019098025779288133040906415600603822620232619770808644665591473361895114533476256314590081922940315333153396966826156784931687719568224044861673596024030964000953573837235276626645548961178760354917074247594651379340297976421853860139422301115761741008778536577991944867656193639896220592527276837785288640154536883777304645679752084390992612979649087398046512586919767141889400820316480445612817994630315422533427771076913239420117309036071512789553576703831276609313404064145910702462390387107779033789097259272065602069227166902021958913471564763000305038817909167454245164027003458520058867419183124912651716050230537520037521442496012628831689825848904018567306097091165124206127127520727145955044924438606237744865982724711643465200752539508242926624848365373000508787493560026030771616229721579661747793432529609154690369847885468293570759662258009743793645311904419166464994582041198081541431082699609769951088788671191908362152505744056474539666767933068941842828855852440647624815521002692405938646818604522759121800720975813489339244388504060934875540275014272493325381991582184387240876997873828280453894948885361253771175781483732439817171477915215526944421291486696107335360015380211779639551878027178745819073781391670744413903958096511566160299859023425553781397342835534194351538883591962971413193375910860122777257279963180290973669741938512694658448649678669273451709911146897535077663536198725637431042706858506601996632415200784132264682543768192948305635075049031720928377772652867571182016945927940775433692591904904974471089513288539068808897485329869108493856755065710096308812067910092281540653242554142052262973825497645115611591547100750797064637508590810224794834407687722533292627703192104719194790066702266261790420638612528531810296585913922118345016778571279129758920092020849633129596310188697737463192243698502077196826177166976773628915387363779041341538614572450890173420272753488626090959927922349010419097656954879574022455136889874614222375476913237127626720678362284177001625524064576088926167548891277401177438362750643465157741070406588916545244681125435939620049481558066409180754267129028027035443870858990122275771675127481359239659763813514)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [570911811031785120832488057880516265,570911811031784087796805531636143835,69691377136631531492494957647620,29856964820279730161315023364265734,343615903852027070285589522295644034826,2603980011265027247874289103612081790124677924919054,297762730888598233683335595109912680212,11419114134967865321017102849302295969125111679,111085747517962432178375463102555456231118549840726582411827141,38803182552382542878616891758654970504026054,169926009045180371844483056894701371810401221491980688714785562810095497083101011499036753028331045397657034531444986010826545095,169926009045180371844483056894701371810401221492054798366658229813209423322416338892276348880997246989140096527969802977250744279,528804409455347000355622547974363096,7880733741073656191928866777,22068222385755726752126079846455258,91502378253558674007511026851536985221540455978589593969249418379106270,3021869602897763608088399082635996689438688,70580908382810644902549455968231,32453885830527166342785341260568552,9144400007775491243421273071796042681582360558,91513153019007539787221740366607942450246671254286475239800336409532403,8609122225337674333951574607970674652257196021,1855890617887826844195726846368094467256891635558220048252376997375715702869511041907284744375376123902,578199039156478248738738522048010239]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3614582140758406953658877513250396151497805332262475284259466892483272811710676647683754489374507108252645166045205675639998757056040990038136904608885840214927694687653469062840803785412672865391395830855101013065167883126940139219528383416099751501588305443788224741645685729642507174255658382790203799810092669288140065208817308134698745000154754849183545607155883173790775938724162589706770344263093205959701346022499504622735105599086331491060988689279811108671164214181422814758669141055507598118665977157140297295156518258624727466480464346943759387717468684564131376721667780593008345639709162746493993413864725626153508502595441819248524293700456941213497526597989432620415530850451530130493846728507664004837660459953280422034494003476417955794739611419213265041507054498509213157196699507195296590712077759894859381550504796211259864127066111593497012907878578001895747622648534408817568080580953935169283573382245492286431582472812889373033962710720406833257077656576691184659222903025364708398065393042864950265306272574195337963625259190335446751565003634348165096639621459459244810310744107605325851386207326642374752922350300656530073399444771906550451229576382339360987319492089082134502256484914162987895456995228578215852578468505920855783195808842372552065348537455593404116517044076017353228357641363001384950154650230360228622552863160611732335300635882525060262675765008500020636195108644476833306033306192308505142086462276394860674907957123714384700967514519456044214307873287497515008777912757343984028693455774539685743954233945577500003184303571824102086449210250137609985226279424413494226533617253449049479646621971165344760801163755314813695788589423359446516876478996739697969956441133438675786433287680439797566768610044281242337920778918170014458992628361995201752949506995089572554224388605418273912746132023381687240762525159967518922914079638455883055444036687354974620969836365155666770634904643495438200375780061030099438581170271907628112294009422687463138205645201995925548961254757404515771949532444909858849579291860171447791191698064455294294801461350599630708267504843195838174886824434943472353803645471004855356674826893298296936622885773928781611306010421069951811590335779893984279510181523970796863761802155442736351552943849062636783204405411613395760717346773573170743643107178194635975738912343141858981547853604812284815151889652132147553991619739139999363820443542423401434481808904048256430060037418599543112612868695994047355098571354857050103483101203760066968424148840370299755698522576118487914098694123770267949098630829339008115739151063463262224817078655871564107276268193047772044774383275734978712641210526195280637946922395204723288459920678700309657582959247568363593177748046045102863135112733496960895322077180908688954074078929201703324058324428388197253564559871567661972603898704187675605950785353537921518320191947668)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [8615833542823565050775148554,36961719940942299986872142300798732835330059,1354812982023880568596364531583274383218073570003400152699312166,21128776455212704678148909593861314314544682372128348207,22068222385755726698082884318009392,20876034817990337128806227763382298448337410177,2183418504076092326793550591703039799826565,1860304876242477933442474120970384705082980071804731204418248390988079830870169752,29856974723800044570495403303639193,29856974723800339592255804840253595,528804429267223776993679060678842524,108521983175888527780799955681024163878832344406180,22068044119972070678404813124147384,36961719940942537676195388372331602817161408,2967430406040942752696154964602677319801025,99837181208149500249581728456167318013463128884247032564717763,90989004122527889765097938574527782651182913263812,297767761025215142292821146044284803269,578199712603116866558250497722915035,4391782523769341850012572202954376976615,4736724327786591513478630894235364530429,571981209090614409690728939026381918248910802302326701356949486929462962857066321916523486372282390478382376803303133854931238,8615837084598515163938789671,554506273035526762797588609878530345,367550121552175152984178522314863155499,6277859095411165738428906736566172373154893040637814348079,581401256645875452225793728611299438673861551479230486583436051361334361086051094487686804281087945035126101000963810119489844,20742921026022994609904330198154073988744378860585145025969573162485060082479107940788780667937173629987684481820169236224313,559878120757253355600389289494288703,4601143073355558255924246935057416067424,297767842768886324823196555219233151332,244591987919657471765626490882205587814,334986226591504511008185324701949401454,1048517509090578806643055,29856974723800339790471362243762545,3367343201196612512266693286278,38803182552382542878616891704591982960974215,2931567749430542671314674817416,11107018054345552216776988637405097132108650889,317876058045839215854260861830085731347832412556,4736724327756878534389499069343697639828,40242836246231619887547615265855893,24309140885626566414948164072607541318466509206,572760915008339202055508137424525797,572763808951891156921604470799702504,95651750322326336023080655131664565035745298109306927535302340705437374566206122975132472527145736778759741032861557738973179200843473328621,2652200481242212637051197067108464286575444677101650735031303780222503209920953799905314667939446174201520971239171100146489677535398775069168,4777731363459225825659027902406480248176910533570877878312776864513592189487922390609288943581560468370099358421495155162236426737,38644596311984993330823094659670615805656375341781053433333238865567959578744393809119279842382100827787869225684080993111760389118450,24759336080185207826942490858626708167330840390877410712034803059129611908303872628088911492009573735988969831157761737081300585025739251,25168182862601486702876485500563710717904763656264027120943141296168721507867658959959893958036065741616898749561286462168913798441834996,24577626399111306104305159906654707033742430050705581196964430509334452086275523147257363729331132844598779200756195192597916934618585589,25077328022064535841557820024577710151110558486178112363407955021271141596853484219544120076696845295921803434360503189927221973238258166,588838136294765748964002775826668092500576633621656756635572901004425837446683117754934930620390547717226569125133346379241975,4762839094574145278049285180990431113660382702604857724498253987756369840485334546979222570850615757100586275057635275688623839736,313496019307292214497347170095326053344287625458851159894812633922649588455190295718794025718244981723609624336198604784903102315483994617,4671454717317447738314589452601314566188259343673641757435430122597034370398659628439225571283236678497261617613061440271152159229,65777072589722070149934592365318576979193546078183958670309000959692173642606472496258211394911631047105142853648162855422,319665597566037973105194245404673735024615941801057633229276885545952476368906601107576028781831166164112253602021548462261713860737210879]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 170605359865264024735704083992666893953791122248886815513431544940798847058252347892777474592454365648250644975106286329478392261415956856254984824440385933234989710178877232524920488372682561234187051380205068356822576936035722158985482498488851947216050504968902782335712879892573680069520065980172762347782781005460055699520032066341594689299159127677450379337066979303561797014376372802135863532283691940913922328018654867048423240678525239718807058031629698538306192850721624886765227100402648522235773527291521077631264423959818535595680969168750393600360013654458417726340747673933570676937717488721892202545905512549810147302760422231117893527604269069671187369972914856719690829210321080328544137836885524050185493543756314923641731010127390790707766955465251173378688042066654847885579875368460897054976752079715513678924831673735340680064480863053161421854378275721665995590060996649440324487960644640389917075590022085702240246515074528544776518404674975092287392528087119020868395675479315448308474868420839911017626913747264056636426103824876460081464311414757176063122525687336437420656729462969795624667914096184519781801673232644948878859974701739891993816901774690237115559465616577759098178308569595992332106424324734862838186452458805001316346133459087067989644484134212167160668462846290930408309449131711494965318099331000450983567516784964865929796957592648023500965858155207754508530146028543320275789815272043668990034285692420452841907879960086633866079111937541635445602888271960023654586038375395098635368561602405842948390105778547388676166342860949800432451157998051196128537327235020157405630766289457926631951627900825820248122257390571928533958823191912897337412547409153837539646617996879644284259173893552285308227808285196756172046890932596217963200197291556205752773572466081437524475691232783834140768553513761765261100233654545166895415654976253038014368407155900745281536069098874701084716297193680427935709835855942604130339739702204885937419929982221035326779349569007339796501380887845965038955412877855935502122065979852740776787711325675489977308121239381082086076575671682677029317755459242296850633128796597590948661975296129526182015592910253039806112035480037242821646582428903952751087102435544045370920643620815802148616733080808016153907363505985492679044574069468541872825537694277834304809471887437678594123982038301599385304054915612307091030005651705401950336371436616405925940676521885816814411037683531155966821496336269216124568074751937281996823476653706131068250228252866460871685438931374838895813426216158146162888884028121759602728771336395695305618181090275392665311373591001948368920684876083272588581116747251390571017568332332954327459468543477068020485980038038993825326335704998964511691923957377466591243381235867407499292457398915001621186063317231800798485499770618177949575081544938422868029235497415852362769637239027695311526572543406687294144293691822232534067852153361838501724854595663833749202395337360224197929083006763311687187706342177169040432830685539264661139126457103849443841962179577441357408041425774757870960982575011910572449925298975228579818)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [38803229741923663077021279180273104057440808,570911811031785120832593610996783659,29856974723800044570451415052884543,313496024868200792915924824254669930965242855861763897739620536447035094548161474409830010871894208994067075446839559000096700577066621524,536331471165348278983293135086525014,1038482426398829167843927,536106215561946001923035926271990361,362235157135993127840170233060392802906,36347989610424589054654002088647259,69691383182590831029883487754844,2693853041988778158984962546269,29856964820279730161315023095765599,1393934830928694497194470436540588578839136,32453885830527166577005508574845537,1050918240397635589228058185174552110176866,40891873363220322565869724802783843,160191122384615196248673521439095396964,4580747261503924986560803455134946059608883427278473658412160793288688423897513228030862662134202634526772138147568446448477510246,126764632968600558183,69017936546041208619382311557736,2923821084786264716932543426334345320831599,578212478047349197843922551044610672,4912455596463262281318677256818,29856964820279730287415812662139508,165362955627686440689969849265161775354627511025486430050936,4331965722258202630602662773142931479161,176312422495169856369604751423972387050531601456105698082946339157047630026516558017781792814637007296543963323215864789991709466938197321661687110267,4912451969686253803995791792766,8533844848983805534306933376,21038361724507011952572152182668099577496545134183595595880979749567475211901380679319557461827873849142967305717353625947603643000927293135755907,39516259762444720832019581232900801149384563521643488612544207095120060838117040670685540230043545116691889139953248885132636916390534,39143768241303865569513528325588553322543479894012073399099679100076336438501350032433123372477342690077209127771198026241192908397196,4823762012607420020997308762387014121362784652516343815401331448979074917354161858788051753679365141346739389802435905791679634065,4823762012526721015513110739572065013764723782628612150358613258954733419831836773141352544373822457356342367233428772232380914326,323717188881915690887317239563909267350405122493699915640828084883133246492953663285330268885075183650924658100500955668677222027046787741,11403613522520160555171754411892140904243785507213293273535059496154666309947791853405351670290207046598465927453673189127781853650066081,38645640123739208926596236701998438466845372531638635058016852845757883189620611766679433402523749268794530004433581635236754989619880,323717205519965445807765850229479296471056817643687672968116674626937490120219941444889006203339050112954759746115614260544099871174531754,319628721047598008170884612199020476392644734348342394844272687491308712637283301229148769513798210407510461117400673034176809866308459179,36722161153980922201277072979485267897457324,21038361724870503410903034025483997555152405256729822372021287307765332379259324784162946224388059983869775837709947007788691073739183538273622703,4333296491816156267204589899934207154871,4474470615513454299804501921452477320656032002625287492239986002989093735275490166477496857121004342894961893410400050878695447226,39027224729773675872055296076198427901798342261696865149479035091856299174537647926055895196667838822517273003676517414967662046452412,169926091707460606926904984264846299156015307896608844286180242931154280479224083512897876453971460617660563382727807620335377085,94163184648241646610085104083551944425928340512296994395458533265358572642778851636389688402310020047473511782040836074113044219495318657733,583219160578518777546268054492978545920033024117538803504977644591734721079004316475839255370322418427854697893233840628013766,69691375927707477293315879181003,1392044698161444143584141109761762423013045712598000710634540378916839698401279096338793609625058285238790561060906463064916125391567,4824311515542867532525619328840311310539830256054664486216688282842062976951917518970321516874895989257277564462175654706566765264,177966327315993369410035935498297030711803956992454946869240292106985099016411679432993774075164979548383304504926780508862966478696735915406738430674,323717222155305862900652805323888977039123097242269777248919392502501947858203315538639930897642887259219330910594942446028812516398832343,4824302178127308370264159133036585347648892679838517615744465887177829725970116306072561736077298528278879092236305801251630717665,35498353562520027586880086553607694312381154,11280538137644085665926741493128881300747168591691749169914,11419370053895838861995490939502920824040463169,2967427747260402916223941404964564476468035,4823762012526721015513110739572065013764723782628612150358613205028253447354395115041660310463316227219640327356142365042364488528,90989004122527889765137558700414012893125558770513,323717222155306524097842082574347844960316185716647342418824105173115694025884719310976185500390156924966989177852508831331330960050461525,245251327817541055082158119736274230104,329669233399483757972621903179025914715,2967430405716394486055687212578685037157213,24309140885626566414948165253199162035877813086,30506011840789780536677429768100703,39516258407775837313780951474737814425467576940624811578829454384435325153373596696694957766655061479426072628742772869145059179731811,177965412741221769524149234986568174952834306778273804988947663059009770697557235123948092542942222108169020946637583589773251117962454675571244899188,4595499056217553402035344717419139213174704843432042640293559047198341170221158409294993581384279068211232334959333275905837603701,1392042666323261786519989662338781615999332442817265692427077301888487062987758413047453229147861519113368620144572152311211463121782,24759336080185207826942490106946273131088678933654211070282534481813156760234274428691711016101812033534021913287201876903841583188777847,25122755442333011272217152010890275398265499613997870100423279581403476404290973390354806541458693816314403174090334965870608884003085176,38640094783359383343691706975202279337389343097745276400420089615688295345966836994571759729641161473804302535203194661064614860659577,25168182862601486702876484748883275681662602199040827479190872718852266359798060760562693482128304039161950831690726601991454796604873594,4626639419739355642786172591834638958547901502832441035690400997997332603828927327862780769520462736134547814184196051245476191099,169926009045180371844226167129018482972688360186702982645965095851459235998153396084175525029092142162624574796977339530330872700,4716808445224209114191482458054826921688806532162455163328111307143220802923800477253600152633084664760085155487674242837690555261,24577626399111306104305159154974271997500268593482381555212161932017996938205924947860163253423371142143831282885635332420457932781624190,25486174804480814717491813914834277665442320294341529130564024680993796048347672352017902066815575599094784434893468054837376184817392511,1392034543267517291945205631097620882686077402289019652392388550105500781559117699442399971490324252495107847815567190796545168612224,39516258406618898559083403288680212219383334856385092510684825557650519962889093855452767703098066741579103438553824087303817682590593,37646176638160300237410910730571893109570657735629140706431361033048543041443396297677942346270526590784168056249930197856710287268738,310488127422570156365289496568174373327751966159795122000449205550388515085974742267635210921195369583055125389974228572857530274170379139,169927331187402088643028019106048860601714986155389402313466401647645419990082651596671298683741035083819652616250354539132197764,23238612482852622938003934053403255117115988870,30506001939687760614737651921853320,4823762012526721015513110764211444929075463295998282265962927635420511869421888734237680923738168364582108956051746899692890463118,297767842768954025997260547760104414095,40242836246231619887554211526122385,297767842154857184562405401256725060498,196734181878692968323995854476166863763,1457899354204980613429174615154427165762178166122036884167606718188258274066940520389067638926900262243630008600241627845133808886565695810094345236880287,356910374003030539140900587504727661472,97837969487029872109255052880650791665039470894053180662587672456315360570667507936547289852350181786741711727165017734714318868103956782238994588178382860688365,546373802241240610722805842895289012341380382247226798834398108655,1984389773029348238395748056333534315408449968918905107276426085323492441338950512171675359051272817457915690974834079516645169566116878427966603604316954370142428604924524325589336263825136639]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 4075796282201323245701631198753586542346432410411474311310485405577631688730559121244855869888894333295273435544283667513961474007096530356771707706939043727146689650399212498546985299037455748612147992654289216202785868383685662729452739476743251163291506092233385087570708140620072558586613366646799522768975327848853363756285560973356275944565298773183690591631655392762391434667796359615404394970554232179402540831449419839717170656079645596221579493172920096469618289363420618042249950522855265599812879423428745399849580951411249915225496845021668280847758731169857078032402460900962700304654454714278875934433940109743556628776124541755586155407003583222987732148078161836732082854350945359593540788786434953667223015426267045026079929365366235970362160684211612492883800226682685040981052462623006270033064822796899304232723958799655992357716522431986546884329504001631168501767177855221264107753767780151912770959231564897553869515932720124277819165958948852931466474861303008591866045832400317081108581168142143413324308121494140269483855260708212862402877332027264950774849523315766168656686497111817144549590832057888928770226658235110121492960386821541563450748418228652618604871052570493597849711736000309233083885086386979047339055474622336146079151969325425574217124862700821832107346887083596339259541179142951185010505888549418362647372880282413213513748343392164474578749350847167067687925666920246425713795606945379281293736941853348178616729409189237784637858393051112332069386411898132154762481058693683703792647736950373810073428908699327083382511538407230435887782755007342865387685522574811920033473856259014309318924809381619484951111922263077500226767089160403029625371684560705706360761235513132360600657591715395494317172464890703454222744240213012961553985264150818797362151281963277150090650969555199777702824626414675847230145464416069954850041567674636239594014914622077603127019385144548424682539776455628754473449583982048957533558517112724340088650936872888461937932624379313057875231520847206698153316385387056316203793597202798726694904109909769558806246738364076832597134646786921497578240722824286417796152541565729949726363176814325519984127834668117411650902940900638375104124570290595541776327870907039039787856029120067008292596970806470658699238572092102002880812609966964481283476038124572949729706423951056419346995768600018414369440890965977435670740248789214378997039517878374352600555746934547003684761494818379792430344457972557321243338376712900923586569489305938596367608364533582059288598960475229760915159514278605867532872941949543963498473042725059786583276976051654206907120461337611577186381479620683516216206442257765335555013620528180981851557609667903693157057216643222887505027064996506144665187557685025593734987156186442484007156292688615989433362741482744721641162096748729320681517975764199532556831455898988259352015724572379473425592034373448365638980833287911308656044841899461356065651823372782883661365691967301163810396257079774029424890375829441636593700606464589409873932374192666918231890531956835152757442569448299426889888351429174440215731347081001942544500461231935648615950623652568387762)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4823762012526721015513110739572065013764723782628612150358613205028251438632781973236843261802163793786048393526229397634369559962,20562100337190252786401613361456414061275123746498873842607239333553348576023193210274971696912434496014426978016873531781353336776688962203917726,38268557046082526595760913690825342066953951296534098802967019792443394360135470957563280629733387879721961868657732473847044167015848,38268557044347194152508199474527106121128860529644916979347245351885936090720883161084403159223206770339252112934366582439532323511730,313496035959558473909415984181054232706708736009022262745408218700959601846482100147631955757628863816615780266784964563304383875869941179,4671454717478842052489003368843011147911414334634176728504061601323809927945210962897954446926231157007858681784242498162527411645,40242836246231324685605844165336510,329669314529127011824483075406943395263,38268557045999834074483820971906894391210788129215928686757948400326722562091350041047977616933394329215971000852536379331061452217797,8533845291507377377189436871,28272963882778205114637059206242097507114417593229452390200580731978227150,1393932837086700819820661080829998158323151,297767842154857184562405385863562272208,24309140885626566414948165253271219629915741649,32453885830529675334199533073866194,39516260439448906958955792264340734432502052935020467891615805008171062235586502101879263301292448511524938706899686963493002341883347,583219160560048635872911495708389538662035193816460366271653386244592775216969621777863093497881970033282104027599683218152917,169926009045180371844226167127651384516029037452906408086380428774977502918851393558046992623829108105793846969559192776709610967,11403657894035491632389879755310199201527003298632898313480481049461223792225220837726526978734370924647122518041458169037061727186951679]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 25330690124684941612429839502163485019431990186947034533220780323774961271549895389295130867142679744369303152991261773817643178605499896508800330827105624705660552086393167291935246902839727434570594902120733778333612000283467523016712119724629346597403570649758374990650149638525519367639283401004027715679220660196204717564036542861486909883672195708732227077581075194430627140819261151099654414095707822449508060747822187920701585067136059637089800775117892900490818203966587926603361584761983975675059462223476117035725377630876301442098820841512441748973428380365997111538465913885153327892571670985195776415178163732794540875905743663378795498440001797608936509922265964774492840913236060082072461978028080431497256832708263352142451698708832343182626019446830142086224147558851044529265515003254991812458296172299917987590597222009466684087327410934910651388666878551195434389730055625227208491368105276732518292301018832200140444318826478373632477158017233078769733638221093987521743618071963808263039629166971455148346561978053990034203035113729665977730014151833584275912666898797036488055782870537703597041296158941141430555629733714836782636420887438487108618844290391285804254234415743221403551611295965415559681344288665667360387112127402307014708881426536477596924615123618671968804596708783108571957860776419801483167716793831992345392880288415948594826301412951186938546374655571519780399161427012603393046915653015560945653669416556980432258770241538988312608830741784430609635265898180316182092927215322923933234180840798891472810472842754472828160396723487029692173850807288225328177139509061408835000315252538062420381587103455799851192338663208876731665412629888899923472445037086045643732211530484019640731765067412438412878190256955371775016389721558515905944968168445491972210168764798214303276668669235303430194035282079848589779079199231508251718695570635905349560898745538479280279304743352848053585447114179893585049321304148644778193494986601683244405708370296663355962561327294368370763631528629012374506731724809966916908075301348518829155939347105430078822348518861235834343899428127244463108261169525432707359479497525795393608585241184047498121362043753384630954617693860579225323511669196385150569364537084225571236817245461627811355453169469855501319904493535198186396975669376377285749366533402440569188167240701065980156937520498540201307014174756684661202913992159055910947169420831350419352607142144283009707055864097650377735604593457767382861476876367854767481626927019875009085194453322430846357283080385460659400594745291094067292138658409774165140111035466148285813466858094633693884462487303719544489951739231026931522198678714615849933372580781042850656993604240979273185153148382092116085520892634283752870206067667935111515898434511508296121059697761941883064134089180428)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [69691372300930018442830211555132,11403657885235266488209507666519075994312483537034664025083704902460817940678334852826121089602290375055599241526579670459945508302593853,4823762012526721015513110753012721218186442243211070863120706244812284383248641059737735418919209008681304229147359433334854885182,8589247504806682855256203071,39394261618982092936983565682037230040875815506040557327812737225236749940929613000346736424552809127335056019614109788948970619379520,11449101955737502284268086486402394545463688403913276376194343303429307219342456510683418027640144922416750255587720842212626749137723201,69691377136633296910143003402050,69691375925493147428529279967043,11676239052341430253276248219300260823664444665824469407293787543346730378012179528564556955794889261404071642969779509162545116421922628,94535371519136606808802220566094210864758563481405039177146010403281968591116459369713531152667794733042163682461300386816202380843799387973,38313243082525767351176026633343068502335302,11403657885235266488209507666519075994312483537034664025105936077864176902051302785075764263754512148434256367648821511352231359273869127,1392033866098117606148802748279013435258127392396749661396223177477113622995612574413131943282613679343571083389537843619969426890568,11539962343646340625542325519373244150166969648812042526838797822929962187211084173309145328045557149496781893176963366376011163955732297,6344161390467211943753382222868019408110404829508977303053760535749865600049712118919246377389391009352991748548169999241098709265342304077463265098,306399670689087879391411199166435424318634855997255326507438508029289218355350962559278867703808210205801067481992818128321146742353534795,11676239053018351565317462784627022099090002210608755802649211511894210759183516352867157728823708235658855693801912245469207805997195084,38313243082525767351178093281168873294503757,4823762178032802835939890287219336077805732851763121168523462780166020841889969720661071901401361967465244143833003999218737717070,1408686809526929360759291359276983303796627573391870247977166860118890425046847638713164218204801039703498897025624719378354744172367,95651750316780996634839025412507736667459130702434053384550707557810734329547622942727364524628760602857007529009946643562072710116886552400,20742921026022994609890889542116514034751997093103391436275036114679346915457715674265185143619679597611378100973333607718746,570911791224741243513593725497483100,319628721042859228236671292419511103702155743672122931218080345148773207599860408728872827011656496010251406852085564221934816263181279071,11539962343644605323340114815197047224701973081226201071428953634290352173216424692883675298370781974890545720527899352868406155639103328,1392039281716701580447162918426548861588890892293787140362884578856383397752565213421198341073139489989268303067437548417994379599714,113146753037957345797464955305152013017955764231022828714355791918550854542462305881506874499664790514059303389114611296621066293708799972282064288456555,11403630158538325280060911882377234563475449172663910266940184373951794288227416893611182614381910364952217342174521376377316170178600813,20416450880907594657642878485481700697576513415863411350415493146211067953336473425423717724593494782670384951625244830948876369080582549421531079,51588732945946514355053174842030959777808434469393635388716196376147060663667554917285009497783922007778800004028849495241475652675986103245949493587743262396864657568669677,37137307810385381631281922610456208552603550642083212267351321283584277696573262060620734198415898871355997661592843811509487439814641,1411655968867190266422674837130043910808336190151433332080750727004335462965861615981392009801653223999153257712767327441351379059012131370197335467466751]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 19102603866599202759830055020254523678834629066751928279284702662890044625117173168423498384192663079407591518798445718503099399970392625330548446698041634454940675906094413918442331773635261473233427193536236150677372879701614965935108286269995584786469189745937455681167331093686656959020163108488063799225211564054514254831381258451966786499216222756997709111312431677513883556860126113585988553378406009422845490260252741270360224599371731607155508732980120231104000096156316854861658122995222688243914327673876571235440491440350875863521883630638663808501916083240652879666512315834758018932436544048199570685341061377218295213563606681057737649297076146903239672675059590597506092689982979421327134791191224087840611721189500656362551808926725753052710251727624781111096500658483161349250613797648483013917306121651033470799105770382311181821455010431276720501998242220291026151043109628481360339663121730247464611889064428070274125242772553863986153734100686924721035949138615972067149998335742560448834442049734175365634624940014990052167853971671449861398556984980495287886409344202250460796790752797738004002617263977536058695740625350765375496327842477462787053789494709233739305672403999736887359810677524292890274706332755453654499912146779434545152752705298082149076705972226866556913667623061630957082566432804217938713327748460108780597210407392276032312772266992807692721686780541793843004595271914190592169580529047043626364130000410673049449716920128750996596578594923881169951408005996075520527374922946830665530673999640325294721473192339887469812172411762991116357817144337070536704345253340499683165049350580210296131795413011467859570572528873812216537969521257346540553806487981992533819579494548030524309416590628684811544367077996327926439439200588245713306805808986506567406183372961037667048256022576800284591375843773230297265812519416063990256266815370049494473282347236031499044207049341337539109685475109887440754598892289708391304694240403726886556885948311586379446393334698259542152697213047392001958831654927666531784260307834328936778918593975406986318403347489018318752060881962568604128609241706245345417038128013085276780593144694977784205630079279077522676825102670822681385842374655080977994563291587519636162757521144566004747022128731371815494266303282822828772715159716166585499478690787274429525592616218313513410724779173560327836431597528044875233408223523876673712805592355097033797634317799017916586111978809014362707656849359245383232623143339569070128079505369255388138291660002405129447365046381255756056419106152866592528626806549386172357632202419672329133941026004099254499899712426930052066319999024679233022576223385460704394063130652071919511511027638850395486437691140670876887009908789859924301573016387072414979223087327848695762666069540216176866040478519905347479448849399384422653008639554979582824897166410053272375130338086518968859131656801528)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [36348613544293647046386061483712665,38268559077094540272145505881476346765955656251101350432789089196894482647073970571511274818545585701381112661967055356169963970863373,4671454717398146743798787475416263673786320213561373422478148366547851823053315724709928159594054739717854374551870524038379053326,38645640124400264895386485300950353774878143571467039740981133623290311059952915125781414136163557311837216205543287265099801937682714,38645640123739208926596236701998438466845372531638635058016852403897822478009906775366434729990289578702952343005533763150364138381605,316585083884871374382495998973980084714549870474244786840673853306309034005392464688685764078784594952303516125293899114716849615690375464,39017177861677151884359288625428601526142058553725943752207073051094338231286652601699669537179782603451095311030039273865859272122815,11403541431075779429563603035010827402897898494478002544960350978366047697798010374702507819461673259556355932116117777409531394513805764,4671454717327538348694848568667859633926862857622670529705474286118888481272907391295405158178400374589100605723545046679749239237,1392033866098117606147900761109720141955309874814209295036391466947283441697257438446136370775408739822364692506136511888069824192968,765278711016429855432581415426528854708548275951729044155239712364725238447322855537610165870699408164930292657715549538192972496937805668262345,93417811403372785086985036062808698084539584466763799335356410200771682108648961999503572790033893769892908484737345041261783865990553117130,765278711016429855432581415426528854708548275951729044155239712349900232411675823685716182214845605691570404843268143557963455628844679364190667,765278711016429855432581415426528854708548275951729023783885606133519756402581411482468674088887562016544947713889810485124088724685900266709452,765278711016429855432581415426528854708548275951729044155239105199168835096821046476128622536973840825264342580001771735507799982185794641174989,93417811403372785086985036062808698084539584466763799335356469493558377191873282688759128060275984426916523675471271018213888700800334668238,765278711016429855432581415426528854708548275951729040081167152530196662339019853499891308751615894586555120063398643213439935934250838239846863,11403541431075779429563603035010827402897898494478002544871422653831451825819956048385745279844074223500125279633498634054451507299983824,1392033866098117606147900761109720141955309874814209295043628472524615703911230616027886338983746096325346704330525963168275325100497,93417811403372785086985036062808698084539584466763799335356469491749015315660670182684740078429868074590817355450949875331447413067829322194,4564356874791836988100869725236542377681148655918766093123364063615162731997463590871005373977766691070883524858637431751963681235,39022723202800695716289149629993813158545499013718150795204318846253899557814480210514850655393720294458461410234038150868542423146964,765278711016429855432581415426528854708548275951729023779906109490204676690433926510225068488125601505613328912506074730150357442510191767691733,37148398487839722669003437483682074097045757129581309343405758363794747503975618329792202565739351240420267341776242452033637697298902,38141014238334974389964424030755605270056931077572893764921755081667226026419504470531594783722504113618742372279567436928552251007447,169926009045180371844226167127651384516029037452906408086380428774977502918851393558046992623829108105793846969559192776709611992,4565710882679911614793672985766220500963477185810647682130763845510083533659363365585091817778049837903072603558667685845610373593,38141014238334974397352300192579570122359251096349821353374206194879497277865013017021910322534702672514789246962141364916889625666010,39022723879969903745800058181362056824615332937940197906739892961434390685683659166859379854134854423870005597345281710323888082231771,11403541431075779429563603035010827402897898494478002666429047882156800909131440164935574063173115417704648171337813721872629739649343964,319674181751412210627940981891110903732088999944486398943286567550778926466867813995929229489393402614998029099444934422485551318197969373,4534716612285122396118583699604731857452573005181516231393153518984368486015394070898308591851823735713069393776229486321071137246,1392033866098117606147900761109720141955309874814209295028249835672784646706537600569557649000786517544415302944164526257163584250335,319674181751411549571972191642511951816780967173446570538603603269559641818072539590137993178047577425787589384160086831273526294839665120,37901382742012958540684752999044721939311584950669051754813570966398895681590245957815632241235728596633952772947438021996902053159393,93417811403372785086985036062808698084539584466763799335356410195343817443785032145719906377865727101714001144862309243639540670449022247394,11403541431075779429563603035010827402897898494478002848554249292086440896046771702074625652234989679579283485246310647584655522767413731,11676239042864283797054663368789703631642581992992992260038248345459642914239684456741433767509826981567892284980507013186028666706043364,765278711016429855432581415426528854708548275951729044155239712364720714766616399089379616648400108856784662949118809126572591115860254157545957,1392033866098117606147900761109720141955309874814209295043628472551629954840243369900397496300959828442537874831887774607543139148262,11403541431075779429563603035010827402897898494478002544997404446922069760173554541824671951019980713541381824042011826009506906829332967,319674181751412210769161468892970819737974055647824135708508315940173387985753943362474247780794847091535247651417653216576044738491294184,2568159390231886632518439507135489799971391530717419424860507184807292888787896161393476586444221914400795863601971937454756654468287680324073,93417811403372785086985036062808698084539584466763799335356410195343817443752119443250102518096368116399740632834192721795072737113360409066,4565696008920613834200196567671789763615081046705280985803329940912189859529060548579810751020814944309163532756397122820048527851,313496052594898891002302939275463913274775015607604367026210936576524207869108657241865369246980587118521107950506824318838482180996440563,38268557045421470626970665091873426758921180256705694120002738573158745564861065166326969283908198669282246583810141261822020808712692,2967419107278430314271948121839390065533429,21038363585986534302866061360919248622877345383540332054569563348834923562624719047249482153833353538166067534841987419303372057288380633489449464,2568159662857417131618240237780359423557370708639595988550579398632554119469385831961565514169414706202480634561265839495408637156143541625338,426710519143492793271433748087666656169751520208170234751236438281294823601081719282463313051994469083431641379766152452607218853872372362794066373650268499836928996838555623935]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 14944670831564656708906376808239848705013817987445082114840317133427091419274050637523866404652383359945839175097494001650373691243517926452647827999813225742837498521772842804072016998090032525095704645380731999952066558227267399109400353892479454602797509667418782766727537786531929248166260444144920590325024686982849762769903957784852587010108244327917648584255805577465416582239497631797392072753097628376567150278163771937247182286645471838370583205828707958654238854453002641276847498331495249597481943529380325394217240208002231676895064981453056755424604037401038413140332989343421638138580862621670864131244888144864204188694876031919185921609336439057027234754536118403943127424892975912723733103641543772149879496110388628579075280654310790711617406062855178374781861256757379862852528394543381920161530596624133923436865672907445432835170388626585826567231792289186210960560565458428853635135280652477806202741852704203287695739238231927659620346528467871255586097084853534063558330540832889259928236256198287191127796267292014793892153946561730458953664254377801348282653462468517727387721779535298222409643447704883540946327749433257133848844107675007233882469213519691896091359945913793674985406543985803666210135039053822029719361617770449691115426219371097519800532093157845790327343875714140199018776429500064687662506400335796517854663169719551128844718739368081821701731442909304965517813092265419975505021039600401730791285576014191220614089495074074520880556554885253493634296779650046029572422022892354057851912646900013458481227385585985201596307577076250246430053827696876811440504057111276758364722081311085221827835986005822445538825192725566349023753197599041093850427715171409024493637304852674873979921464233434496449538277988775316584713851229034363057598802408528138885993666888555817322958862992630351513643184492795281102791780330484841639890346237464876696575494607928418277780142688105383768285406246673109623410119882177882919741998871776154932133116601758669896928409640814655854354066096659524994560777681119614118939749656328255534876427757434997739686692555600601785840780629036718866318372783599890298256119373090263474305953177006633711459965531436187742994058794441951070281915803415977185978674197285863954065012877558501566252297999004644686904486814551066209196281800919260876466659939818443447765047224216678657077813529482764830584272473393887278206805197575775419403140520115625536237228160697301105264499645024247015387644500364794272577788329035534485865427963859585501110239502863547224148812809569260105095826953922183135507838887551844765598524237853728502255027076074291350365460155181844129428711913785832485940339862090875948983110329597456658057188178327232728216771845470386795707992237084878919773511624648259437124930320508471331340496529283749695577752657280015718056886543410469420592005997764812872856767728044357931359996073727372876358197985115719208265236087505361190608743645719385339939371293024699614028985809039668185781587554312957301935598902386983186185988690027134186152430402426546944339166750090029463866734324)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [557107449792833816214310841041095082588813208839371258109909758831253746463135323617768119685513216281802251152611260565136030,559173249695303343086035576378697492088276973473634636920174286316486264560748796573471835968137326546950973690189458559837045,170157817027185158669514292093503153077,169926009045180371844226167127651384516029038060012676225280761362190186444707195192604838542354548016031580681625849790902412240,20742921026022994609890889541949631898929325860950489268343505961111920641876518245136881768849298071697411465853299092202453,11676239042864283797054663368789703631642581992992992260038248344576098055507869283019287725597271169302089013485906812892072599105938392,20742921026022994609890889541949631898929325935060141140781342939720481743738671288159770329877264162113229937567643587421145,11403613522520160555171756215719650783418490881119590387282706791833211641972820077933779942639088809897140170644993667768689978918413298,20742921026022994609890889541949631898929325860950489268114339827802964041553082954837343663240519930911020458318935609156596,3528926716592051152246500410835228127884860139302424673643020006263495745617997226772522503892768889895382848996176441956011233644975658615585125526065230488575]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1750863630498188121198739647645791410934033282872663304439540434435256439579996817112416788376878434544624434653712231001545521404601925328413079928886016667317113241494410976117921728699817212207031112655426301710799379388624957813685182923204110482117185741948360867023426946623801624559415292369821770078024173491417094510948895950410099359559525253265533728922289281375529833747977732885846014748040097718810890899534567476835221033980957708862342988117206947250491333354053822129957530532013756643879887384832901097114264903669933401286341625238874874863194993597422501814051037825549356184847480394221914196320038291973521467804657364088621203214058106264110770324475186666066780842709583096426462142711562983218376875414352829889861400468310126735961809971705394758194339607473257509648650314184300716252899804628835653176460915342290289247129252626309960256918723739316908083832414721395439256941574727361393000230683180735987422278182472018803833141506888665912104595786159240906887950520795171750881121150691389316367526519696405386832223770832150818439467792337854072343303520440575733842241349250317635425040143642594081283659622632195196774160994927603693963906256252615454215402900993933706780406223073926241725227246121599780292311813963344809547239665273071027747217817537121976715801145287553028148620565673658633785707223295316086062886696366841568760992357302723833355293258083605826007774854897687742505739970922080422760525876606609878916600319782571764029584547684984949629417285173795680388539830491275323280217866656527731404165967118286052537314654358639764165217256820258221340848627470028077264814806974343735370343581075745481066237962704796698590450310718136908776681623615273985543732997316125476032592278636629103628286678212803235340615572372512696335497422515383145336889993541747999453050178282935499571805457082506163605763523391541740162050426718676244843340066882297512685172501337642329111237584733199359627759093212825844370380042266325837586300169248601208722742132655801891392747536623395156981474462260686121034651276466971559705215357643220593258742432173914467454934082152748661176516228835144049636742882225500976516456158062027821277600808712561742468083396651178382547771415825166635373444464086323465014165195684815367848185674542210535338574678846230434588653182451615177943641621374291322594171556461718851786544287850670888289730146473577112145188594653817222064951484476998227165773700824072261726364493842318821140988408531868451754899375586424485503161407744191420398127668349198374290502061079490107713454831221235131716504668221123747172095346740504455592302672990542830717800697091672332248784514501902265050841747116577734087196983222854386568516993743892788035695530776133607205060121365853796903480167570720436942414677173476161670027656440591173395727522408982308908623204568079576180116879418365783244700542079128718058355710178073766086132413975181342958498820180428518227772625735300431499064401182328788)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2532094851809447584215196477288773425162271223260557771986613748265898733936923589912587443159976494757218522825354224660]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 21 s10 9216 (Replay.Compact.unpack 21 9216 88792259859103230668889920256541830645111013275391262680642458102631184986455871616687827935715788014684625375889308)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503031305705747238933203410955316661035111934365161538226293498368229992 := by
  have h := step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))) 9236
  rw [show get s11 9236 = 3618503031305705747238933203410955316661035111934365161538226293498368229992 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503031305705747238933203410955316661035111934365161538226293498368229992)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b14 : f 14 = true)
    (b15 : f 15 = false)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b29 : f 29 = false)
    (b32 : f 32 = false)
    (b33 : f 33 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b67 : f 67 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b78 : f 78 = false)
    (b79 : f 79 = false)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b100 : f 100 = true)
    (b102 : f 102 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503031305705747238933203410955316661035111934365161538226293498368229992 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503031305705747238933203410955316661035111934365161538226293498368229992 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=29 ∨ z.val=30 ∨ z.val=41 ∨ z.val=45 ∨ z.val=53 ∨ z.val=58 ∨ z.val=64 ∨ z.val=66 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=134 ∨ z.val=153 ∨ z.val=155 ∨ z.val=156 ∨ z.val=158 ∨ z.val=173 ∨ z.val=181 ∨ z.val=201 ∨ z.val=205 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b14,b15,b20,b22,b26,b29,b32,b33,b49,b51,b61,b65,b67,b76,b77,b78,b79,b86,b90,b100,b102,b112,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have b14 : plus l z d 14 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => j15.mp (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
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
    exact Bool.eq_false_iff.mpr (fun a => j14.mp (eq.mp a))
  have b79 : plus l z d 79 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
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
  have b100 : plus l z d 100 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j17.mpr trivial)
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
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b14 b15 b20 b22 b26 b29 b32 b33 b49 b51 b61 b65 b67 b76 b77 b78 b79 b86 b90 b100 b102 b112 b113 b125
