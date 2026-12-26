import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4211067))) (.fork (leaf 49393565744) (.fork (leaf 39729766433) (leaf 138003676356763)))) (.fork (.fork (leaf 1223161534459014884902751813742) (.fork (leaf 51157071) (leaf 16084282273381965851))) (.fork (.fork (leaf 128108474212521) (leaf 56007327)) (.fork (leaf 44562194537) (leaf 68723570810925))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),⟨(monoC false 23 9 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 18 8 (by decide))⟩,⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 442166977231) (.fork (leaf 56628540203047) (leaf 57842559))) (.fork (.fork (leaf 130303738880045) (leaf 25841409253391)) (.fork (leaf 70927023824959) (leaf 55597677)))) (.fork (.fork (leaf 42548682827) (.fork (leaf 53418339) (leaf 397467017943))) (.fork (.fork (leaf 4309325) (leaf 1228109365533442170262822191216)) (.fork (leaf 470490374939) (leaf 97318524526761))))) :=
  ⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(monoC true 16 5 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),⟨(monoC true 4 4 (by decide)),(incC false 9 18 2 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 69826572574799) (leaf 16404059292234702979))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 54516201)) (.fork (leaf 132505178595529) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 49616787) (.fork (leaf 72018749857795) (leaf 138005018271867))) (.fork (.fork (leaf 130303738617901) (leaf 68727732019293)) (.fork (leaf 65426780774423) (leaf 125908377247941))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC false 15 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51004375112) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687))) (.fork (.fork (leaf 434381398715) (leaf 141303419363561)) (.fork (leaf 105014166282395) (leaf 57236277)))) (.fork (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 59930162339885) (leaf 1010224360840220446634527490072))) (.fork (.fork (leaf 56318661) (leaf 689)) (.fork (leaf 62127843434513) (leaf 124806583574659))))) :=
  ⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(monoC true 25 6 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 475457037097) (.fork (leaf 4260183) (leaf 415991325449))) (.fork (leaf 54225993848) (.fork (leaf 55794309) (leaf 43219853397)))) (.fork (.fork (leaf 440421933773) (.fork (leaf 4489677) (leaf 138005018599635))) (.fork (.fork (leaf 472101184289) (leaf 68725987057693)) (.fork (leaf 38118957065) (leaf 4538825))))) :=
  ⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(incC false 21 43 8 (by decide +kernel))⟩⟩,⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),⟨(monoC true 17 6 (by decide)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 6 13 3 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 46732801187861))) (.fork (.fork (leaf 125909316427875) (leaf 54860307)) (.fork (leaf 95119231787051) (leaf 836910939368709852820780105746)))) (.fork (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 139105066770555) (leaf 4407763))) (.fork (.fork (leaf 124807926014083) (leaf 57731273482311)) (.fork (leaf 50198970428) (leaf 452503003883))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (.fork (leaf 467537224469) (leaf 1163737994057491022557568614486))) (.fork (.fork (leaf 85218258280467) (leaf 67627146567755)) (.fork (leaf 460020114175) (leaf 673)))) (.fork (.fork (leaf 54139323) (.fork (leaf 1143928535577249675705230409806) (leaf 4424189))) (.fork (.fork (leaf 4538837) (leaf 53420589164)) (.fork (leaf 455724622579) (leaf 42817151055))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel))⟩,⟨(incC true 19 38 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 8 4 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 53 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 7 (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123710025097375) (.fork (leaf 53598585) (leaf 1138971334737397541162416439372))) (.fork (.fork (leaf 48682785) (leaf 4506097)) (.fork (leaf 470893077275) (leaf 132503030833321)))) (.fork (.fork (leaf 99509627953203) (.fork (leaf 107213323526147) (leaf 4292893))) (.fork (.fork (leaf 102815008776219) (leaf 4563499)) (.fork (leaf 54696447) (leaf 132505178579145))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 10 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 97318390046765) (.fork (leaf 1158785629363652716748094996564) (leaf 51809779796))) (.fork (leaf 4588005) (.fork (leaf 55450203) (leaf 42334217805837)))) (.fork (.fork (leaf 435992208065) (.fork (leaf 57285435) (leaf 4407727))) (.fork (.fork (leaf 851768032564776548909739212824) (leaf 62125695672337)) (.fork (leaf 4309357) (leaf 4456857))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56367819) (.fork (leaf 124801751244899) (leaf 54352341))) (.fork (.fork (leaf 62127843418129) (leaf 476933612333)) (.fork (leaf 48934106603593) (leaf 50976825)))) (.fork (.fork (leaf 15976165094388424707) (.fork (leaf 43756789853) (leaf 139104664330421))) (.fork (.fork (leaf 4571523) (leaf 112707257344075)) (.fork (leaf 48453926946) (leaf 129207851573347))))) :=
  ⟨⟨⟨(monoC true 20 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(monoC false 22 9 (by decide))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 450892194535) (.fork (leaf 49993665) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 58384741) (leaf 4571561)) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)))) (.fork (.fork (leaf 4292987) (.fork (leaf 49796268086) (leaf 55220799))) (.fork (.fork (leaf 134702591025205) (leaf 40132468775)) (.fork (leaf 138003407790235) (leaf 52617515))))) :=
  ⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),⟨(monoC false 17 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 18 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(endC h 20 false (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 112706183635021) (.fork (leaf 4407791) (leaf 57056031))) (.fork (.fork (leaf 15940131898786537499) (leaf 136905372803241)) (.fork (leaf 18143082831881) (leaf 136901614280873)))) (.fork (.fork (leaf 846815668756404478286534066198) (.fork (leaf 4440533) (leaf 69827243728991))) (.fork (.fork (leaf 55614063) (leaf 42682916941)) (.fork (leaf 53565813) (leaf 4424177))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(monoC true 24 6 (by decide))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bothC h 37 (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57465681) (.fork (leaf 132503030849709) (leaf 123709622493337))) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 1129066605497276867736515969096) (leaf 69826438291535)))) (.fork (.fork (leaf 16480603444543774819) (.fork (leaf 130307497500845) (leaf 56548065))) (.fork (.fork (leaf 7194383321030331514884) (leaf 4489697)) (.fork (leaf 54663675) (leaf 1252872095844639916863203786938))))) :=
  ⟨⟨⟨(monoC true 26 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 412769706753) (.fork (leaf 51407077454) (leaf 4473317))) (.fork (.fork (leaf 453979579121) (leaf 623)) (.fork (leaf 53205321) (leaf 141303419363505)))) (.fork (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 141304224751841) (leaf 123709622509781))) (.fork (.fork (leaf 4227437) (leaf 461496689413)) (.fork (leaf 42686259806) (leaf 44535388905489))))) :=
  ⟨⟨⟨(incC false 19 39 6 (by decide +kernel)),⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 88] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 100617059377319) (.fork (leaf 58203051) (leaf 4334095))) (.fork (.fork (leaf 891386950410734484999132217384) (leaf 457201197817)) (.fork (leaf 4522423) (leaf 647)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 4587981) (leaf 69826975162455))) (.fork (.fork (leaf 136905641205941) (leaf 57662313)) (.fork (leaf 68725718556701) (leaf 575))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),⟨(monoC true 30 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 52254933) (leaf 140203907735727))) (.fork (.fork (leaf 464852542219) (leaf 48051224604)) (.fork (leaf 4292907) (leaf 137997233119323)))) (.fork (.fork (leaf 4243795) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))) (.fork (.fork (leaf 4276565) (leaf 140204578660475)) (.fork (leaf 95115071037453) (leaf 70926889607261))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),⟨(monoC false 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 688339998553290462583100424198) (.fork (leaf 117111747322053) (leaf 50601672770))) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 4972718) (leaf 53008689)))) (.fork (.fork (leaf 112713566101581) (.fork (leaf 911196409186092210184164016208) (leaf 57105189))) (.fork (.fork (leaf 141304358969569) (leaf 68727060930605)) (.fork (leaf 15940171481205268579) (leaf 56187573))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(monoC true 2 1 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 45636067449) (.fork (leaf 69823216672815) (leaf 443643552467))) (.fork (.fork (leaf 124805644050563) (leaf 58022805)) (.fork (leaf 4235779) (leaf 4489725)))) (.fork (.fork (leaf 53823291506) (.fork (leaf 641) (leaf 128106594902153))) (.fork (.fork (leaf 123709890896077) (leaf 69827109511271)) (.fork (leaf 52232104501263) (leaf 4588017))))) :=
  ⟨⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 10 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57613155) (.fork (leaf 53332555767837) (leaf 136904298930329))) (.fork (.fork (leaf 4432411) (leaf 4456905)) (.fork (leaf 16228415060087103611) (leaf 464449839883)))) (.fork (.fork (leaf 129207986053219) (.fork (leaf 448207512287) (leaf 137997098901619))) (.fork (.fork (leaf 408071512821) (leaf 72020360519683)) (.fork (leaf 4588027) (leaf 1158785629363652716749034520660))))) :=
  ⟨⟨⟨(monoC true 27 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC false 16 33 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70927023825015) (.fork (leaf 52212482138) (leaf 56630687948871))) (.fork (.fork (leaf 118208171548823) (leaf 95117218521101)) (.fork (leaf 631) (leaf 437334549187)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 1228113899115946189564484649072) (leaf 4227417))) (.fork (.fork (leaf 123709622509721) (leaf 18143888236565)) (.fork (leaf 69826572574823) (leaf 16516663028424859803))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004481728715) (.fork (leaf 105015642808479) (leaf 124801482776611))) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 132505178595533) (leaf 931005867408065628105368862776)))) (.fork (.fork (leaf 62127843385361) (.fork (leaf 58399683) (leaf 11545476112387))) (.fork (.fork (leaf 85214097530891) (leaf 132506789388457)) (.fork (leaf 655) (leaf 53959077))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4211023) (.fork (leaf 473577759523) (leaf 861672762837928402911926845516))) (.fork (.fork (leaf 583) (leaf 52615425)) (.fork (leaf 1223161534422098876556561989742) (leaf 56908557)))) (.fork (.fork (leaf 133605897822307) (.fork (leaf 55073325) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 4497955) (leaf 4424105)) (.fork (leaf 58384761) (leaf 4555177))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(monoC false 31 10 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204713140347) (.fork (leaf 4473315) (leaf 101716973494325))) (.fork (.fork (leaf 4325725) (leaf 593)) (.fork (leaf 138003407855771) (leaf 1223161534459014884902752075886)))) (.fork (.fork (leaf 4432411) (.fork (leaf 419078710031) (leaf 85214231748619))) (.fork (.fork (leaf 16079778123998781467) (leaf 136905372803273)) (.fork (leaf 101716973658265) (leaf 665))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),⟨(incC false 23 46 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 473846227747) (.fork (leaf 1059748007188411278803332268172) (leaf 4424149))) (.fork (.fork (leaf 69827243729007) (leaf 414380516099)) (.fork (leaf 52883652708) (leaf 455456154355)))) (.fork (.fork (leaf 635) (.fork (leaf 123710025162959) (leaf 437603017411))) (.fork (.fork (leaf 68727329169461) (leaf 57449295)) (.fork (leaf 123709622493385) (leaf 69826572574767))))) :=
  ⟨⟨⟨(incC true 28 56 10 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(incC false 20 40 7 (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(incC true 4 8 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132507057627309) (.fork (leaf 56531679) (leaf 4424161))) (.fork (leaf 54532587) (.fork (leaf 4227449) (leaf 72019286728707)))) (.fork (.fork (leaf 138004481663099) (.fork (leaf 4227373) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 56631493189671) (leaf 51138609226)) (.fork (leaf 4424165) (leaf 55401045))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 10 6 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(carry (missingC h 36 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 615) (.fork (leaf 767577834835439090877182820374) (leaf 434515632827))) (.fork (.fork (leaf 114912724033613) (leaf 1064700371365736244199323451438)) (.fork (leaf 68726792233005) (leaf 16516627844052246619)))) (.fork (.fork (leaf 139100905971885) (.fork (leaf 124801482793059) (leaf 5014110))) (.fork (.fork (leaf 54303183) (leaf 4407759)) (.fork (leaf 99517413531813) (leaf 58186665))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(incC true 2 4 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 141304358985975) (leaf 54494462076))) (.fork (.fork (leaf 457066963705) (leaf 668530540958600925356459376646)) (.fork (leaf 645) (leaf 53778831)))) (.fork (.fork (leaf 4506061) (.fork (leaf 57645927) (leaf 68725718556749))) (.fork (.fork (leaf 569) (leaf 4497955)) (.fork (leaf 4587977) (leaf 1015176725534081272640691126410))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 464718308107) (.fork (leaf 129208120270947) (leaf 54876693))) (.fork (.fork (leaf 4210987) (leaf 137997233119347)) (.fork (leaf 48934106603603) (leaf 140204578857083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 55253571) (leaf 40669405231))) (.fork (.fork (leaf 139103322218701) (leaf 52822711)) (.fork (leaf 911196408632676376074215096368) (leaf 57088803))))) :=
  ⟨⟨⟨(incC true 22 44 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),⟨(monoC true 14 6 (by decide)),(carry (bothC h 22 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123710025179351) (.fork (leaf 67627146567723) (leaf 16408510665058967587))) (.fork (.fork (leaf 56171187) (leaf 138001394393243)) (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166)))) (.fork (.fork (leaf 49239909) (.fork (leaf 58006419) (leaf 4440573))) (.fork (.fork (leaf 61026049810447) (leaf 4587989)) (.fork (leaf 639) (leaf 140202833862815))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC false 13 2 (by decide)),⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 48699171) (leaf 4530727))) (.fork (.fork (leaf 4456961) (leaf 136904298930377)) (.fork (leaf 955748349207967563039883952259) (leaf 4325661)))) (.fork (.fork (leaf 16480616639220310139) (.fork (leaf 120407194820635) (leaf 46843117578))) (.fork (.fork (leaf 448073278175) (leaf 58384685)) (.fork (leaf 4522491) (leaf 4309351))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),⟨(monoC false 10 2 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 11 22 5 (by decide +kernel)),(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51944013910) (.fork (leaf 454248047345) (leaf 436126442177))) (.fork (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892)) (.fork (leaf 123709622509769) (leaf 16228362279233740827)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 4473241) (leaf 461765157637))) (.fork (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960)) (.fork (leaf 114912858317001) (leaf 58383297))))) :=
  ⟨⟨⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),⟨(incC true 15 31 7 (by decide +kernel)),(incC true 3 7 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 96214716899343) (.fork (leaf 70927023743073) (leaf 85214231765019))) (.fork (.fork (leaf 15971660945005240323) (leaf 136905372803301)) (.fork (leaf 55958169) (leaf 4210959)))) (.fork (.fork (leaf 101717107974313) (.fork (leaf 653) (leaf 53942691))) (.fork (.fork (leaf 134705544077493) (leaf 4596271)) (.fork (leaf 52435179) (leaf 4571547))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC false 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56892171) (.fork (leaf 48588161060) (leaf 129207851311203))) (.fork (leaf 55056939) (.fork (leaf 137996964552795) (leaf 4456953)))) (.fork (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 58384743) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 139105067163771) (leaf 95115071070253)) (.fork (leaf 4325755) (leaf 411158897403))))) :=
  ⟨⟨⟨(monoC true 23 7 (by decide)),⟨(carry (missingC h 17 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 13 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),⟨(endC h 50 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel)),(incC false 18 36 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4596271) (.fork (leaf 61029942616163) (leaf 4555235))) (.fork (.fork (leaf 452368769771) (leaf 599)) (.fork (leaf 123709890928845) (leaf 911196409186092209084383756336)))) (.fork (.fork (leaf 85218258313243) (.fork (leaf 67627280851043) (leaf 15935627749403353115))) (.fork (.fork (leaf 132506789159081) (leaf 56138415)) (.fork (leaf 26939175854089) (leaf 54122937))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 4 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 473980461859) (.fork (leaf 4440493) (leaf 4473301))) (.fork (.fork (leaf 414514750211) (leaf 118211393167559)) (.fork (leaf 455590388467) (leaf 5218380)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 53582199) (leaf 4456945))) (.fork (.fork (leaf 470758843163) (leaf 1267728283084220674327277207680)) (.fork (leaf 51894441) (leaf 4227357))))) :=
  ⟨⟨⟨(incC true 28 56 11 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC false 20 40 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 6 (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel)),⟨(monoC true 5 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(monoC false 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 69826438291503) (leaf 16476099295160590435))) (.fork (.fork (leaf 139104127393965) (leaf 463241732871)) (.fork (leaf 125909315919971) (leaf 46440415236)))) (.fork (.fork (leaf 4522465) (.fork (leaf 54680061) (leaf 58384669))) (.fork (.fork (leaf 4407803) (leaf 4309293)) (.fork (leaf 4211047) (leaf 51541311568))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 11 4 (by decide)),(endC h 13 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 24740957888517))) (.fork (leaf 48317141) (.fork (leaf 122606218076311) (leaf 57269049)))) (.fork (.fork (leaf 56351433) (.fork (leaf 5218911) (leaf 113811198828687))) (.fork (.fork (leaf 54335955) (leaf 49436541)) (.fork (leaf 476799378221) (leaf 70927023808625))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨(incC false 8 17 1 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩⟩⟩,⟨⟨(monoC true 20 7 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 5 (by decide)),(monoC false 14 3 (by decide))⟩,⟨(incC true 30 61 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1124119076506712518494186946630) (.fork (leaf 55827081) (leaf 43488321625))) (.fork (.fork (leaf 440690401997) (leaf 69826975162423)) (.fork (leaf 400554402529) (leaf 472369652513)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 4538755) (leaf 132507191861423))) (.fork (.fork (leaf 48185458718) (leaf 127008828055651)) (.fork (leaf 55024167) (leaf 4309291))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel)),⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 6 13 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(incC false 11 23 3 (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4276563) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 125907840344261) (leaf 50735906884)) (.fork (leaf 117110136316053) (leaf 452771472107)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4227441) (leaf 88521357615255))) (.fork (.fork (leaf 467805692693) (leaf 26941189365777)) (.fork (leaf 4456919) (leaf 62129722466349))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),(carry (missingC h 33 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15935667331822084195) (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399))) (.fork (.fork (leaf 681) (leaf 124805778268291)) (.fork (leaf 475322802985) (leaf 4522493)))) (.fork (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 53746059))) (.fork (.fork (leaf 4424141) (leaf 69827109511255)) (.fork (leaf 40133315338245) (leaf 99513654485043))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(incC true 29 59 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 17 5 (by decide)),⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440451) (.fork (leaf 52074687) (leaf 4473289))) (.fork (leaf 16223910910703919227) (.fork (leaf 56711925) (leaf 47245819920)))) (.fork (.fork (leaf 133606032564323) (.fork (leaf 137997098901611) (leaf 58384695))) (.fork (.fork (leaf 103915459813421) (leaf 141304224768245)) (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),⟨(monoC false 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel)),⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66528037642343) (.fork (leaf 42414448713) (leaf 53401953))) (.fork (.fork (leaf 66528306044981) (leaf 48502539)) (.fork (leaf 16512158879041675419) (leaf 4571545)))) (.fork (.fork (leaf 56498907) (.fork (leaf 124802288148579) (leaf 133))) (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 54483429)) (.fork (leaf 478410187567) (leaf 37933755179011))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(monoC false 9 1 (by decide))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 21 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70926889590897) (.fork (leaf 4407751) (leaf 4227433))) (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 44025258081) (leaf 442032743119)))) (.fork (.fork (leaf 49076049) (.fork (leaf 4260175) (leaf 57826173))) (.fork (.fork (leaf 134702322573365) (leaf 134702322065461)) (.fork (leaf 1193447346517305449837751713954) (leaf 451160662759))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨(monoC false 12 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105066262651) (.fork (leaf 4522489) (leaf 4456873))) (.fork (.fork (leaf 58384765) (leaf 1138976170883411369896294056012)) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)))) (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 463107498759) (leaf 124802288082979)) (.fork (leaf 4456929) (leaf 132506252353743))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 61 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 21 42 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [57, 17, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384657) (.fork (leaf 72020360470531) (leaf 138004481400955))) (.fork (.fork (leaf 4243757) (leaf 4260119)) (.fork (leaf 886434585716887172541300916262) (leaf 4440549)))) (.fork (.fork (leaf 55417431) (.fork (leaf 24740957921293) (leaf 4555189))) (.fork (.fork (leaf 41743278143) (leaf 767577834835439091427274178582)) (.fork (leaf 53188935) (leaf 4334095))))) :=
  ⟨⟨⟨(endC h 7 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 15 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57252663) (.fork (leaf 851768033450251791294456725528) (leaf 51517563))) (.fork (.fork (leaf 901291679798411096616602468428) (leaf 16512123694669062235)) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047)))) (.fork (.fork (leaf 5014111) (.fork (leaf 54319569) (leaf 62127843418185))) (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 4325719) (leaf 96210421866511))))) :=
  ⟨⟨⟨(monoC true 25 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(monoC false 25 9 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 122609976631495) (.fork (leaf 416125559561) (leaf 54628696190))) (.fork (.fork (leaf 132506789404873) (leaf 55810695)) (.fork (leaf 43354087511) (leaf 440556167885)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 4538829) (leaf 400420168417))) (.fork (.fork (leaf 139104933028021) (leaf 472235418401)) (.fork (leaf 51132995575837) (leaf 38521659407))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)) (by decide +kernel)),⟨(incC false 21 43 9 (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(incC false 11 23 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99513654517813) (.fork (leaf 1134023806189564056888371396682) (leaf 4407707))) (.fork (.fork (leaf 133606166782051) (leaf 54893079)) (.fork (leaf 4243755) (leaf 137997233119339)))) (.fork (.fork (leaf 4211027) (.fork (leaf 1247918824308831417896466317432) (leaf 140204578791547))) (.fork (.fork (leaf 4473299) (leaf 688339999733882083300511727622)) (.fork (leaf 124808731320451) (leaf 65428391780451))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 50467438656) (.fork (leaf 128108474425541) (leaf 452637237995))) (.fork (leaf 134702322327605) (.fork (leaf 4972590) (leaf 432904823479)))) (.fork (.fork (leaf 130305886871629) (.fork (leaf 911196409186092210184164016176) (leaf 112706183602245))) (.fork (.fork (leaf 467671458581) (leaf 131404458745903)) (.fork (leaf 51337317) (leaf 85218258280459))))) :=
  ⟨⟨⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 118, 38] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC false 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62129722662957) (.fork (leaf 16404006515675783203) (leaf 460154348287))) (.fork (.fork (leaf 138001528610971) (leaf 54155709)) (.fork (leaf 727958915513773156287776047110) (leaf 1143923699357457876775989264462)))) (.fork (.fork (leaf 49256295) (.fork (leaf 475188568873) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 4465183) (leaf 96210421899279)) (.fork (leaf 945862961526514563876414799934) (leaf 53689057392))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 27, 3, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC false 13 3 (by decide)),⟨(incC true 29 59 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 455858856691) (.fork (leaf 43433863553039) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 42951385169) (leaf 1138976170883411369896697168012)) (.fork (leaf 4555249) (leaf 123709622395033)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4424137) (leaf 16476112489837125755))) (.fork (.fork (leaf 56695539) (leaf 54712833)) (.fork (leaf 132506252353741) (leaf 137997233135739))))) :=
  ⟨⟨⟨(incC true 16 32 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(monoC true 22 6 (by decide)),(monoC true 11 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72019286777859) (.fork (leaf 4555259) (leaf 52078248024))) (.fork (.fork (leaf 42280214599) (leaf 4260151)) (.fork (leaf 53385567) (leaf 67627683438643)))) (.fork (.fork (leaf 16223858129850556443) (.fork (leaf 138004750229731) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 123709085573325) (leaf 931005867666333557035696324664)) (.fork (leaf 4456951) (leaf 478275953455))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 4 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 7147429601283) (.fork (leaf 85214097530899) (leaf 132506789388489))) (.fork (leaf 55974555) (.fork (leaf 4260111) (leaf 43891023967)))) (.fork (.fork (leaf 441898509007) (.fork (leaf 49059663) (leaf 57809787))) (.fork (.fork (leaf 39058595863) (leaf 762606125262424593148619816980)) (.fork (leaf 881482221023039860632889884708) (leaf 48722395174))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 18 6 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 7 14 3 (by decide +kernel)),⟨(monoC false 12 2 (by decide)),(monoC true 28 8 (by decide))⟩⟩,⟨⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133605898084451) (.fork (leaf 451026428647) (leaf 409682322167))) (.fork (.fork (leaf 4473337) (leaf 1049828770395719859609753681960)) (.fork (leaf 58384753) (leaf 139105067032699)))) (.fork (.fork (leaf 411293131515) (.fork (leaf 124807791796355) (leaf 50064736314))) (.fork (.fork (leaf 55237185) (leaf 52642485)) (.fork (leaf 911196409186092210183895384112) (leaf 57072417))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),⟨(incC true 13 26 5 (by decide +kernel)),(incC false 17 34 5 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC false 18 36 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 5 (by decide)),(incC true 0 1 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 131403384938543) (.fork (leaf 1163730740281207899548793618518) (leaf 136904835670185))) (.fork (.fork (leaf 56154801) (leaf 44531361898505)) (.fork (leaf 45099130993) (leaf 1143928535577249675704961974350)))) (.fork (.fork (leaf 57990033) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453))) (.fork (.fork (leaf 127007486189767) (leaf 66528037642341)) (.fork (leaf 53286355050) (leaf 127008828350631))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 29 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55630449) (.fork (leaf 66524279136309) (leaf 140202833862863))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 4489713)) (.fork (leaf 123705863954585) (leaf 119311307448473)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4211019) (leaf 127008827564131))) (.fork (.fork (leaf 46574649350) (leaf 4538849)) (.fork (leaf 447939044063) (leaf 123709085556937))))) :=
  ⟨⟨⟨(monoC true 16 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440571) (.fork (leaf 412903940865) (leaf 4260199))) (.fork (leaf 51675545682) (.fork (leaf 4555237) (leaf 454113813233)))) (.fork (.fork (leaf 767577834835439091427274276902) (.fork (leaf 53221707) (leaf 130306155323469))) (.fork (.fork (leaf 67627817787491) (leaf 141304224686305)) (.fork (leaf 4424089) (leaf 461630923525))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),⟨(incC false 19 39 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 40 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),⟨(monoC true 3 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 404984128237) (leaf 1242968575382764907675556167798))) (.fork (.fork (leaf 58219437) (leaf 96211495673871)) (.fork (leaf 50960439) (leaf 457335431929)))) (.fork (.fork (leaf 4571575) (.fork (leaf 649) (leaf 827006209981051255601953849414))) (.fork (.fork (leaf 139104664461493) (leaf 4563499)) (.fork (leaf 4407755) (leaf 112706183602251))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),⟨(incC false 14 29 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC false 22 8 (by decide)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522395) (.fork (leaf 56875785) (leaf 46734412161093))) (.fork (.fork (leaf 133606435217507) (leaf 55040553)) (.fork (leaf 137996964618331) (leaf 1049843277800703140339202981928)))) (.fork (.fork (leaf 138005018534011) (.fork (leaf 125908377215173) (leaf 65427854876743))) (.fork (.fork (leaf 50870140998) (leaf 69825364418639)) (.fork (leaf 53025075) (leaf 4260209))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 34 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 112707257475149) (.fork (leaf 141304358904033) (leaf 62125695688749))) (.fork (.fork (leaf 68726792429613) (leaf 1010224360840251973481320742936)) (.fork (leaf 46173003905) (leaf 443777786579)))) (.fork (.fork (leaf 4260135) (.fork (leaf 124806046703747) (leaf 58039191))) (.fork (.fork (leaf 4268551) (leaf 4555261)) (.fork (leaf 4260223) (leaf 643))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53762445) (.fork (leaf 4440525) (leaf 57629541))) (.fork (.fork (leaf 53332555702301) (leaf 4465183)) (.fork (leaf 4506057) (leaf 464584073995)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 47380054034) (leaf 125909316690019))) (.fork (.fork (leaf 54843921) (leaf 737863646672391243276268879882)) (.fork (leaf 132506252353737) (leaf 137997098901595))))) :=
  ⟨⟨⟨(monoC true 6 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (.fork (leaf 72020360585219) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 70927023824991) (leaf 62129454243913)) (.fork (leaf 52480950366) (leaf 633)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 437468783299) (leaf 66528305913909))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 57432909)) (.fork (leaf 423642669853) (leaf 51129505521691))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 46 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel)),⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,⟨(incC false 26 53 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 62129856897071) (leaf 16408563441617887363))) (.fork (.fork (leaf 56515293) (leaf 1188490447982663666200514658400)) (.fork (leaf 54499815) (leaf 123709085573321)))) (.fork (.fork (leaf 931005867666333557036501762104) (.fork (leaf 7129) (leaf 85218258296859))) (.fork (.fork (leaf 4456903) (leaf 136904835899561)) (.fork (leaf 101715631349911) (leaf 657))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 92] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 33538661785629) (.fork (leaf 53975463) (leaf 473711993635))) (.fork (.fork (leaf 4227381) (leaf 138003542139035)) (.fork (leaf 112705378295877) (leaf 56924943)))) (.fork (.fork (leaf 49259331630) (.fork (leaf 4407779) (leaf 95115071037483))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4473257) (leaf 58384767))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),⟨(monoC true 7 5 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩⟩,⟨⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4211067))) (.fork (leaf 49393565744) (.fork (leaf 39729766433) (leaf 138003676356763)))) (.fork (.fork (leaf 1223161534459014884902751813742) (.fork (leaf 51157071) (leaf 16084282273381965851))) (.fork (.fork (leaf 128108474212521) (leaf 56007327)) (.fork (leaf 44562194537) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 442166977231) (.fork (leaf 56628540203047) (leaf 57842559))) (.fork (.fork (leaf 130303738880045) (leaf 25841409253391)) (.fork (leaf 70927023824959) (leaf 55597677)))) (.fork (.fork (leaf 42548682827) (.fork (leaf 53418339) (leaf 397467017943))) (.fork (.fork (leaf 4309325) (leaf 1228109365533442170262822191216)) (.fork (leaf 470490374939) (leaf 97318524526761)))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 69826572574799) (leaf 16404059292234702979))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 54516201)) (.fork (leaf 132505178595529) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 49616787) (.fork (leaf 72018749857795) (leaf 138005018271867))) (.fork (.fork (leaf 130303738617901) (leaf 68727732019293)) (.fork (leaf 65426780774423) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 51004375112) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687))) (.fork (.fork (leaf 434381398715) (leaf 141303419363561)) (.fork (leaf 105014166282395) (leaf 57236277)))) (.fork (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 59930162339885) (leaf 1010224360840220446634527490072))) (.fork (.fork (leaf 56318661) (leaf 689)) (.fork (leaf 62127843434513) (leaf 124806583574659))))))) (.fork (.fork (.fork (.fork (.fork (leaf 475457037097) (.fork (leaf 4260183) (leaf 415991325449))) (.fork (leaf 54225993848) (.fork (leaf 55794309) (leaf 43219853397)))) (.fork (.fork (leaf 440421933773) (.fork (leaf 4489677) (leaf 138005018599635))) (.fork (.fork (leaf 472101184289) (leaf 68725987057693)) (.fork (leaf 38118957065) (leaf 4538825))))) (.fork (.fork (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 46732801187861))) (.fork (.fork (leaf 125909316427875) (leaf 54860307)) (.fork (leaf 95119231787051) (leaf 836910939368709852820780105746)))) (.fork (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 139105066770555) (leaf 4407763))) (.fork (.fork (leaf 124807926014083) (leaf 57731273482311)) (.fork (leaf 50198970428) (leaf 452503003883)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (.fork (leaf 467537224469) (leaf 1163737994057491022557568614486))) (.fork (.fork (leaf 85218258280467) (leaf 67627146567755)) (.fork (leaf 460020114175) (leaf 673)))) (.fork (.fork (leaf 54139323) (.fork (leaf 1143928535577249675705230409806) (leaf 4424189))) (.fork (.fork (leaf 4538837) (leaf 53420589164)) (.fork (leaf 455724622579) (leaf 42817151055))))) (.fork (.fork (.fork (leaf 123710025097375) (.fork (leaf 53598585) (leaf 1138971334737397541162416439372))) (.fork (.fork (leaf 48682785) (leaf 4506097)) (.fork (leaf 470893077275) (leaf 132503030833321)))) (.fork (.fork (leaf 99509627953203) (.fork (leaf 107213323526147) (leaf 4292893))) (.fork (.fork (leaf 102815008776219) (leaf 4563499)) (.fork (leaf 54696447) (leaf 132505178579145)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318390046765) (.fork (leaf 1158785629363652716748094996564) (leaf 51809779796))) (.fork (leaf 4588005) (.fork (leaf 55450203) (leaf 42334217805837)))) (.fork (.fork (leaf 435992208065) (.fork (leaf 57285435) (leaf 4407727))) (.fork (.fork (leaf 851768032564776548909739212824) (leaf 62125695672337)) (.fork (leaf 4309357) (leaf 4456857))))) (.fork (.fork (.fork (leaf 56367819) (.fork (leaf 124801751244899) (leaf 54352341))) (.fork (.fork (leaf 62127843418129) (leaf 476933612333)) (.fork (leaf 48934106603593) (leaf 50976825)))) (.fork (.fork (leaf 15976165094388424707) (.fork (leaf 43756789853) (leaf 139104664330421))) (.fork (.fork (leaf 4571523) (leaf 112707257344075)) (.fork (leaf 48453926946) (leaf 129207851573347)))))) (.fork (.fork (.fork (.fork (leaf 450892194535) (.fork (leaf 49993665) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 58384741) (leaf 4571561)) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)))) (.fork (.fork (leaf 4292987) (.fork (leaf 49796268086) (leaf 55220799))) (.fork (.fork (leaf 134702591025205) (leaf 40132468775)) (.fork (leaf 138003407790235) (leaf 52617515))))) (.fork (.fork (.fork (leaf 112706183635021) (.fork (leaf 4407791) (leaf 57056031))) (.fork (.fork (leaf 15940131898786537499) (leaf 136905372803241)) (.fork (leaf 18143082831881) (leaf 136901614280873)))) (.fork (.fork (leaf 846815668756404478286534066198) (.fork (leaf 4440533) (leaf 69827243728991))) (.fork (.fork (leaf 55614063) (leaf 42682916941)) (.fork (leaf 53565813) (leaf 4424177))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57465681) (.fork (leaf 132503030849709) (leaf 123709622493337))) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 1129066605497276867736515969096) (leaf 69826438291535)))) (.fork (.fork (leaf 16480603444543774819) (.fork (leaf 130307497500845) (leaf 56548065))) (.fork (.fork (leaf 7194383321030331514884) (leaf 4489697)) (.fork (leaf 54663675) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 412769706753) (.fork (leaf 51407077454) (leaf 4473317))) (.fork (.fork (leaf 453979579121) (leaf 623)) (.fork (leaf 53205321) (leaf 141303419363505)))) (.fork (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 141304224751841) (leaf 123709622509781))) (.fork (.fork (leaf 4227437) (leaf 461496689413)) (.fork (leaf 42686259806) (leaf 44535388905489)))))) (.fork (.fork (.fork (.fork (leaf 100617059377319) (.fork (leaf 58203051) (leaf 4334095))) (.fork (.fork (leaf 891386950410734484999132217384) (leaf 457201197817)) (.fork (leaf 4522423) (leaf 647)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 4587981) (leaf 69826975162455))) (.fork (.fork (leaf 136905641205941) (leaf 57662313)) (.fork (leaf 68725718556701) (leaf 575))))) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 52254933) (leaf 140203907735727))) (.fork (.fork (leaf 464852542219) (leaf 48051224604)) (.fork (leaf 4292907) (leaf 137997233119323)))) (.fork (.fork (leaf 4243795) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))) (.fork (.fork (leaf 4276565) (leaf 140204578660475)) (.fork (leaf 95115071037453) (leaf 70926889607261))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 688339998553290462583100424198) (.fork (leaf 117111747322053) (leaf 50601672770))) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 4972718) (leaf 53008689)))) (.fork (.fork (leaf 112713566101581) (.fork (leaf 911196409186092210184164016208) (leaf 57105189))) (.fork (.fork (leaf 141304358969569) (leaf 68727060930605)) (.fork (leaf 15940171481205268579) (leaf 56187573))))) (.fork (.fork (.fork (leaf 45636067449) (.fork (leaf 69823216672815) (leaf 443643552467))) (.fork (.fork (leaf 124805644050563) (leaf 58022805)) (.fork (leaf 4235779) (leaf 4489725)))) (.fork (.fork (leaf 53823291506) (.fork (leaf 641) (leaf 128106594902153))) (.fork (.fork (leaf 123709890896077) (leaf 69827109511271)) (.fork (leaf 52232104501263) (leaf 4588017)))))) (.fork (.fork (.fork (.fork (leaf 57613155) (.fork (leaf 53332555767837) (leaf 136904298930329))) (.fork (.fork (leaf 4432411) (leaf 4456905)) (.fork (leaf 16228415060087103611) (leaf 464449839883)))) (.fork (.fork (leaf 129207986053219) (.fork (leaf 448207512287) (leaf 137997098901619))) (.fork (.fork (leaf 408071512821) (leaf 72020360519683)) (.fork (leaf 4588027) (leaf 1158785629363652716749034520660))))) (.fork (.fork (.fork (leaf 70927023825015) (.fork (leaf 52212482138) (leaf 56630687948871))) (.fork (.fork (leaf 118208171548823) (leaf 95117218521101)) (.fork (leaf 631) (leaf 437334549187)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 1228113899115946189564484649072) (leaf 4227417))) (.fork (.fork (leaf 123709622509721) (leaf 18143888236565)) (.fork (leaf 69826572574823) (leaf 16516663028424859803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481728715) (.fork (leaf 105015642808479) (leaf 124801482776611))) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 132505178595533) (leaf 931005867408065628105368862776)))) (.fork (.fork (leaf 62127843385361) (.fork (leaf 58399683) (leaf 11545476112387))) (.fork (.fork (leaf 85214097530891) (leaf 132506789388457)) (.fork (leaf 655) (leaf 53959077))))) (.fork (.fork (.fork (leaf 4211023) (.fork (leaf 473577759523) (leaf 861672762837928402911926845516))) (.fork (.fork (leaf 583) (leaf 52615425)) (.fork (leaf 1223161534422098876556561989742) (leaf 56908557)))) (.fork (.fork (leaf 133605897822307) (.fork (leaf 55073325) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 4497955) (leaf 4424105)) (.fork (leaf 58384761) (leaf 4555177)))))) (.fork (.fork (.fork (.fork (leaf 140204713140347) (.fork (leaf 4473315) (leaf 101716973494325))) (.fork (.fork (leaf 4325725) (leaf 593)) (.fork (leaf 138003407855771) (leaf 1223161534459014884902752075886)))) (.fork (.fork (leaf 4432411) (.fork (leaf 419078710031) (leaf 85214231748619))) (.fork (.fork (leaf 16079778123998781467) (leaf 136905372803273)) (.fork (leaf 101716973658265) (leaf 665))))) (.fork (.fork (.fork (leaf 473846227747) (.fork (leaf 1059748007188411278803332268172) (leaf 4424149))) (.fork (.fork (leaf 69827243729007) (leaf 414380516099)) (.fork (leaf 52883652708) (leaf 455456154355)))) (.fork (.fork (leaf 635) (.fork (leaf 123710025162959) (leaf 437603017411))) (.fork (.fork (leaf 68727329169461) (leaf 57449295)) (.fork (leaf 123709622493385) (leaf 69826572574767)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507057627309) (.fork (leaf 56531679) (leaf 4424161))) (.fork (leaf 54532587) (.fork (leaf 4227449) (leaf 72019286728707)))) (.fork (.fork (leaf 138004481663099) (.fork (leaf 4227373) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 56631493189671) (leaf 51138609226)) (.fork (leaf 4424165) (leaf 55401045))))) (.fork (.fork (.fork (leaf 615) (.fork (leaf 767577834835439090877182820374) (leaf 434515632827))) (.fork (.fork (leaf 114912724033613) (leaf 1064700371365736244199323451438)) (.fork (leaf 68726792233005) (leaf 16516627844052246619)))) (.fork (.fork (leaf 139100905971885) (.fork (leaf 124801482793059) (leaf 5014110))) (.fork (.fork (leaf 54303183) (leaf 4407759)) (.fork (leaf 99517413531813) (leaf 58186665)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 141304358985975) (leaf 54494462076))) (.fork (.fork (leaf 457066963705) (leaf 668530540958600925356459376646)) (.fork (leaf 645) (leaf 53778831)))) (.fork (.fork (leaf 4506061) (.fork (leaf 57645927) (leaf 68725718556749))) (.fork (.fork (leaf 569) (leaf 4497955)) (.fork (leaf 4587977) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 464718308107) (.fork (leaf 129208120270947) (leaf 54876693))) (.fork (.fork (leaf 4210987) (leaf 137997233119347)) (.fork (leaf 48934106603603) (leaf 140204578857083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 55253571) (leaf 40669405231))) (.fork (.fork (leaf 139103322218701) (leaf 52822711)) (.fork (leaf 911196408632676376074215096368) (leaf 57088803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025179351) (.fork (leaf 67627146567723) (leaf 16408510665058967587))) (.fork (.fork (leaf 56171187) (leaf 138001394393243)) (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166)))) (.fork (.fork (leaf 49239909) (.fork (leaf 58006419) (leaf 4440573))) (.fork (.fork (leaf 61026049810447) (leaf 4587989)) (.fork (leaf 639) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 48699171) (leaf 4530727))) (.fork (.fork (leaf 4456961) (leaf 136904298930377)) (.fork (leaf 955748349207967563039883952259) (leaf 4325661)))) (.fork (.fork (leaf 16480616639220310139) (.fork (leaf 120407194820635) (leaf 46843117578))) (.fork (.fork (leaf 448073278175) (leaf 58384685)) (.fork (leaf 4522491) (leaf 4309351)))))) (.fork (.fork (.fork (.fork (leaf 51944013910) (.fork (leaf 454248047345) (leaf 436126442177))) (.fork (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892)) (.fork (leaf 123709622509769) (leaf 16228362279233740827)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 4473241) (leaf 461765157637))) (.fork (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960)) (.fork (leaf 114912858317001) (leaf 58383297))))) (.fork (.fork (.fork (leaf 96214716899343) (.fork (leaf 70927023743073) (leaf 85214231765019))) (.fork (.fork (leaf 15971660945005240323) (leaf 136905372803301)) (.fork (leaf 55958169) (leaf 4210959)))) (.fork (.fork (leaf 101717107974313) (.fork (leaf 653) (leaf 53942691))) (.fork (.fork (leaf 134705544077493) (leaf 4596271)) (.fork (leaf 52435179) (leaf 4571547)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56892171) (.fork (leaf 48588161060) (leaf 129207851311203))) (.fork (leaf 55056939) (.fork (leaf 137996964552795) (leaf 4456953)))) (.fork (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 58384743) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 139105067163771) (leaf 95115071070253)) (.fork (leaf 4325755) (leaf 411158897403))))) (.fork (.fork (.fork (leaf 4596271) (.fork (leaf 61029942616163) (leaf 4555235))) (.fork (.fork (leaf 452368769771) (leaf 599)) (.fork (leaf 123709890928845) (leaf 911196409186092209084383756336)))) (.fork (.fork (leaf 85218258313243) (.fork (leaf 67627280851043) (leaf 15935627749403353115))) (.fork (.fork (leaf 132506789159081) (leaf 56138415)) (.fork (leaf 26939175854089) (leaf 54122937)))))) (.fork (.fork (.fork (.fork (leaf 473980461859) (.fork (leaf 4440493) (leaf 4473301))) (.fork (.fork (leaf 414514750211) (leaf 118211393167559)) (.fork (leaf 455590388467) (leaf 5218380)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 53582199) (leaf 4456945))) (.fork (.fork (leaf 470758843163) (leaf 1267728283084220674327277207680)) (.fork (leaf 51894441) (leaf 4227357))))) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 69826438291503) (leaf 16476099295160590435))) (.fork (.fork (leaf 139104127393965) (leaf 463241732871)) (.fork (leaf 125909315919971) (leaf 46440415236)))) (.fork (.fork (leaf 4522465) (.fork (leaf 54680061) (leaf 58384669))) (.fork (.fork (leaf 4407803) (leaf 4309293)) (.fork (leaf 4211047) (leaf 51541311568))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 24740957888517))) (.fork (leaf 48317141) (.fork (leaf 122606218076311) (leaf 57269049)))) (.fork (.fork (leaf 56351433) (.fork (leaf 5218911) (leaf 113811198828687))) (.fork (.fork (leaf 54335955) (leaf 49436541)) (.fork (leaf 476799378221) (leaf 70927023808625))))) (.fork (.fork (.fork (leaf 1124119076506712518494186946630) (.fork (leaf 55827081) (leaf 43488321625))) (.fork (.fork (leaf 440690401997) (leaf 69826975162423)) (.fork (leaf 400554402529) (leaf 472369652513)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 4538755) (leaf 132507191861423))) (.fork (.fork (leaf 48185458718) (leaf 127008828055651)) (.fork (leaf 55024167) (leaf 4309291)))))) (.fork (.fork (.fork (.fork (leaf 4276563) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 125907840344261) (leaf 50735906884)) (.fork (leaf 117110136316053) (leaf 452771472107)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4227441) (leaf 88521357615255))) (.fork (.fork (leaf 467805692693) (leaf 26941189365777)) (.fork (leaf 4456919) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 15935667331822084195) (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399))) (.fork (.fork (leaf 681) (leaf 124805778268291)) (.fork (leaf 475322802985) (leaf 4522493)))) (.fork (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 53746059))) (.fork (.fork (leaf 4424141) (leaf 69827109511255)) (.fork (leaf 40133315338245) (leaf 99513654485043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440451) (.fork (leaf 52074687) (leaf 4473289))) (.fork (leaf 16223910910703919227) (.fork (leaf 56711925) (leaf 47245819920)))) (.fork (.fork (leaf 133606032564323) (.fork (leaf 137997098901611) (leaf 58384695))) (.fork (.fork (leaf 103915459813421) (leaf 141304224768245)) (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007))))) (.fork (.fork (.fork (leaf 66528037642343) (.fork (leaf 42414448713) (leaf 53401953))) (.fork (.fork (leaf 66528306044981) (leaf 48502539)) (.fork (leaf 16512158879041675419) (leaf 4571545)))) (.fork (.fork (leaf 56498907) (.fork (leaf 124802288148579) (leaf 133))) (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 54483429)) (.fork (leaf 478410187567) (leaf 37933755179011)))))) (.fork (.fork (.fork (.fork (leaf 70926889590897) (.fork (leaf 4407751) (leaf 4227433))) (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 44025258081) (leaf 442032743119)))) (.fork (.fork (leaf 49076049) (.fork (leaf 4260175) (leaf 57826173))) (.fork (.fork (leaf 134702322573365) (leaf 134702322065461)) (.fork (leaf 1193447346517305449837751713954) (leaf 451160662759))))) (.fork (.fork (.fork (leaf 139105066262651) (.fork (leaf 4522489) (leaf 4456873))) (.fork (.fork (leaf 58384765) (leaf 1138976170883411369896294056012)) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)))) (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 463107498759) (leaf 124802288082979)) (.fork (leaf 4456929) (leaf 132506252353743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384657) (.fork (leaf 72020360470531) (leaf 138004481400955))) (.fork (.fork (leaf 4243757) (leaf 4260119)) (.fork (leaf 886434585716887172541300916262) (leaf 4440549)))) (.fork (.fork (leaf 55417431) (.fork (leaf 24740957921293) (leaf 4555189))) (.fork (.fork (leaf 41743278143) (leaf 767577834835439091427274178582)) (.fork (leaf 53188935) (leaf 4334095))))) (.fork (.fork (.fork (leaf 57252663) (.fork (leaf 851768033450251791294456725528) (leaf 51517563))) (.fork (.fork (leaf 901291679798411096616602468428) (leaf 16512123694669062235)) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047)))) (.fork (.fork (leaf 5014111) (.fork (leaf 54319569) (leaf 62127843418185))) (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 4325719) (leaf 96210421866511)))))) (.fork (.fork (.fork (.fork (leaf 122609976631495) (.fork (leaf 416125559561) (leaf 54628696190))) (.fork (.fork (leaf 132506789404873) (leaf 55810695)) (.fork (leaf 43354087511) (leaf 440556167885)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 4538829) (leaf 400420168417))) (.fork (.fork (leaf 139104933028021) (leaf 472235418401)) (.fork (leaf 51132995575837) (leaf 38521659407))))) (.fork (.fork (.fork (leaf 99513654517813) (.fork (leaf 1134023806189564056888371396682) (leaf 4407707))) (.fork (.fork (leaf 133606166782051) (leaf 54893079)) (.fork (leaf 4243755) (leaf 137997233119339)))) (.fork (.fork (leaf 4211027) (.fork (leaf 1247918824308831417896466317432) (leaf 140204578791547))) (.fork (.fork (leaf 4473299) (leaf 688339999733882083300511727622)) (.fork (leaf 124808731320451) (leaf 65428391780451))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 50467438656) (.fork (leaf 128108474425541) (leaf 452637237995))) (.fork (leaf 134702322327605) (.fork (leaf 4972590) (leaf 432904823479)))) (.fork (.fork (leaf 130305886871629) (.fork (leaf 911196409186092210184164016176) (leaf 112706183602245))) (.fork (.fork (leaf 467671458581) (leaf 131404458745903)) (.fork (leaf 51337317) (leaf 85218258280459))))) (.fork (.fork (.fork (leaf 62129722662957) (.fork (leaf 16404006515675783203) (leaf 460154348287))) (.fork (.fork (leaf 138001528610971) (leaf 54155709)) (.fork (leaf 727958915513773156287776047110) (leaf 1143923699357457876775989264462)))) (.fork (.fork (leaf 49256295) (.fork (leaf 475188568873) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 4465183) (leaf 96210421899279)) (.fork (leaf 945862961526514563876414799934) (leaf 53689057392)))))) (.fork (.fork (.fork (.fork (leaf 455858856691) (.fork (leaf 43433863553039) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 42951385169) (leaf 1138976170883411369896697168012)) (.fork (leaf 4555249) (leaf 123709622395033)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4424137) (leaf 16476112489837125755))) (.fork (.fork (leaf 56695539) (leaf 54712833)) (.fork (leaf 132506252353741) (leaf 137997233135739))))) (.fork (.fork (.fork (leaf 72019286777859) (.fork (leaf 4555259) (leaf 52078248024))) (.fork (.fork (leaf 42280214599) (leaf 4260151)) (.fork (leaf 53385567) (leaf 67627683438643)))) (.fork (.fork (leaf 16223858129850556443) (.fork (leaf 138004750229731) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 123709085573325) (leaf 931005867666333557035696324664)) (.fork (leaf 4456951) (leaf 478275953455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7147429601283) (.fork (leaf 85214097530899) (leaf 132506789388489))) (.fork (leaf 55974555) (.fork (leaf 4260111) (leaf 43891023967)))) (.fork (.fork (leaf 441898509007) (.fork (leaf 49059663) (leaf 57809787))) (.fork (.fork (leaf 39058595863) (leaf 762606125262424593148619816980)) (.fork (leaf 881482221023039860632889884708) (leaf 48722395174))))) (.fork (.fork (.fork (leaf 133605898084451) (.fork (leaf 451026428647) (leaf 409682322167))) (.fork (.fork (leaf 4473337) (leaf 1049828770395719859609753681960)) (.fork (leaf 58384753) (leaf 139105067032699)))) (.fork (.fork (leaf 411293131515) (.fork (leaf 124807791796355) (leaf 50064736314))) (.fork (.fork (leaf 55237185) (leaf 52642485)) (.fork (leaf 911196409186092210183895384112) (leaf 57072417)))))) (.fork (.fork (.fork (.fork (leaf 131403384938543) (.fork (leaf 1163730740281207899548793618518) (leaf 136904835670185))) (.fork (.fork (leaf 56154801) (leaf 44531361898505)) (.fork (leaf 45099130993) (leaf 1143928535577249675704961974350)))) (.fork (.fork (leaf 57990033) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453))) (.fork (.fork (leaf 127007486189767) (leaf 66528037642341)) (.fork (leaf 53286355050) (leaf 127008828350631))))) (.fork (.fork (.fork (leaf 55630449) (.fork (leaf 66524279136309) (leaf 140202833862863))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 4489713)) (.fork (leaf 123705863954585) (leaf 119311307448473)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4211019) (leaf 127008827564131))) (.fork (.fork (leaf 46574649350) (leaf 4538849)) (.fork (leaf 447939044063) (leaf 123709085556937)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440571) (.fork (leaf 412903940865) (leaf 4260199))) (.fork (leaf 51675545682) (.fork (leaf 4555237) (leaf 454113813233)))) (.fork (.fork (leaf 767577834835439091427274276902) (.fork (leaf 53221707) (leaf 130306155323469))) (.fork (.fork (leaf 67627817787491) (leaf 141304224686305)) (.fork (leaf 4424089) (leaf 461630923525))))) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 404984128237) (leaf 1242968575382764907675556167798))) (.fork (.fork (leaf 58219437) (leaf 96211495673871)) (.fork (leaf 50960439) (leaf 457335431929)))) (.fork (.fork (leaf 4571575) (.fork (leaf 649) (leaf 827006209981051255601953849414))) (.fork (.fork (leaf 139104664461493) (leaf 4563499)) (.fork (leaf 4407755) (leaf 112706183602251)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (.fork (leaf 56875785) (leaf 46734412161093))) (.fork (.fork (leaf 133606435217507) (leaf 55040553)) (.fork (leaf 137996964618331) (leaf 1049843277800703140339202981928)))) (.fork (.fork (leaf 138005018534011) (.fork (leaf 125908377215173) (leaf 65427854876743))) (.fork (.fork (leaf 50870140998) (leaf 69825364418639)) (.fork (leaf 53025075) (leaf 4260209))))) (.fork (.fork (.fork (leaf 112707257475149) (.fork (leaf 141304358904033) (leaf 62125695688749))) (.fork (.fork (leaf 68726792429613) (leaf 1010224360840251973481320742936)) (.fork (leaf 46173003905) (leaf 443777786579)))) (.fork (.fork (leaf 4260135) (.fork (leaf 124806046703747) (leaf 58039191))) (.fork (.fork (leaf 4268551) (leaf 4555261)) (.fork (leaf 4260223) (leaf 643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53762445) (.fork (leaf 4440525) (leaf 57629541))) (.fork (.fork (leaf 53332555702301) (leaf 4465183)) (.fork (leaf 4506057) (leaf 464584073995)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 47380054034) (leaf 125909316690019))) (.fork (.fork (leaf 54843921) (leaf 737863646672391243276268879882)) (.fork (leaf 132506252353737) (leaf 137997098901595))))) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (.fork (leaf 72020360585219) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 70927023824991) (leaf 62129454243913)) (.fork (leaf 52480950366) (leaf 633)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 437468783299) (leaf 66528305913909))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 57432909)) (.fork (leaf 423642669853) (leaf 51129505521691)))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 62129856897071) (leaf 16408563441617887363))) (.fork (.fork (leaf 56515293) (leaf 1188490447982663666200514658400)) (.fork (leaf 54499815) (leaf 123709085573321)))) (.fork (.fork (leaf 931005867666333557036501762104) (.fork (leaf 7129) (leaf 85218258296859))) (.fork (.fork (leaf 4456903) (leaf 136904835899561)) (.fork (leaf 101715631349911) (leaf 657))))) (.fork (.fork (.fork (leaf 33538661785629) (.fork (leaf 53975463) (leaf 473711993635))) (.fork (.fork (leaf 4227381) (leaf 138003542139035)) (.fork (leaf 112705378295877) (leaf 56924943)))) (.fork (.fork (leaf 49259331630) (.fork (leaf 4407779) (leaf 95115071037483))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4473257) (leaf 58384767)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,118368613908542942973959,120129755602808163110930,984185451737702101558333459,120139825651574157971477,984185451792022408108281879,120139825651606370488345,7965368879938467618546880552,8151543455024211180292771898,15575365796859965,14183886583664702,293691324573691975853414862607587234384451833942,127596536662731886683,7824188272165554867971133540,7850784640197076709814669413,14383355602767979,127596536630518583411,116292382422731106390132,8451416384296620163979120759,8448998237509485726276882554,2520761214370643857659362973193361171407852240965775,8451416384296690532723298449,8427238163070387895835660434,559878120757257931113495510918467761,35851022341493411824233292908132866730332343,126803903128046244042,284473939940964259350765551810427064531,122368679916897112276,8151540208397254207411687637,122692978674097197270,8313575523995877288760840415,3347527697054273456135469600993,3822993396831870252159535780066,36775956707,38386766052,40534511845,43219194086,44830003431,49125495016,51273240809,53420986602,53957923051,54494859500,55568732397,56105668846,56642605295,57179541744,57716478193,58253414642,59327287539,59864223988,60401160437,62548906230,64696652023,66844397816,68992143609,170744811770,65205646988452064053429968933115,1895449268476,1901354979581,1907260625150,122296415765287768322,1363649007937712887266588346776527112797759328612246064916959511,69233787912823995730329813979434,127989809984170758444,70363060031578063471875343061302,15624128417435959,15575371702440248,1038482444534174224814395,8507328170868614942659023190,8451416384314775299976958295,303476245283290184458277212,35966588746435723092744390367478675448893791,14334971185566048,1761687081315,65232436786385990002377797505384,166412478611714281266924523848712408965774484396119318172035,146312696196,170726461830,145238757767,146312434056,307069923255141355973199612824554770826,65232467945002783868287072440719,64115557366208791591405985304977,281811021314179117142555161706762604946,329669071140211767414142190870798504341,144700641686,133426352535,37971087502987729356439623719227803,121467850038112489884,118260847290719539614,121467608145554379172,117432083801528930739,2463393257448241758764003238327989992810406324834753,1546346762942753162776418475827936876466628,64908623165520406446452809338982853,4377205961516552059888713082933560316358,559883588187146742138953175634088402,244597424051107799771622916636940866004,4586566354429101257452281882572462297575,252573684006177816238196290913606439400,8153984033592630577723019755,125910553069,63878578895476778484060454490607,148461097456,146850484721,145775432178,38052098294322123421338956091101683,307071221468006483743830806593305776628,150606221813,967166779398174318821544443,1840079802876,528804429267223776993705449226342911]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 403874662438702139185916969188059370199079589582796477342935226161282065087611136498203568716581178485309904717506032845262246723669546713424387393845560084167539425573067091552588272559046822043215607943384070024544548505658098854147204020607110164695088297280140710801716200525830543461736904734757954540585687164594917608095271032884802913598020518003180776718308437958302544956218815061597826097477652701932509005856894250689701899426592636913256161994782329344820442976154947655520790849646257899011895225498380415780760102643920367773140691108893288288165354061070320503412574362502502901931468766119570339126148047375475410565042941701362207954776331715825334959653968978656139642827498101275831983459128984435058087945689375164068541306635689483045789056698875625443584881274234128735946823176554312953696318724325654419625384758852580389259179082070767660107695373155246669284506379681600825550354853668918067097670514909758324941584383536932778170391455910119573215941620426751291610867927097735032064514770426054272596283334250444859804702396351895291523358557365852442004761954479615273300255252112973510393808728390071897776579109216747574267628544271532728565228076545010900217681906063770665147329987186417317798968457985955919425986760555979529553295349499298674478194093960537074553748519881718522713945005813191600666334261535883878744537952394575153621329825559001240549490869465043310246404338335435919396005123597765330268681911145344150400971238476583774701962208801441018108523614314049786618325791713118384278474276891207141806109442992661658129795113812018847202212818536428531024920246795242971205520528926268703863793146440585212450537210106097516911016779777452172552780182105733028992363471323274668091409773078895384855737997861618627305229774997794263639224961727803915379531126317748087935638856198793384079331287079514275530888380987382656417069525342279092968033432164381337188536256350007121048400209870222293335339629698752950136809362347661423933731300479192976517294781542871467001807462929100987625041532965504452276736187526158887205741271636565236430221156409452990571263314098880905529158261872969563498370485244518666353568646478598219937522613775563827585647021529906971624481963595644522897266584974861968247498912896527530658744650321953956759965199565030504835909794403750479243274094086482609431622075238672754578002165529122156395060218057612872302610676984401423190151278584148209602481080471751812019723345857221405610960140405964144610393080306986542723571531096794543285846464812918832110747167451729948911936738625477285078342732599903102740202370508935116504114698263408725215936070423474091208107634555225770731277432159378093027225543831070207943628287608950592873385834269200140049173212035377696759744367381806660580728257428245353343428593915343180272540486260567742472892316173186806937605562200659132586518416679629593975400953332837865662607636127345640207202185995509272131963052389401164490402010489463216060863567913174607384287047922603760559358853207836794149626045765193506884886122583301120161395535305937931044463056253956723001578975033393719947231817586456031259688356386397144037424146144342517118090500247238)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [20317811505567605945190696984036569070893031815450300952,959924146214113622600290842,36206147532748063771022606091110640269759004,36445706319060404449300821814742605090624030,36565485712216574788439929676558587501056543,7356828727185507732824659269435200897831558848760349332001,1906829233628789268760224428599329563179497323753771557,3644632100508856551023087981094,20174131254309489109441752235308088125890412890625774131,69471743202997441995268015886902,89162127092199144606650601701643293897115918668345,166443439833707032866224140924596245444483104078324285149758,15324652449206850,15271869448294979,1797660381766,1803565961799,15320253865824840,309730488805485317272237347229064041050,20924676680011631832902557127866735406971905080929620585,1031704150026294503215724,69236481321630906087779769586287,1798198039153,1804105060978,14832005203464819,14831999297884788,311057201673539447808240220712296157816,150605697657,508478110615478563364207037696335569246205225532001812611635637157501717569790321571195404272194184909493,148997968576,126769088193474859714,122729011869162672835,68778280058022458118693470868175,133427401424,37078631791630172449036386361152209,1846523040466,1852427899604,68798059615363537617294771622623,121503641340619854560,1834710438625,15078319967539939,15126698479162084,306806014093868873628156406454549713856738530023,44136662709420156391219587728020213,20589403064082991154012231945250448887428264634657444624,15478992077165331,1028742545615871454319382,1022249291701925692150552,62070081862241035627806071176627704278155006677151148434880034771677821576020890253852168859613762353,170286705187007209466670502815578628074722152188298680505155,1898760146807521203432079016517943418373995423383598942158812857068904372754168747545443898538493842267,15223485031093084,903491480901466350785063431140413410432439760166409413345539789666,1818605889776042246361469268068533727859555,11403541431753609733926799771229843818296371359625128337935172511911182951837678422849456124314235176423369447629829086917112553917223845,62394450202196349989278771958789270825367346200123029588431033287899314943278874402278771876568905911522414049582380805624743,25151980588367353846827924534793128,168668389900968666360492027559800050745976938224490457076667,759614897908830123801755065243700565647927829606605462573256116206195872718,1395032113757450245243755493335406415737718273478858999198127057,303082239347012352869539428751481508818,1390571247226628880847233734066704707510384303670037798853448672,14682447462110179,90937089852088271714388882520258857779482170692646168242543430249583598,39025891684520515013292450950026224,94238890189033663861745140887931134051526627563395346083797030952506367]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 50072131535394361297225356172947501748188072275562123468144490884795654203523937279805924413105427677728332026774650507413031651563659058873115844253467324096700088096203133873747332610539349023957862396313286139109462019031856185865189183463719491524163363277985134119209591426732192870812239234587577319414775918160515200326811352540353619507618062117939957327261792977261693630176318945157035855538230175223544486279727072044611284156027035505915763380021942488062033308183421239270358072745070377548813594351753605554872379386178157512485912976058680756246444663080724638032243417697693983378248101811897783423273288466736293839760979967690640779894595107699784692376081909194465574440970940295031260284940904979014837813940015857664201020635191593113108274651476026265254448385165335343681898203325992091768072819658795593539784400809912852508782350599175163564981996910779510403990166752112179518613657540705086169647383077793751658460743827102169943080627808070744786560625637548022591496423184403236489400668846934446342630545296164852211117743941140959768695480249420218534698398650840138657013594414548672350287564403972715462244699794796289409593540678008311078735018342290482327291936479193203543800320066832582228584322713128575806705764524557303704293038487802782969296975152314251795685723158699656619047483948377228740611517574074299225019433849518426778316962321757767359496766484920469883521027143715261148507044887150506277272005609452413506729147851190954189958822566276833322666784314974260637524299808851440297479758622087653617834353870078453397735327202908465666655452281899116716586338341903273439182675951793429620755551183151819871235576804118087344674465807654363537504799732313386583900109219916255778289102876406365034762262293421369499960214633545437363381331828855956226430895305717355957384614728785798867393387910506796334014424198799413518169106625788633561497612519417686372620618382242833507514482237761717846614315230955888760933429364785163503203195884744808626631877325261167807267223116839303489691061940790928147234867359712890436983560839365461294538133185891871710288580847691109190058630717506077594562392795879794781754581728400020583359577175339296377206121453239363851143955090080747310186232752219244688520934736983303607407689060299953050846601008403025509228477383053491188410681366152723079276018486706411291085129408207666744755692975366363506975264317432915311750098367867626444743476681121050393745102607605249400212423394917086487100281689491079412189800299241418329926801178323137295448606743964750439767540767772369388743637441090823418454064429213391285759218906594026128023974019111607974228119682311390539127382997617476162134148132845892598969124497689319082499994315515656869626648017779743387855459392735959837361988725911952184946565362647363691785896372298869450696117783760722298196728304041073982752549258820)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [93349228405067553192398705231561427944952463548869814597770494520333320,321692323872509076782742176863010034697,221991379978436481854760193775177634831,124842096953944927827027016758514888183880559459072277993761308109308247497619953358738471,124566241661439956209635158663450640994802677021831512616328701066566814907383894107955562736786958415658914889,44055691537003017866827342471763019,417602706449460565368843880114914544021567055619680564903790594899545968112347884721254,8451718616184010128357430376,134473048839004391865198345694923741438059707110507,1186378260893210582232995022898387969622278193294305265284324640770603153884477057173847351813971891379890125525683874007606504980208753343715186424429154017232975164249649341326773025762273498623]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 787768033876946826949676986880712829307171613152122785622338719043667413611030161406194955708250396788745987288470005248061107440457994310951269948887953988740051635012514466636476268507572346844832355289272926242713382564544660613222428798455667329082604262281617366852796364566427016490948204465685195468787746676803029656522986012009367562226401774361403783438680862593297160373864026646858816343947298299076472152385200157977780242083816184854378346824097035558998985638200069964302934360148545134714245938550797336177920787660435559929433596780788470124956869412349938428434132250811631240679948566050384957310473255462094558355468161599095018209391726699846865108390585744995607459915866005373567523635893767958786673668290866841364768600550172511480627372554331843293482040178450666954403460056207733987138045966706227624123083618260462350831461347772580199340936852274651475652509332846860912062077122247620729153252037607602927332775218429689918223466602685249793585469946793338554655925623802779554398818172312339014604385364505414299265892436802967117439399673010437167458853759586504625971785733514674706602344654815006610985930895354453835562206460833671768759912722429335232071183513268918037614032838778700839795548915925613741502153861136903513662321604344363930787368118418835963836542794332206529898799449860069911309174757583656097870418460156531427767136583662472778116261764361303998893651357500610796304036449834047874101597848113121953087075399517029646608523814689537968269554096877341753596190940874552078998767238451194651602737694044498248480107091892625496687564644399041292060877111355336192452543617346573165966773057790896537800669011939695889565886279279961153585391743037037874988302320472714162054736304263922475314407595487592208961768731796505492858883886199427053464084842241562544068256289463697507255348533689983922256187484676709222192924126478913949402435450558389719298499159025997798529649933117415943443074646312758625801844463708568100114439518648114689478183786536589510163719023735066980248717809021775592950164148594373978603808942048016273310552140120021507890012894686090829481169552118965402656479094627852246156270680346035460513225632092115004368098529880869747802555187545930078023038794521047409434292120219999517698612978319725139720012430307632250302484413842023388213650595347241449508803785373818183521317271845647887332762045785839099218913875767502141345575516560711023474556914253975239346912428877735434012269410370122085320241401249005069775868121851298145352826225410032208075600490218964658620588775690642795920905015054559475814981397924380382830563006835369674714676620685878721049953339422604885576381295839406735909062377)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [51356984942749569239898646622200384061526567188749253907137442470399172812996039550899368011767400853494191501217825313724343048353659298702951255741972,249914984625687904230979151188438193712,1856181646308898273071817319308153621291080872797565578307448248726486480599770230181016952699918915131,281811021314183953288591506789509633625,93547390294870794842073838645457079940758870955613,337644682622688423273093138116352284254,410635624274512356163182456684632584656097220677034061904762403273893446983070680979071,121467801659600868992,1101603216089123978159704847960623535298879574400046726,757024099358192247639132604437446809519000308685437454733993744008,2392472315088073686673175466479656153685434900766922276542269235949482129015109419197982125051260504726771168122998250515349779998104568619324476381999506146209544350161314072008882421439848505050955148789816139292340125273214261236,1363649007937712887266588346776527112797758590706408139759130613,15149702067490856349535344965001252752280155445563866162924684445945672115773887652837609735553621554206712,15474204284393465,15421421283809274,505143635741938322477966506151670716412,37092567843934239119092253013626291119986687]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 27849986388683521620602730829560536874743917579603572538358614862033369225349711860234030186769636299067862842686542982860234453365693360876767381672611969137345953586407484804144466344806283607698988116444293736807834415333853260729530028548590229096125257636249153323902765981482956679871808475107487390946823134629360410538051992914602456599871443442406750045319607992137225274706820578010457731702501563043380688065261029929493910369936834569424646650530692184613502010886838158854339460959493049643160890855028427370077988624716616186335298560358578751466620471688687264563221269293890287903292453203266407431495998424052164587083315553015904178029528238453896237697622605954973997387885233647293161087547829221174074079075859877876848153360626301907556330921507884387436636112038061672306481659434405917289115950160593504363332666912314096349322028362189218044064529763128879901724379451725442961086419568299014948722133869376016126840512222387018519755174631674743173590198531028803646299237212769586911006470221196068121420646903595945946343916084364765907452242311437386804559804069834747655838535171948556716246117188155300565689052842022682635470336639972665826482389042835499564869622337307935222404031751032996975782298298394277137379307127915793697925964999609918952903200688841964980241520757592751498010904196238151237516499101637935046958864676219417294217397193141461386463886842812656929481710707169558028695340016599937257854301424230597544981261735000022570551773639458871238107543098913359986425253523809707674129380495041429255084590840099006116254184562978817625407763480532294831279904352157216960898038652792854668267248782003680093943059633666821131902666176815401836962953598151112337864834689568020120450330143218793470871623432296903382487171893188880117846049670784256089200890965756171223077865506612165299734335699465992921186555477378982590354423654833155711224534391095336774475359021862220151798109305522580379861939618947712507646325937400148620893796504370458841332292069969435780784251265305437690919318525794760569298786537734987027185945132414966877859134650190862141463348990830779033139837101544787107786663330663236080406560330393111248507768185865500322518991341877638735517138196536481276327921654818025307193226431484727458023451021593469445071866646087482837373572995747691012671539957095468998528532637904711545840130776185990169816840839428580279207544057476617213055272089608360891785318054734939244355890988148202556286704917996487660181501050720369736076654515924931099594719585389603167669071752854731738866938643851620221901043562226603253919703020437705963748970729349195866965627168395163123995426094223261939649043928643000519828300541863633310621362393290020091107077149016136363626088636755525239345)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [20786951316684110793307007676189900445904370156435052556,309838915647583138403764465936823521795236960280,15623744308811803,125940452402005907485,148459788318,123125328636371277894,145776220246,721436678945659073170893001800667029246266930610051163,15406820519046593717317685242552138360219570962633598418597079612677186649416474266781033754391837976926302,6269163201019234526354815261499070320010365453664368993777915248089054844476746405255188894593089333929044754659271634292146297317453015368404670854,15131114779875719,69235813989854400959545846602135,567185007398778506051506683612305816,124547839918637755960089860916027647312713721088127503785239486935111155284025845786551413874407822647799945630,166466546995960232461711263698740542633282470004702451079613,119089606531404503486,68144427271964525685552381041091,34123388372271107237196531703777603197629457727761533089925786101498173488251692834121907282429255985453879892443,64907355517322089671424339678337500,231291298251020695890207448851042498644792790158566936401218156219254131012384461658876892009022547869524108873231791123452192865589103419653559720238054351597669030399]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1187068093142478431094327013073543047530538521669466622668407434898051381267309363252829500757834861698756285644413541604438644532667056842699389179665967777338501096082415546588795805832559716926453764435660971833778627133621723380953933945570465204458752654022613883657266778151162258004713743071073602045437118789557808127971668070586139176374769665470781368914468811232155742495009519960797618830204342216477094062264703408892792883653907709482325416575235975085544757095722188751999996884723763712310905280918062089126694891379588020680855275530896222995566416866101005012028251490078518082333757498029910167601473687926152172975161547769467899537409202500627660804518484880599913206060535034325339838935047022514686044584210333502559302393650786357316202679512522410123632376478055953733835799073701015686963286965172508998092193013383501785409185857272160042225356765897087145020779166206664469784266200461657324978307834745631835260522717578357039912229354040342133123395147901503621514629947692078544781269088884315784648121360614447910788919260817610303151884672814046249899865163244264330713097861020880401927048952934348223888588975120008555376883801476118873425393088332169602750967466094170847443555789699589008300378637232931787946026388382701802631065474071951879768690730902376546423318279688642345463469565749381442432405229523727494341480260730652819555913080116349146387288398853526427403819178623101685955120946138751458298334215474758417729964855028898874438842191444769832707599368755643545287985196291735654382779467587820304068502046287907152075981977615204805196404677599339804189783469026367043919323653276030003022789306686271478675309909487787676623808696408385361134081584805692857866130241964935367443816093971353538077500518950409581073962798211180234509036662892714486027675026937888105790750707665413741080915137536623682398295084772217811333419545290802950246682685572486034216248283393504734614425717210727925803657820335820404021121440358597646849041727132805613673100252181915621598395466066262450590343878834059893034403537998836476532962832653099198939851928328011890629938169344133163345545083256938437202730638029447987102980077468154657289403787619328453445697553506931117093599437186944779023900813218812531089634666314416756514260153961458829292608348361129608817242790211493154353105237547453847197929098578783938489699646618839566619814161096671327121468082662576884722627889173678214161002019312762506483034915759185134844577033860432219391581557921500662715803446034393463760388205762908985559290307404293582094928467791609950135540489366345236332274865511575072709552174357834949416799157996916876990777334725643750490943650137283363259188918675997923775356218202741797261933041183815165841860640365182448205911863835994785925171796)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [765278711061857269608765057907229321725011690778309723276644789703914774799368938019069133778624830106718551034044529030965144399167073678367322,126764729727234611832,15814508742990576089702503368545095176169033852481508224869387524552617347297779185873837351972279821015684,38682501290526603175637321275183071092644490,4721985020816235739213540194724495858318,28945583494451855904220554239273740573620414533135910921624910238211130104989690152324383283855,52325821684317940265685506871038965068172083602793684664744789649653688422224894639,3533396426575448058834717316399511423142121095812029719552634369097634761874597695583427250,1544543071196068588884867125147094755274978732817128117,221997789259465972898250749747359193783,777065233178085046271644324599695083364378630752971100546504897764742404811,427196129710560897276319486232565644449640225483650316838276926098126110634360099314388,91516820963764340219363510367627226251833008894380328073685664012704481,20251964280045415515435921008190887160953327632993327842,88066000847858773580431274631656733483131696585443,3268289863133344097525284805348,567164517003175083675500926750268135,360903981682213478545004574746574330600,730416145139295392617681729139864373028979547398478569,171414622106772220261703804019724739506999586304018442623748,40323965899154221920425075032333063,172547459373851104059253852293584355296214815903482654071571,125911407380,70581075010332554258768285506328,57004139461467950948881932758473788029012697029498,15205846608314611963042802345359507713924830443189736559720844027470345576705069386681662401958561921997710,170286705187007209466670502004143540241854773528434598124452,124710837602596232101,1051739546661867618933673,8480437402727610269727562666,567179788214572678761046820105853874,147386047411,1388946821476132716454497908050422164345243938527101592856622846540538860541802948815407174153216840188572704014057550146710603833131949191329123701726178,15203593740068085444346906850101031055499566308373601185542237955737882455873348473572913005452576105274344,3693336544184605674,6269163201018734752635003354376022603571295770855913253082274117254506892245918646596024441426284539356116610993689520475140199138436641998283840503,4808869743661815528643491781896866358260007582252379987228455152872624972236908683022808201477908077707868435136413415471392594943]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2263527036210096902524756613132726753467098951424201574939489128200815851529091602886807593647185380146616694085538290355391675816018172893870903811638645897661387015598439314178098857882940235122753971319078991325027861952162244161415696483005627106914775338961738890279538280463979482933986694231039961270681746250105684458043674850361215890184534456663358304932149922998154146980251062971166322914776506995634808452286961134511382345266478840718134417123987682403879678310292280131695987974975371850624272160090523003689146039880723305265813221306445190539785189213659786669887643750006721697520541533455016972465658330315936498802610838958445726312109163997266148743972097351697778208792375955330782035320186458826678447759108063783195360678548434076789814803089093508341242712131526433678407928292775644274001131800683412246521805592500450689724337983842616177271036283118617728136498883451517514148615398371241712751045705058189648411263923105058213131093541520042756276514290747557856712070387270770673359845005037212775799728843299578785065741738167559649784861033626279013254600783544305270494636952539426787463914953455833313611454950341619487062148206551626060016698908302258908570598429561213975942861810076727560933500996155359891896039958831186499364920137802035668780394346386480861577298405548429627257000352293613037613752453197711316232123845323833559821547576789672743635380293575846114707251930645850780817081569955783627041781660930584170839113105576515272401546443254282053374526204127510039339217562153504875674353606447269354532765196644011332306629203960397658635806117655636839520860964663873642309168546913493574108691947006661574369275509719875840816647841659446217071380816240454324815170641560387182868508699685510828632250411940312298768396960992847707496353558739269942061188741613496826403768129570641108907745109315917006201301715183038913708235841914782637210028504793518758642064468805662317819184119456643277006741731337586517898475854520472598885479680289651669182575882760972106363034529544471959637340063957276695637936186431659366478126482601295467901173885533258049963709418337236831572853673428226953533594673849584730454756655881417260309229000261665409932520379903809736456689967704133619653768111180221378405250921699398634308715610441261584069040633556412915138124644457315876371101418554603152494301801375887229447846714341430922706581505752890480971278081067607290007196930850255143517242969237036266252906617590453664408710689512839615872542877960064748966285495491186098079860524275459895650991699668094055828057615735837721478113917994204749416008825370641651786861602448189715727286833680289997960788936198761054576157638885445123041948114782403084788412249336170528825040999991411894505406167202398214552544244922403312784122054304)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [37808897559263344393583660550429723,1381733068419945430461196097402779358891710642227574595229752356,124300598309,431322805978448249369472328662049734270278454078616909125077437633988618392895226125435,1067903541572692034583264044475599655879561876514570370354241984436053790987191204606865110818916766621403972476073,71665793549899305962838846783398014799633194799497579585625501528561073955181658250179875803029437805496370144027118509275,122688937181,225985959985051634747715398348646784223,765278711061918277142921784850960732423140314168013793185780669932745952694915332672752550609507975333119005163214648561291539651345097313852771,3307929333751311697785712352613,1051739511868956834995559,465487007996747841508577504632874462407737085380012928372142708186203122770560459313163229959481972129570160510377335,20696920476498197256844106141306684036516062907240074640525611503413439183783436246205088395839618476863097306793780922112860768523470524957957558,8395782775021833177557900727,777173561577476619010719713151500670755537002148198241094073624161864326589,316886800124171880107262979410813954474671971782,21332293111556207734601726883917981499227096578043289031,68798139404467632182838824672716,15025548778315213,28167038835300035021016798190481366345284733127010968183725015077384334489140155839878317939107795716512117646816856717672378551092576903727781686568138492967916357023406353665090493951]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 435839605501149695601381458823670007534006457917573499803377479466074974525701734660147498538686504177341161054960698487917119553266405115672113415409493893489433086161741751431819972352723753125834104050446715308329865045093925874647844208409618557808389570668456108646799531426723907395970101490674886478507548280313513560898989533119251694033760516700846739049475852288522118440938726311878206286469654399423745249080575309534735742226683908272763596560640044104735856439141380426173684071642083243672101789837646544458196189085271573426409746480587018313177889438089311349094754961814340630806056948567081361710962048677993518296357672269401907116368834613321159663748558099511449776747223208766257876602772226782606282362689027801414826038000410862896914610337815536368149776113433751749818791018790018021535269081217231828786516235926923585975832689752261850067376563684832541853745550888105376377007512980544286679062638082016438603184157050735589858737717425324963818581754353685392806111313712268850746929868388960983365296841886913065843122031846915110801658802072908945822774904723303375479550656750917290409969329857379129007416256478550282287547595880924629078478740695722927624497000821297292261527124152951928924887607340803175216674763431404345090781117360773578029960298708772616541686516970808010921125393785296599249136479037564819397049040968230453449754258412910080777124773124300663942646266091535952654585609838708101962833616976069478463012754369028470476076390656595944841524160126914974786802822126214313262231626066810218002071786905454876043338847821980460333408137358160570314165058171918610933456881443740139200498651722815529656519746177917069683188712096541270091167425184199553243938734413270273521798869615685947281714279784194169437774772510152720252346590056778917876473212579424418726101206934660188286462610999817746966984610692615801572238622390404454730212461099234999251665562505423885552812678885305797942974423713337391054684847163109232639170574548645768851275544574258923336180222314095303375433771234160161343115767118146501259735816542268772547267616252346004285082191580360368614726881754421632366150832685021884711281405900570490738096783605017985775655590700382235196706006157945421337688802009793455436814748723427880621146716854566131390946411205619162787368447129182342529172547478425480510481780589213178459988962940899196558798426274041574253200662989396947060007547301168896361168268531220250538844941507279060365841147028236923915052643086563397312201497292801732382841063873080492723705100783677100078523908841837749072145370722812931441920564609987164539640186007310525700655886562748597723633309547972966321132668922559833664711035425095450251823511703449546196624246200491428443581449696)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [93417811408918123731538703357816079312135216159461636142168553430653659033126091066780900119461038815045677345802154661250079439109973188139,126332331384838102655,417602706449460565341880642237610354806320416483746648691755179511598654055356173033093,231849002254208104281469168778100181170771984716321652188151839909379881511047910071823286731972259,15175076990787236,995358191357626127556261,15570967213481639,576414167304315092601760240004046511,11378252361532479213195246862749058205011882485291397841776291878034805687011053791888736454359488440460923559525969287264735983020667659597652631174860873715,20696920476907055143479571151324092991012861431409918212670005372158052523779126472131854578447145073411113398657478979714716497834437734723624959]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1108645007924130118883005796716337512441391902668287914755609998212366317722875281887215465026979352063927306688616908100587962043422033178284799981365568403996498272530419713225064556447408385452693466574376968155096521820933219583528288115525871318635556919281818170906519571324757134214405896909830956535537146402958875602268359745323168716481536901784856064199319034829002104420164251236459353914307360753096771224803188275985909989300867331232420259406704634337498455221280343788997136315856010214252185571833927794343430759525866581049549154707402803043037390851363824339210712456090498022039410690327990811305718719488103169335137957395407965482633271021585369889804449274377351555631529770685031967969616753805408620815966588897148486264761728395615386156441195969047279962673957219007610198304740809811920341537155045758551156508122000016513955321529299279034665556302361287393207623817437143107899032059979073684252091171441949888042533141229309436089567050437169889713916065749948794089425940943099055133023638977692880943686010098178980115574732564973952772741063889805697479120530188495479822993619607505092604171392004776759493590709025713847559232833894963512657277753180798454819540651509672111805526094630099767479326590250550212045643815350783049154155191847289514570334419850849716451861838320963636871404029770865032883053093715092873193408940328606752393158637699796347266697326235699942641046746331918156525023332790129850586271821010480697105704367326335292400929222779510709096371690064212130723030456022535207107587435901750950116591290075003160159971932083969732349004830411576865186246133629275444854743723823614954954897887987613666498320639176926597473895932077903718671290802747446026195033723276423523800064946985169048784863175441862782635950746779136565774387731711894402702603470153568719609006495131705745468461974214206061936424207076582475999794447337818223152375454489150110830782379767704238583810082300196799817919269635630810144574798850525845239508732130786793305933837095781196080998212090796154932807513368003079680360516972519706290291446215908244296415849043566137987941965242558287781837687265382781794519810107704373506024356813010363976681905918467847294636388772908491256142844872552104463875285132608715379990355825113115817273676563914854134886552936834923092516192093039294323927421511698197416130200072342116718808540770582829617703163001783617223941069846251505770395056358463106588740910003588476890613839281222351110848377125488696198712591372911514690541515763790481852250036856820962666435436193886200968831812792323116539499276723032208081601850933351432209179228360466135055164851786624884765548990598284953425828969286492334563974138508671599657521698061298364914611287753076)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1388946821476132716454497908050422144166489561192797588107457504642920616053159438614924674403132691068646720602850539371059698391785838567017040473858061,233317493078816332526742552324512936804868554555944898791445811426500348547610546803176169188630573,5070913132336882697309108838553,17228848493038744660099527828258672720603938039553456474163299961731653832,73925354284331321943031863843385647402259733153454100823154919,38772063346358718426553508267587662937786901140694474375714804671777750891094853362466654526800494979936795520720504862476042579222810,1880715395285499048093025802661211298766702200702757380455697266114802676944420570152368668781086712115,4732917888959660428536954827876870065104760200802164086153046687142983181873333791802031075301339480693476642146217164370471297336,20589403073717081877777411223395738534392073087346188604,1041998045708973755408702,8536047980341835442569945407,69927305056879083593766737879361,567185364604944872810489328535150916,15406820519046593676041070870128690007182074139271417311990508994830630695036089730483275697552659569975650,3421001375257996683927604628526927590132026954951281699792428483315000634436037750571049328,1880715395391429892094857283951256104392343034579030433592591430033035973515147672178098194029603201410,113045989613383809704323,2103130919560810474046959693700367019026398186913360291913593149038988,52766249959392785450469729637024082782141160453238249573308715009422857459146602652410153136976953293312020100733137527241398447549354251430768095844525102083910729556140543]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 374603738166418103315713473385944257080245077279230087477668886728316948377524264286564394023510223867584473488477311359830287042963795142991430490485599874915064723065818875606827077820355488965315761895556422739217455607940066981146940921858841162185855857243069552435800009592848143226415882879193432265890635403098935566900080009123498407135343400866104799637850993139437947012081714948538609372215366436782054374579275567203023927774354890472284485828987787251013596518060407760773101587069088119627575439097429621648969194435415436062061798315415933882445555488569653757287898866784921637310004009549125546197692966560543255080735549402421541901643258472843082174240001885798335435047250717840153229140027160561922120538357085778391408946918355115154252911611605371336319711164039138096783215021987183920242812897904808247898030685702663426216692548548344552923529224023320818094608492196020108326389223111020512793567298491265196365388810987914680693424122376555736717628773133389488827348425701595364006611874932474039188852003681938308197582930311535813140467078180443172464066110418802869431288207115789433427325654447431786138185840419767831140642862654550872158377860127872068864432874964736033000515863430351814903323736830049113219552488177513196328458777952367352512503781728097293054178833615543924098841660965775100306842450400747133697339787880644025239380070335874574700117569708991373060374272219017966433506255336824009812968454305941725512984735746323571554201314530006635446513322972616941624626902135820581940617612808213856717589909236639958441964011126048566979191509352887160617516002551653519882181185830438144862063535054208410727646611062449465545993698361553434936331674693863350884521432235010149168307796523193791643832545810385980050694265609156680488924677003818755521871104635518573313280664396429505772876946667019938512244649238924939439197353781569009961875314425039439449056960077957281539796770456284393028768863763757038808760447683381426833877476247469134292812020652194264385698618662591261742019033878890964199667090173640600836502438282392811869531023961032947050769075107338921322843569064417506223423487344828710131210689680754375498846095377490653924289992322896919828765237295462259612121356152424582898216137518771154196066143847149254723452896577316671701617930170388183681345770965079135094893636524510111139944104884733186534063049592591134322557040990647621519565588849767262846518373350746271895674914209207240929409024417100586183647311723690106061203593839271069294170313580187374358027903044239894797674932512887917092303933058988630497151972074265672907204266836416596079667346548370957648422612102415229078858490435458453962506674724653615494264109720007585592086848897295231466642063719632783723331025110464)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [156517474458303209121830243986759581312872513083220066260217737759836896076650,199394179373058743697148950166381142893,20696920476498197264291314900672765734292411225926840128115676412625918031530967918660950669105437063543295314385912376652718882686989959306519511,2480544850159126729281584974517206293915761373357023,2595929708784712773004314733823456865997830188442621,8262800935296587160455750655]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 17079931223986440404263856128600231298776223517723802662183191343861857300376207459811929153229225815403297201070129772068978412446024352818853830218982398860642954755278941505896717155845185655032639807210722657168204848943601455612417322342281439161417102726173302765255923854916113433108776692926040241344878600143671681582824415242539778109553271567503227298132888734063472110496633942985910501659795476611200522169255256309769455940220652723965668921639282968171333497194765503335632038877360822427013874485355195719719261768592085200180901409881497733609451754208841019577647885861801482923715622471948540060170480964890514986560195691143917339841517467765537250502424436685338077084328015767877546274668397993404699053830225522759023693735616002958799863236906792700722622318860166728556354778597601568223152169623971483630006474453224925279782870289400455505865378825467631024097185177752474944987513420530557388864537916445187992648355961162996834510030622430555568581320278328351270933527010310783601632652632376542454986164930185587883677602607871248238034426364936079368190950046335450356018507600169242756675623910821971996397758942425363610665404755406053277704498841971851120080490093444495548778704678181090219577873522538228368225796030401177292480437008584432570054952031367623448189169728866947442883442949568279975648116791281072906484314126930075527762204072065799071992991267648589619842650201761640929039336204440225476641442313295026479833576393879988714105826393599540645303308779556431194987062975317932628624092364183379785181290760499143119025210906045739021701332352303101656440618299832376256428325712587003238167646196328596289065720516754050958143580255888800382009595850585368555289054895084035202476254923735564842937125762778462467260018363267037065681638407890581351522929580535197974335763782957024067353747215078906271477633570066232600595658129014602252158797998478024619427554451871366441288098877429405614990584958116182583653248173804097046255124714209124772767270944133337051767712238343200452784434421667274489079472004800307084075786513048746150382484434863331984408083263594252539190291429662315041583876853591598919344300401844855593528595464823094140181835311940175206864725681892381365839194775091623844331116886959682064311488551109855067811886079423755110145723056194072634586403983397422314231091002861073550459875731722112190643453597156182439604397530934315158550855453808227092681186049012751965418653095370390731938272251190838849640882381256889383797347300613075176841409927950037612074754888105473718586862808172547819126459963664509747292348009323315880585058832071021839913941345829935514925003229399903778879683509471419984488930510098)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2526479550353783844829602800452175391804609492899566028860865709449625092000409010006731881420238942344349448875519179083764783592348695241825,166441931260024520702115997383968638224296650728397904913509,166412478611714281266924523848712408965774358249149995000934,20180121949520908480503469139437392169987982558119437430,2462637217579070673532466121834607141672351533474952,148458742921,69927305056287634861903425381538,166443475935720478214188026392018983202106255619169961747643,730416145005420137376698494945947303714536061382436067,122296565148254545162,1942505194881929149720927256790182943135088284353451310675135829008931434832047599278246299244251161885,125106908229814887715,21659656675226123049705172145293714276809617068890369752220145184503038254836658198622317704883030841772790877814606784620101190016086341832516956,1876591486301,28233801056035050522041889996326597158475248513987220545130543499363717096106254664907046560321294930466625592644282484990525222053007114570382643695118325479745001,572681748346290966598018158214358515,69451935860136988395560926029303,127161046494980154873,95773270533795229396139142081159688395097555221004746798862859541685759]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 10851618894202104048932107292199943914953932437009924456289151004720934400810135756713617567702965447230538881277696632258173920783699437537016622550423643381179802385490726733634053324191503859708930618795729142394823777868485697275935323730489789612065863639595248855635964010368945625387946293446353057203088446468365746480785935074234243198446477540175812790035889875470178805732206509560745114594473220182446464645802409401292028057005438660703888477633867073317947472005549112531716851834036677695726895886157694825070587354083019924821178644388619481412210524010107458450412481940403357756545698237763186002679218958282405618836554021847334567273697793882915233496993153465329316872483580787650929011545897202916790131966596163704465289478341721910095878395617774721637344491892653403870533439091649536904306671820278247013725315369471590700720404957431264849500307487324759570676720232125022260801237567836128575878305816058000349991018078223264597093452301676335730004208225294474242217615757606011110513687770510917384241375648858695507691821168727965067430574676356150499842787755257509174895922795612242613498216630028708409287455731235257803920812674908774968150434601292190562725035551455564482817047397190489988816702558006411292160592801282200281426631797672932326424133716505091686619737496875077292693127691081433553684517553981675345039947587412898106748424724550081013689422014067704825666125224686911356821826835581588158067866898975003988553556653478408679448868768431991109178692862399699762725351094412967665008745366416106046898890021165209337292280183015192206055819004358744684519764248358889007099386023372374338055200082721553783225744126877999939078733449111506537980276567425328726990972369866058640110209155030905351109376922699243567209109235760345193891202564542096751021952664172176368463701876851814111321545374914137367622473871571629800936181477216883087081700286186430076116470617794628786635329157731556013756743336981227565335917422145279864605710506499464973383491312601765122264704283107401595706530619334309801733072657986895058916844591222758570267511398788182961610055355083357384030454595191666020662297627313057350631840971503066615660577347277792455240118526205418254045383194302025985734971536903298316224422712774344406460982842472995426740931978305097785495857048784157962811954572324699370441190280975812477879153846531681955887310708174676964896985481731682522816705824746415006639679183655798167070398950169550906118106870555737216225759459559183372555658933278462675816241369263629699711615307575647563323713614663855069324453634640692827047347949031498236238315139469207547876630157393646557382447403245314571148566920898642529408388657483885017240628980809929476649257176140557769684790539130484645507277911952337551884342026612734165537)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1051739115552189626394160,431323961569023170089977037769903275927472477391879910938740056358414361791500006991489,8398524109233535368553408130,8345329897430965788102207107,126372767029025154692,297674348734314108140807616336554097478564161157,299636857867927768857386082856496904557421504134,11403541431752700650822595324046536451439673990445500334784784096706975457457258438227252819628889236868172829345104492381438536266655546,305740289611161949215212099532488091452,52651709655859675020773603903938779053780026240048041705879217989780177377474029398,287925457635934202927009671628011524923245113648986,19322383304432904974099893587598576388446033112893078382428,28766424696888033303263987500031478008413400877651349681121618863841077288123068013209261188972,38682441475266792854423040603865357403105142,3376374749516221640143368616273199716716977228782374376636624129465036701846392615640508291,4692738435204877347167925724912043534217,1051738754028333201696659,128386126751916304278,70580990671228353688033663231896,578199019349436439635096395136182177,4692738435204877347167925724912848840610,15913002812455439175554192206468409567934278343102116509041796671980326661586537720548662492887279031134140,39398761655192643672094375129412899648694821606226624430754845347445412228828795085557211959393269918541470820591539619393127435839446,21659674090737013285585298711320847611490117423454431875160965273321764396715168533908068204810924855650571220121685831461163930662347967925430271]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 988860253114972139394854707667441720124121744564267553910952223919056444148346207487434912065793685098597493464831115332066206514201605209387669776774376043775117482590220981450597352104989706582474665223644212552618408345508157867905500244074987357006557019461810932388582850654446927279483811259692710520279883177662005178018326973806965703791296850971026136284632381876242347862749024177783816450919595226631534127426085706561656431497522952570196996961482846067796721823524511579445283211659262578465160955627582286891614166674311960354495311847514481701308600860029192083759632452569735086315204775887572430239907425585861924337173395228089260334374224764571490951092387035700039177247169504367004062714158226652953186863436150631873934093369502294095195870019097219085873179493812706099662828109360842843309665169725433316335818612316513417218060261141591308295800947597756321174277686226900064507845814989778020689817019021766243021219663457029380152260408294282695338504203833808252304413459530723751724842049391532400867369979486494402173568922274360831278588605913325687657270875938056007795567217133625129641378502635665093780152138436062098825204657401487816059992276482053653070056077228989918867803442614006764525548678559849389480251520487625036578603197654856815000579205224812947916433323239087600638101560227314421016138535162327174949552448593753566014198604749616888432741999211055263449589591545296726736214673981702893302263965209947286271914051359120923280647080470264899227575776396615287357042065219842408000075484043463317629268370176662325851289313893964582875699634903531301173427126083561443545309610069387647069362979599982844250100367287947297571443764217608706422623076488554474161768331381871736176244720488722025487883510077887102294736544397555150666425155244587920901257088700608960050330174317092263091378291017866857551487245927557891444966266862421273842027285387461168093609027903444834588833576608464154829358203473441207694038444038857167634068928361053138659010157900029577912585636401956192769538408456097598133876580746039149422798866354902412673558087706754022609863545573826842892875283019263513062473104366928627729037627177203868373742519463087129784298687957645730960530808013629841681851189199144573480965225370047936624973582094297807870302704070179153109918752267548747338832733604470499466798981080771181517444857229099690559865283768456595302497185661333302667055988250887316768130680234169349251801588659802057541971354532980394933039608130714515610855137589659355015722081785666920344525675005893756459040521919575823795286404768013337178696404661661557116174553464903143840743646914875286448279717181697036285038238482322045391624642045288952584018746631981938614358518615793458816527870722488873126760735100633700)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [323753444391390477054762662646911362080391432632502323025118642931635317549245944624277097143403841269411528077711316071481882006126438521,317867782465085173397868791913897940439136020610,8451413137669663191098042499,125911345285,5615722234840699230775587519193878472420836558218959693959,3383850172471559385082265905136680027889744763891815980027825465239703,20186103878532397761162535337291200418741127839771371683,124300732580,11174335218495864964936763749657674968936541382972193515278618241194,295239745488717767609483980853818479785140356032689,92450862637122166527465139530364288739949657598134,1886803859477779753957546047814508133087817173535595293130336897094506109910747273530206885528701675753,6222765247767064724042567783907934913034419231077000353872754133313091547080963,88066090088961162251426258051801054532022204377351,29577036354365492276781044783333016556111125589063520398513240554076790067576045803395993740222587423786207082273528768881025368699393879817491955767150059767539737518792085702178875749,2394612348603799199958092003101398622091640881579043178,10973488209642860067660533920958756952925889974877648623981594035005808,90989004122520579011121121537226811674958311467378,2069811582267871020694485798205271798866605078498844386942018592351413573810988797999797676403,364228025445248041377728328789708384634,15527370857261436,94858960734051872948859487319107372499902655679404701445602489200290177,424414304846078211800025271129877230570906239164266218686515366128871803176450582129041,165904001393457103936098408073164463991900363657732945979795,418833304224040806729254560148417011103961127996366865287365373632709336454540878358942,1041702896537121842112931,1041729071504341245634982,121503834854666348968,126764681347112184233,572763354057283750202980082289813936,123918058929422543282,302803760094849405763909044241155316969363483065,28481139322812554279428891398011276790043598819195537740396583309505161150760443159097146190306,312783712459073896198710844733083151339832289773,124314230557874661870,2003742097826665201880670036959400759306735,8451413137669733559842220528,3477201693603299310691651535727660041305429879185786490423203959696691604386659676692785663]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 403523923257108467494090556563697490486387951914184026105558222434039160090343873361394814765091135019893338237846202192583391279531244761412355134055488220703183374819370249463716347675085579052267190984822837807224331156632942627158866557219047420699747119675285769871876814091582923766994540598369847576259405343339030381695081134608507011990345801803814101640613868515526177496002738453897846440724526898135939880282516485871549425059819703028464094328441914031922236109484883165270424700119197128573151992572771892095837186368212332317625078710454965044417165218338637101931856672149779729995498177018335217903599532575716176276660188287074697029192707634154221479550533428178571252616417512709709950542350955741438523752115802154140551799817084873956180736834514557986486546544820239541708615136183688497501843265255216037558206064952352639762541579159890609528184963426035789099317982755917952440064216941313506219250737547030795554483588697718267511659285611510449800223990188552428901462326252805492979711707965314885900436776320876741071832556581944527154086945203233973052324796730273721442028856497092557409946730129791807801873017353386530758560492054608121013015316602733714871848382417187237005736689792744575801574677553067575063200701219483172413662842930905788851794236591492508431736267820900579810005514253231411275951754299856651350649068565095384991943226607146000026788523903531633920805223829070146089326296384289406389990593251191918090219241098282078874311151805086177270183583371190553989677238895842488136411787832638145253558588349597064926270624831099590957697921414461364798659469808718350798036698532699064751484307109541116834035884801638375217551112856383862385349261305834927223584291307378293975207636114317859320262447323750158056606908681927890996193010668725365853305688361209764111819901725207516731666734742224856812030340735935399234388717263338744184882722916212070520041535780177244870755722717545155139836644894809528805797082529291359654092813939973280613530159505479565534073389985429153260636907719999094309664786564078241782657888688415221294379398558284219527637806018882342381224515315900992839608798407989633561639443006866975816685675823888054068161448795292868930871259966770388769082484745249637273967303155286687290578005984324272036875438501353666252748922256599950193150619962105141748464896989805878177722584150101725637056718639529269565532203977329369732454743664386775098468812585040494988413777316044465922399518091859768783918663574945520863904289347994888938197933880311475963066993124773875294259896798228180155512913305793376801769108726534479954535096618223932648525695062198264979231372340281344898623997583685209650695879420878733937911739274720561020768514744406118864241947275005912727885368923970190749500139812156422350521285331794447570698845368366688620862687076946308291748077634104)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [424463096867042833602291710088562573428339941867854234097854422208285146796415861500416,244591987909763624186192053007472306689,121936281575574481419,2618704654810808321608190639501077474772907741214084436064460238786858967619877736440377811520034524573424408434322008298319896816334055516742,68800059097207241285037682960981,4736601158942535139664857735437189196415,4736606528769869814110629977566932478599,303082807363423605350829432214898616969,11169723505434981692346522228479515607033309461657437487382392842900,20696920476498197256844106141304220809663360965833244908428211891811333277569182567088299681591627407128278677436875076578733501588277479302343396,15740029462946242501978174684121113471837691597077744896962159564350804906157065083542421409534701972902745214746747434462720082449458403486135605658193586827226890701704648223728212630072539065223,6566499974613251585391922526145771032360704777280798749399051536857609355228148946863403486373483167662939698468130580327305860793437903461814327551523539491845283359726,585188368573305832178573932713394899042351678535335407555869413915537288548411106722092898756238013841874632468706173272894463]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1295733423351457324468519730215768459719029927784320031752849091894031391155646088264919516459610678817649184786748476523671539372454222865101527786868865663403829779754988971706942326502033497312046161903556332155330414589206284845204977906916367337197862944064871429537197165328355907953404074150786129154193944233896327549290518282861896030687126913122302846122567304950934625147648423039349206807435471647624010109270797563961801163590330701416411022623164344512086752848855682267903956477573294644364509682035853956351586234782269233072320765715912141127786845159674059842399692832971219609195899998116161843287978030689193240783028205647085411243496302463348414738882191909382193205280595692778355901323209115330287507022652609810265719549642010704061959592415409984436406393925845057804590432255282854361682624774743833547762583481041032278757715978526349969310272054835221240746059213201565720198888402162652893232515378953933561091087559593671171389305025957317208001024387632369214327972945851673450760869588673846939816750957421341551108100553066975555704310324716274788665677589218249300940573890634577428397111961586134079845858678628353833443102016828207100355626974274281579856251724736978075472199965656464180738296834964668662797452908658398654740265622971678545367632876561671817747933896346410133977122236435616392790360230431297314626599231975544679423492198986443387197610952994352187045801081667044255545998305808737116759377910159990179198246483246585633327623490517670606523864270657443057626191680095993457548291449567738768260194570677719755207370945384101748992578889818639409767958386326823737235050095049280255432529129421955556624274996027560631434869196257141317993186973202006659833863183985086859927729618917570276790588061869363969610240128251703549363787434019828958593358259774624646633848840960496232838343034139258217534415515000973122026420914464003771152477456103239841823998900404176568969968826682069875333821760687873643181493795321969538242407501193277520754557066673844766898014878393268160241477169142467082011383541094101890409128818250889367583180277943245776177319079931627189502970938977529094242302438302300634507258792451540570556323525714388043112157213277360291267668889956832037914794427040864491471639997774203301178987135794785813639080405244192905800696961024332718225580954920225237748441838112150167423937883199720760312766105553491945510483396451877120560987444909601288466233040967011790364350357657535308838071385436936095002529076927842238316570786346961607956619343372345079822153152727633913565409049980035909667105732459564623502693265132860709657796203283579815127164222524548722353339477777041406866502278874958388065911974492452968472691196250708992587582094061929738461539124637050888940966304)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1392033866180749591164867593267399469169882078911804240086033214930050712812049124273484006986987534803872005222884552594332389060026,69235813985132034476676201393596,20402613696,1870148251073,69235813985132070505473220357571,70581075010332608579074835459527,225985960004830868458990729612585741768,15623750214069707,69235813991036703948119510986199,4736615763168766612058005986942802570714,4692738435204877347167925724912848842203,303082563865569638664074849975632408029,14730843690872286,69235815202176403069772645084640,69235818830280045900932190645731,4498792517521652513444419076240152014318,14590089022254575,15623756119846384,121900248380509007345,129132834290,329669233399475295934678516137870142966,244597423456874819511909412645270728183,46710271480,2430768025448128207149123294709526169539492895108607]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1605404269607374812286538379373346593297549180417446453666456191260014431631307435825967933059385388696177661889022293572308468358237089063709489052880365849653961450612188213254710324058986081965425035268312168030485609025765821416612700553836767409219896332184489181566147933213304785301666199835536263536640896414540280412276090836616884809911801500641528398034864601129044005485664548692290102750298635862242196974222702481698832388264294294590645912428124377486528139729251659947196156835439345502548450921562543106776603494313818633623209038806560112249140711895503131152728364583717317443520585500662045689012937082792779916069070042861672987879699157704003832398439997270523105554578422550036768623913792169066651555914384249024619942236828404533079571716519409116944799478260057775202082850790249176179936840226955154168111652444500502597399999188353001347981913856704584597130582917434720799287123872365447613601025188435568463142456270833453359459057742977381186389754324299322133000310469927709716803055886107266917024796229408805661699100011577201387684916068011947065344970500792198387690343846647979808995305211986065715744292517378098477667023157803694882100884926320945664000305420685512212454009356025479371942993352520204932310509209537861231527990771888204353398380781680878547149973550200086588952436695408361299966176403233042128276711286794116662989566208935322474311990803084645183555407847520790388089355279885079844267033394776277989257341887378982968402744317620190129802118652958255592247111316463594247405975923228766854051071989150256354807080411318723589778127823911356834343373816852242341611666209058851259502563787545859839212434088055454033919212923148117853037855610123104645932129513744845622589552226704946541095179642227487081586803680747599702094621692673914271104367199105455047251752084655423361479818755724917474055176352741458141998817303707140070695586080269934970284804056422145688034732187905768280860511531431258621184016788585147417047953234127898900939153241700116852097065299672463155848398286425952052037746893486438466747466700015332993396148148035721166031277464220960708497207488899480877568207747032096782138039292042167428409675412148869842783372627943004506726619898060290662105452256082521793272606150963854200162405033238033090583091910119755497770414176380740496152506424698632946365653444033549463053372364100989391127946316191847852266547199171329399134288521754787221997816078911131258838320360092688613813620413573040459078618808379955879401355614750899664483252960037707152562052264924904445906052120295777384537563156186116574287414036020735424187937659184268722543971862970217976926405429576867773017710689392607006012763926025843164777647894305525204727993539001611056370417059728062037771245475579527866266732464144873382664432685151196871966083041288260400)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1038482426519775446150695,1798197325360,576495316749756603471949587488779846,1845984669297,1038482372476579113152114,1845986111091,1857798712948,271180036934751020713509114522490384003,1031694024579704590020231,36843219267795362675362925625846765180792475,294727840996886766618170547903805557081420967584,294727710328457868977800577967956303282427768493,64551321932034152465048713408179,25151445798269497118827035401334453,2463369707861312110425965776609494076140656009522870,2463367968397736124991567964250965247118198108696253,528966688544052990357134410631982791,128386078372599279305,4337971620718603565688125337369,274454940333379726998613792,123918058931033354018,4912455596463784758257938607907,303467979844908465599131432,69235813991036703948121926905641,8451637449356935600889212714,150883199098559647361244460374883938091,38682441475266792854423040459743572257484588,29857420400348812579478538015911725,30506536735829361033118351235919662,37970849813664483375029323816415024,29857420399141067405525622757699377,36997413008230420575052420924682034,3644650234838908665829292257078,3644650234838872628229737819959,3644650234838908665822849806136,3723869935610413541557664493369,4991683760158784831759117463354,3723878398533908756920509673275,4516285765982939033117445467964,4516266421989107470946063888189,4753961791930654664802058645310,4753999269073784576075503775551,4753999269073820604872522739520,4753999269073820613670763245377,4991675297235325671585865281346,4575694797429831507103957069635,4753999269073820613668615761732,4912455596463820795851050594117,27585315112239720600590357585604422,36997383284371293782235699459927879,1762224025419,1774036627276,1810011369293,1810548305742,1834173509455,1881960853328,1894310391633,5486784809631421341623958744914,44785719597174923942692205560672083,44786076203709068153779755927023444,45435113311025921607346067968175957,4736716620114328340358944851130610757462,38803245693227757678421519636638503999549271,5397653126802873961831221800793,44218168734806821381909232891015003,7883151592712914041070694238,150606688095,45515886342906384077954306606968673,45029465118952888198867122942455651,4482841781572202090898263411151803002724,126332283006326484837,69235813992955435547764557426536,167520751251208171504611021495970068234395830183050615041898,124314472455802138475,8615846824533484254498008941,118693294010553806702,119053577582696935280,123125280256248852338,1363491687994654929818961409640063685964072425950558142163169141,36843219267795729181776880734129774940729209,554523564621893003380777224298442619,169678558849543701583584750770835398578653004526707535884157,124710789224084615038,125539504332078919552,125539552713275223938,4586521565253371375722615702271308935045,127125013299914682247,127989761602974461832,118296880485785022346,119053577583770808204,119089610778836283278,120710959421247795087,7991968198422224904444129169,2446561502400708388580451456533089154010647420317587,120674974607915560853,4453598765664926688139461968050586988439,165313915777686151290073775143538947799840319389674131009433,3049092192575986951805936803254530429005723,2967424424514961720574726897470906058256286,3021869603222311874728866834659988972089249,2308641085631612934034369088898206199459746,7879798859867561728193736613,281815159004980933183323050765440004006,281815159004980933183323050757386940327,281815159004980932740529128797250006952,281811264752620426047860531181550579625,4912454387537766925862673231787,3005544026357473576047363135114132471001005,3021877579969678622293605116270857345150898,29856826167367814509814035403681716,528966668737012359719339208074211256,528966688544052988321452403479162812,1327738125577743312779859290998268757343849352314044088030703554,7991961705168306560635383750,2447661063330048512720323292452462393123468067581903,19721992341941682805469672339437155862548673281162063829,8533844406189608695457755098,27720473542678684917594271676738318341407849023542570434949780361707630560,90909313730340145303920123711603550116785082312308326094367048262070241,6141343851360133896503157656727496664767694309008421528525393380199993721335781,294727497991595566068328188764628870408226058215,1051738321682768973377519,568949567110239497726448377653211121,64551321932034152465048713408500,69909257002875334939249959612406,8615847119681389467405234167,68344497162750221343874805247994,7965372125988961606546862075,29856974733472189069246165476159485,317876058045839865010221306329915910777189347326,20449317397602524819910324052460238236775466703329013759]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 4339236237060676056912346120083545411273046285549604103904275895298871606061685285041890310932610278556488880609019321013424294542810049419831305491109659806633289761126502720799092156464949607758513490945296054392173533573600234716738885665450317928237836380653513187490131190079687988957964634884433518095636525074506375152357192301177885398735996368692777078623200113048424187302207541080602870726018538382570341137562972201904859098282186123799456488925329814629759768875794031015577969782011188634558717471531222102549588917317779915789180502527953057995272878997140958247075007509472816314321427230435107592930770133578074760574641819430832580512541858529989583041326086988982524370955436457609087954915025465159876489235227683065029622817843450744339564679970780398253321670520833498747747755139203778892823216440638234192221077044788057540082492757475367783159983999425310650219040129698395732696839474240619591414175241424570701298180129326730607738085787127047260355060059835639410227905234449829640939388383539513698516886824996967549724732821815060870731725785360884326103927726106482915705867098379643166024046594276818282158855486855255492751775203683286929647661170834889864860693849911304820755109543007504282371517597638803464562839764197260781078589987611241423885014371530131055138987964155240700307875265246686620505500675755195147241931202213184514030281855413321276946727836845143411379819428428059073070803693632095789048773435826560571201087662625132356712709810631163855720591551641539212436093872193456958987693890436061279456925510617343193551639918142887996805648978095829487051434867397181753821437866645891514603243292404887491122652783240620997559470473513049809500994080615145336240053918348883816965345519423388637589149759992696895102954871022422848805712543534004377254633632260304993430435971235109766617677955829211560463012266959191349445893855924733915465202413565292723528352236915157955826892301928729253898107678469661414613288726172855936824934613482040869421512002230772048070800305998509081055637489357454425106802907260320630792594346301095979513287367536949966617936174661410034365953287855984296396651429607788956449795705550883232499366615762178652274434963900490275516273030906114555407784743414320865957809759302037141339668069961947591388980403090281850555729216998740421213217621455682692834856702452601040196118658603220173154108179979345214941511306162054555821225974968862739660932581539645852892387974077874782879816919007039564312548679721664072928424620989036784498330155090698947318352062725134898297136355945866271613662114333351963075074525965056962245238754558290756213341652435416380421350249146648714035313886311094074117732580647896396231702240053512791737170976858005489664425485089765272646394357201197315911481539560603175491481516471853439205204337107257697413957893585461743083563998141716023464654470042791575271953085905392763201049859011346727177030377350563372683945550834897902078333116171508634500564640146657600606627212981387903371074363216864212804408246191434103323279727187144773163670131861701609559026315265241033283021220207134683937083654012356013458061418615253945485289494482965780566195257591255786553454553814106181740050904047181307435148249789608430118664260114020143078605062364359058494137076008252309795610226454797379131199657928660831447234592138795286762041083856166495053133544496099359724620022752453223123958196248231702110177098491692748290439642011287105398315681220)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [20712692049993411009344568846840323363968273220498468866,528804350034225114711421344706310147,7965365632212632336587403271,8534839054684247048303489037,294851344444254284824846961162718391932029087762,35536604094595250968443156842622999,70580908382810644895949970026522,559878120758468183801602772959047712,298786750894781799593531869921193022049281191969,559878120776602071095822210579640354,565394975812547989158280073147691045,8424816769656296485252345894,8478009210553350222332932137,35502558575447011871031264880881769170186284,4333295112612308055039073065625939193901,35498353562033210068550038496152346094153778,1041729107541934894624819,1048517509358860717895732,1327893502873184906148781245700821669083687278591882826380062774,162077407919496846952233910601652842746594961856949131522119,8507248038050141200851742795,10125600088190162515357003677597290469053804630,4565791277115548464904764076136,2604337348567827428574917052485071349235388896391276,1354808666516445528244534307616977230412156633218492542608322673,68560266232999867395110442217592,694494991450978897979650256016656112422382399378436225,51297048954964733544243887297360844342857235848892412426836748839544838099818360980,124841914813893181679233776985808040954874899943466887008197126126310054884680854585585815,2529427459355003072871142133728968144494813825052827,4722649634814009722272059883210698731690,764584155293326058725594191462067268411132648406029981192182767115649462467,6262751421957509983001830519982677707496378740157167933973724548368107640565960,225978901399467791160198382917081772233,317876188716927786628867845950215517285981270218,38803245692984348953718776250015560152559821,20721706229928632769135362788915068366131907546857353422,20721706229928632769135362868149275509494318279295414486,19876859581586748520900719723427053126493660913449749748721870012374863975940092678340800097746529832237206608711604205676148672905378884151783643,578212478032840907416926284342538460,28204924970242108263556675274860776202282562987586854101501780567900286219458091287623820751082,570911811031784087796875900380328172,4722653366836945423611607140072548806894,21105430540699704060871687442980731822648687051556636746994723522528061242492452532241664334241616658016824493901384315839883727522390288063639889,2576346728820457162630592689496597285908537210962998637480658272375095714605088065602778909906887223055733254899174318818671224725251029053855,172895702241256304149821797314500514695071640537436460327035390348931043878092539997427134509101825764388048765464744719521619338811144543563616989625,2576346501550256842707069939776735266117504498065451219326224653281820006605543164227750466639227345878714833469318354564562875083825573114313,766330720687396234763624229790458501609437552023351756,19876859581586748520900719723427053126493660913449749748721870012374863975940227484659970827810646133415373161932631691074516023672260741298237934,170623118073947360492747162907885116508279857153408395355312832004256995096365510864289471311336597826352599955833576047906835652196580989427106558450,11602837441408515509213876115193884458161251168483910572235847722597884529018852080983547989331898664671703036692061825098910781113478381233438255002949890548,123089198682134819318,440733203446441368440201310175938546879665694532035960570531965528803847128631420081484224493106294843620878969484644176778317899998777366069856939454625749389272160963949343231]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2890195792310858619863981415579282377510311390026061280269604615889736957626726368992741040444331872137441321147984049393094573347389488485465354469029659327698092451084589507975925843101287482484341544512025423139916563455779589514667616417661531098030138180050677237587985373154410205175223423376656968766062285578328294474230514337513004642723809740829790525246999091053427820577754246859560034131044286499963221876340170923475970410652692086934875245147258699857507351473127066578066532547088488387473473337149169234984233052659080348269284687386531681769181103353661080230505375844365513083331505864153562130815968117687516415832498912830326527569711658718145944178410260997600671829747419078334431950486269553118611829006051229546698562811897132431033800973046296557111991732852273450949020688882317486518025762253343366276892707721889821080700574144789753242691604973555736441239757559635493129862443249007708825114759994016183313347893340380422050778304676106270765651349880988781528479598518501246386535381679903769090490138764993201689502787912784234253846955693254596229268073107383473483339676070911261533571950142828019830166818874000812116932024939454578039810952172041918280956174239040774057476766036355413707694938349659571640132669606278310109284185966569726167977928260787689409103675278372414753012736245197671807086131120284630191601273809627778213245041183603767951503112370016132588650191926767318786182693215680689160513278569467660792799223898513773065837994738940599881709144148677306100794223067548179278886814291122022066189986704956908286569610614036845153438661473535224728983996424515118555473575595939374124325630936138955854030729984549487450364662215642101600538917908900017657435271491581531876228312375127229936593387970235930937612922772338477229302460081781927842110338802941638567273883342242868255669495151884539530558146137299699597877130378017540740406971679964356547185598917254628559364495656655624278270072646108676891304811244923191526930909629474726216259167791283379781862355702824866486658972644564229269250345042163576956097712324733114038379862722551245751698079825202043737692830552947282800714929070404558323015287090200348576163159423458392006328433762832858274135321143398389798198993284444993602567570387723118873185634651707848215397397213846801594289873440038949333593387281286223038650225438586239299211193978619200907694291988246153878549538651491260488063918648095256889436457597969218680947908724935318551835909119574703902371823219312060030158518068751683480244345645809131831723576608440770781083255817808597957114074989413522668713251530156049498883028882395262846943132376860996838083779927196115654739141321557890365431871442738533187427518419413315935359892224554805613704846032889693512792956907087154778975183261933828273939185949303409594641862395131012274612337769163520901384766801019692075659408419306021984082301378982348971075987589521786534092569263351226106212458341654540688261001306827015047778843084)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2529505155020585054420426091329334014980313973174817,570911811031785120832558426624701079,169752217435575359889763520031282538038665948287669267509969,303082401695420864911396062368702247637,169926009055267284528864647821109451972970576663997785099864407766407161026918137400696750815741393402526076274487250320556667608,69691377136631531492494957654745,1860289493077541183112230420204612648090593259632147227087921535929723983260398309,4753999269073820604871717434091,271180767418438420582623331999615300333,40242836246226749388602029670445806,3021869602897763608088399082635996689445616,281812643986190080376190481306280538873,367547849714317154178486036694362764026,291119349327285688964126331931430335228,2314082280026759870725047651201911092261630,8615833542823565050775155465,528867088849924242708718820557697821,69909260629505039908664060523327,51297048954964720064270553722040947009349692339077075608264537569258597548013237066,281811264752619217122040916552375874400,64551321932034152465048713409377,64551321932034152465048713409378,2967430406040942752696154964602677319807843,294727508881296651782230207650188703675646587751,38944762048520955705405753388938089,8615837084598515163938796394,554506273035526762797588609878537068,52141868038040152018414628315709564095537956833403750881852657458234034601146299250,8451637450077652281172538235,559878120757253355600389289494295423,49977945474373227386740201484637577609834947884300340093876112381994463422062900140,37212167762996407835445112244949167908139951,29856945022911246220119567628678065,8151539913789796376506348468,4736722380605930410362078749169836012470,1048517509090578806649788,29856964829951874786206165306422206,281815158975264327168581900466495173567,249909548930010604531152761171725693889,766338759793916995195297696270913834044454679795053506,4736724327756878534389499069343697646531,20721706229928632769135362788909023146341698472265561034,162077407919496757743802616433367504037268102296672703460306,51141424387029780577594607893509167794702440989501791508767717846638202853582287827,428481767844603364897481186263838883610623805178692277940587543356068515316055379391444,423067292706539534932791266452837269142697756170257566879340363881899731115666579764181,18190299542380673017316146062987551160936992064091537531315656793132700646098159097721546359288790,18690921503924636317877479275371039937797000936518878024271994669966033394327996726633178098414551,18423923124434522557578101562099845923471662871224296428028614468988255928605416657880307837547480,33512898680386572649839344174612189499947174008628429214678754543355663399299533878234,52808830472047093292535664200152327186754054433371350890283370777320003498437358555,427146182979388924766890990649404417721546401916635259281330503595383590062792875553756,3432042893962904550465135553814797660074674230912073751300306524261296158314899293251679197,48325360776778210209026205863217180441919332226037485366198456161165318531470963678,3499585241927843698081335448275100943754221343512522295944398800221359985652249322705761247,29856974723800044570451415052891105,88065599320100354073210099660255112492368962794469,1860289493077541179821020217603363600846701660712409863974611904580531256169706475,311845492357907758433771942418322476365315388396,20925240793949491617878555132510259656318035330256516081,95279699800250469257118029389412094197162067570957172992629868765983871560989415096101371552621314025656116913593615181410039873748173173752,4736718080655855393656113590722044015612,401286100414970872521938993371213526956660401166635670827340485819087803189105321423871]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 394109494649428794460959380173725942726994478179738553439839789170309958932219240582586559573854114080883084310836051977119861605464360056104535990307421484761361585638746089376924205120467874580758302457590629724061443283810742647304809660586950535725648757331585081735642369602024624699767918441767280877518671080316999772963331062202465930476147528035849546906194075465842096677459144876661298999501937823883322694326706846779471066799008543911162547656500417096049800544823182629080206064810142354630000793553349719585394111570062857153707472565780115171283574118468303370660282311120533585619905879336466500934181026009077038233671175094796835036711419577013614622632634076331545172863818342202047931155545665929933336303914607518743367093155631901877442995752197871830982458095610996565681798379113931988327207882775298666924652347425922716408575904907524613709331510229205522853365715228654863102692032559972248639100273520797417435965704334186080582145091322802856886057196355484034938691549246151466448709049695417361456959656845305809505043329732593553222590376909162319240681320496044508967496803390052000094742337759783462952112765961249726507416995509582492356464043134919207052397884077764678430955183860968205834778343591464005623447157528179172810614899645311719293874602749968886321329288084516284151849971352755272138834558755204501597107439469032849006470659556258324580120556813186244089020037300034503813405099619885628439467091374348159629157590155328242673127766287665522561892803753438400967146604174755459060000752787057486196699040834780928197311026099473843814389250671127011465652010825797622285037459443448791668612835523775247402552118108435712973312199339507574288601936669383703339830321361416718839757060537640678354802285076151352733435887303542889808057183340542928903455217190681394281046122221729269502104870959357076815195788082506915124238985883189163661658924118006796088897200509185311155868686211336173978966600067426866169825986782381068729696801599001708675877344783371333804587624500360253969286294418622944692615318499011706527404726716461536632419330057238527191324581440221903432331350227589340816797837498579139314137618470110499884543828078282907710366465190109757398933501695890744681593313263225663600980248968710457084488653249493748191452028410004278955980106658173052191635461207305236654013135593421494346576931845813893849905201877569108244626565002543746276269147914691825879306575216115789613412361111218411264009642579644505559428020911090133062748553212544179272249634427041255892299842426043697315912285764529330248495373319641857607111611095809854551518281561087555172921285752621754363388552234492680088876332333420108522038155373461109971011287590921688855758506067702588185835272842764783839351886489956570558120669288277922299774436029498925327232841330861502786737678568201976144225580253788483230943178818867453954930178870254559028180933881041574214664790598709447605959261275588923394474343245909061936321904533985580698917308955951385084430027386079259497525184274733753387898832697234917703187069203089796523881608154076444405553310703979379395772331201065153379089222194528111390275189888)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [281815159173340778526134768148231238741,281815889340086509986270030249277535527,3644646609242095474844290692394,3432042954841753387876498459711478738242428663892011271855807413915269052090691812004574513,3287702352607367307637095993647092555617102076063702308783951344180535645354903527206532404,1038482426398829167850805,4912455596463226243725028275510,29856974733472189069246165207659832,4580747261503926217873331960562070158224865369141302021649125579288825832868157147337686346356750945190790749044727336210224231738,126764632968600565051,11403613522520243187156771378724287386214320893379752958721435831960498481089153554720806605936309588867913020028841182560570554546500943,294816733640161526968879282057106862318121235792,230320499820086297352433766695505771997970069916320790800332720662708520857563645151155665135318357,4333295112612308055039073065625939195228,94163184648241646610095190995785460884931963477044866978966584923151445451539543462818819774207310760839164865884279203044602054712517309798,19784816082781873857364925118647912934232802124405781864,588838136294765899270707915649315122004231290517406147530689570476573665247429370831029516789794184561901177426613535397492086,2967430405716394486055687212578685037163896,560908521613377895964989493884930545571481192662165266015913158876230020567695216469915272648716213777090448718556298509137273,37525481566240163576819537966466803578393636982503938113991130726861701849360990433473496957543925045508687841671338717016998803518842,375035149791860123498164142902425295160777470803463764529231897758020845811582271688618562759545419618653280230572364934053737851,4626639419739355642936479296974461605577405157489336785081296114666804752269732278965394421835465910769155228732292852399109944700,368942857983489192410223291423595277257718893245264948812304574460771922039548426325493618996133003553497879620549749663921714557,37901382742012958541916065527536710594957134107347569929493397265516165946015808704525539130314168393717535825886049915927034157184382,29856964829951874786206165037921663,40891863462119040783928672781088129,38268557044347194153739512003032533245594554468594206958357458147642250278614731511929782926559282225862921800898089804890962940507531,313496052594899552058272960836591343738082856584039420793760514897780540319838030698062747481281186468115894140315048756031636105588749718,4671454717327538348845155273807682280956366512279566279096369402788360629713712342398018810493403549223708020271641847833382991255,4671454717478842052639310073982833794940917989291072477894956717993282076386015914000568099241234331642466096332339299316161164696,38268557045999834075715133500412321515676482068165218665768161195853872266801162837787142872652796251797034509323855004760804820104606,38803199170247925010986973952662101699311013,126620295886277557796352577535733806665852620804278529288507420349923569327639651790861350018291314605307311530,4391782442520866027782313832883161249196,35498353562520027586880086589658481832342957,583219160560048786179616635531036568165689850712209757166770055716741216021920724391515408501056604640696652124400836851905967,5897282640302225803477309101736637326770476109748853003624937402766447152838070,174774800455961857524053630026231786620583162635799045256634,93418765467938747535169879972468002362340729118741423552331153749852888884065274628078377940179130185851645134089978677035485048100851135955,1392042666323271873432223068691929612574990343430145624843925272456115537242107614461762100626243625682810344730625296807086415525337,38313316854760593581482678023826668883719642,791474883313347339239134555700887431554279495590234067745788470087346621014997031079950085347554978462392509727044201673608652187503915173477941003032882044446291455]
def s19 := Replay.carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 247229541574208009506270331244392992525250718857037690200312930413148088803615277634691615847689924466052323959487390920435748293476174576371427636558593319200010218019826652149205790512242114203751173439486686115011788550094294911558974562577468913959788639479480239128797687206487898326805388494893929196207971464094520216214787845032735532304086061753020323853039089566127751831530487585096697622492497379190895566980981155452088357882479599448896978228245127422170170742311884021701251043475423850564929690415111810184821201371408131642945633482640489814607853557981535855134950913779029435174397917581067158754300180890866137807970035992015618031782544323344190043864457065047098321395539926264797730636917295335333694542936640065511458730425849233915894921999085291044214616586020393649965270926742778575803549628865021855052275606035626241275033990020830436369494558606132606913638388925870626557609833860837091390648412589757047623839306705332506604593225621721161610015788347910802793556609647019144976601529979865671744612607701516255384732429624743708534650652479076581643304708812862395736306991429164220898352147689980473184228941153670578074976586296288610253791728238177093329527701204984851842208197054214654565226862298449587832354548564341604567014674046227877324533681483146332619343773189618401678907233657876174830668236836615403493663368178831599787881603012442262824748770903031295863590047918454257038203301533156896772745086258300394181574042743470109099370521351314265231109317113882630884614691535747672150055507822358145270385846266944472738791386559853771307816028254210978267727915353554191691615744578534130472334922075814980169758165710050737872391399211939173482850289799993131879147837654035889740978209848756802877032043914324945896084388487497809654047197855281002732262411007985991481892914125723347178593683877015497605553362151332439437436365603854792259627179213183962707782843688629490069465936235596779146659504017417537358326780247586087717181084383105608896415934161184757398606028262975607380564300910532976491478241763783671762149738463857711909988121732472010415238402663060557350996854242418641108121968778010574294760990989466912519109480520774134510041719642229315233947301643074203501765374493414454132859478075109133453771848704859201941219249816805060300065899149633276877684514398249656564912047445387889528315771193630492212268932992345880162685958470663244619313659243549715316395263017076795510535911525908742952811823180395287717450898226722462995473946728545434314477402119226172011995666891302227794932068629506517736045412074894407580863470403994229786383188727801749058014466130756148069912640261969344266803205412571755445167790730649475952040226027980652752033161186622803351847610532250203114637926910012196488380029240102153027397666445139397222924740149049450530188946569829443449497180556285101446993185563757275902040144310597226986080568507153917985335032570859451174673545703377214097635270)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2532094851959754289355019124318277079819166972651452888656085896706703685039537242227590617794583909305315323978987976684]
def s20 := Replay.carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 493 s19 13824 (Replay.Compact.unpack 493 13824 18715451377097889219445355499582786871589689175814634554834848991954025426118188532232859546615302821673112914331842777907896229550607749726552357940345328451978329528146602933612415294843077060261047333876670252178986018225110651721030466005643126524581075246080786145735989273003031231128356017795068615781816348697329509770748682215136095910024409672271349579706904807069275550298408050035411462758785324380238755024798608493516086076759852519708811215895166768225392140567676338367387102813936685785952396040900277601645356544828607060556456650880799098920289036496582669467755803954066060905571060702730878992238363591399108836037931985175791954374076205814295796852152325368247430272444919276445958574281573178713459360618115725520517472471395580565706447296159970390697240801382690033988033478724531001382384883065759220902069333428943628660155988100389240400052589236579454914245654058886178049685282343058474816680793230280662050085651689338802014051980907097619424522301352552209695576777117829162844782371701021604926397972686124185388453513450927248144747651028306187994002237710006201702343757760810352892277214057012290385718505999053374855508905228716066525757424601655424166053903875987758756851353197039720512943260290103555199230200218242451005020550989583404246119498428838234271315544972417234174851851903089005976516273021929194916978484601897812278415371457838713798613710607752293962864619358137397852395074397056400016071141211173406368315803318042951548067198663715281196233656555057141084708542917946735184565185490240433594694442087303020280211349816803134517075008593923226811700784381924694502138597731015438566476168036170130705114831890880317001000950530790002280092839419607034725514078924559224141090656431263272589082741254560865896738340054353119421874605701851757767839292589040063356557284754179279268269081994528364019231097035825666275336895091694082434338161902703621975454144530983750378463268060120890672130734318678593019879564840436959526501117302893097085730418861472684364180639767699005076234893974672434941019220558367815678736173266749721903958822750571097981928675766160306212786151544611370764562527193939338497990863231872316801352346773723828256362027332070002092144723666534460803099342506503748992213106238034097804767808761585507794528462843845523307115589584054572768529901154662443207076555137520308189041445712365500365772254618472029283468419585824699698884036037450201631410591435840656081219488685940196748249810495112378081601261217404363836687372318615836201145708897980223553999665991365963951020943624514105101468353882596417308980319336471939839333785488797930285722275504311306835012469733002566567459422028294462450704299269451940375602772972812872898744801121880111627535305066440722715111426829227414696863275592189253989760392380057548817446139052092744153717239813648291261289553427142080758387332089816253187710163329764915022547075309438552653286498541626173176039821587030548157275947325873002512809055207349811955129802849272265013143720219965)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503058265649206790586963407674839856975297346378363419963213240877449800 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 14316
  rw [show get s20 14316 = 3618503058265649206790586963407674839856975297346378363419963213240877449800 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503058265649206790586963407674839856975297346378363419963213240877449800)
    (b1 : f 1 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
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
    (b69 : f 69 = false)
    (b72 : f 72 = false)
    (b73 : f 73 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b78 : f 78 = false)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b96 : f 96 = false)
    (b102 : f 102 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503058265649206790586963407674839856975297346378363419963213240877449800 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503058265649206790586963407674839856975297346378363419963213240877449800 : Nat).testBit z.val → z.val=3 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=53 ∨ z.val=58 ∨ z.val=64 ∨ z.val=66 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=134 ∨ z.val=138 ∨ z.val=144 ∨ z.val=146 ∨ z.val=153 ∨ z.val=155 ∨ z.val=156 ∨ z.val=169 ∨ z.val=173 ∨ z.val=181 ∨ z.val=192 ∨ z.val=205 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b20,b22,b26,b29,b32,b33,b49,b51,b61,b65,b67,b69,b72,b73,b76,b77,b78,b84,b86,b90,b96,b102,b112,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b20 : plus l z d 20 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j14.mp (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j16.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
  have b69 : plus l z d 69 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 69 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 4 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
  have b72 : plus l z d 72 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j12.mp (eq.mp a))
  have b73 : plus l z d 73 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 73 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 8 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
  have b84 : plus l z d 84 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j15.mpr trivial)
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
  have b96 : plus l z d 96 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 96 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j17.mp (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j5.mpr trivial)
  have b112 : plus l z d 112 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j6.mpr trivial)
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
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b20 b22 b26 b29 b32 b33 b49 b51 b61 b65 b67 b69 b72 b73 b76 b77 b78 b84 b86 b90 b96 b102 b112 b113 b125
