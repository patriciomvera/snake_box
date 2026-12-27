import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 473980461859)) (.fork (leaf 54319569) (leaf 139104396091565))) (.fork (.fork (leaf 4440571) (leaf 103915996946589)) (leaf 49796268086))) (.fork (.fork (.fork (leaf 4268551) (leaf 68727597867061)) (.fork (leaf 57252663) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 48158433) (leaf 131403384741935)) (leaf 426595820325)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 56630687948871)) (.fork (leaf 55941783) (leaf 827006209981051255051862458382))) (.fork (.fork (leaf 4506097) (leaf 123709622395033)) (leaf 395990442709))) (.fork (.fork (.fork (leaf 4407751) (leaf 95119232770093)) (.fork (leaf 40266702889) (leaf 1178595087991454503742496931932))) (.fork (.fork (leaf 50960439) (leaf 136904835899561)) (leaf 460020114175))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel))⟩,(incC false 28 57 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(incC false 8 17 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 19 38 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 35737416622125)) (.fork (leaf 55056939) (leaf 140204578889919))) (.fork (.fork (leaf 4473305) (leaf 117110136316053)) (leaf 52212482138))) (.fork (.fork (.fork (leaf 4309323) (leaf 85222285795459)) (.fork (leaf 58219437) (leaf 1124119076801887445821395845190))) (.fork (.fork (leaf 49862577) (leaf 132507192107241)) (leaf 452368769771)))) (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 65427854778423)) (.fork (leaf 56498907) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 5014110) (leaf 124808194449539)) (leaf 407131874031))) (.fork (.fork (.fork (leaf 4424161) (leaf 99517815234611)) (.fork (leaf 45501833335) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 52822711) (leaf 138004481400955)) (leaf 466060649233))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,(incC false 15 30 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 7147429601283)) (.fork (leaf 54696447) (leaf 139105067245789))) (.fork (.fork (leaf 4456945) (leaf 107212249784323)) (leaf 51004375112))) (.fork (.fork (.fork (leaf 4292929) (leaf 76425118900227)) (.fork (leaf 57662313) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 48731943) (leaf 132506252353681)) (leaf 443509318355)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 62125695688749)) (.fork (leaf 56171187) (leaf 861672762837928402911926845468))) (.fork (.fork (leaf 4522491) (leaf 124801751244899)) (leaf 400822870753))) (.fork (.fork (.fork (leaf 4424081) (leaf 96218744414255)) (.fork (leaf 42951385169) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 51533949) (leaf 138001260044443)) (leaf 463107498759))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,(incC false 11 23 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 25 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 44535523156043)) (.fork (leaf 55581291) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 4489697) (leaf 120406926319643)) (leaf 53957525620))) (.fork (.fork (.fork (leaf 4407683) (leaf 94018647187587)) (.fork (leaf 58384719) (leaf 1143928535060736335292688089166))) (.fork (.fork (leaf 50436087) (leaf 134705007239381)) (leaf 455724622579)))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 66528305913909)) (.fork (leaf 56892171) (leaf 1005271996146404660473263865878))) (.fork (.fork (leaf 47601309) (leaf 129207851311203)) (leaf 411830067963))) (.fork (.fork (.fork (leaf 4440477) (leaf 101716973625397)) (.fork (leaf 48051224604) (leaf 2631743855013002399413158475791326184317681676))) (.fork (.fork (leaf 53746059) (leaf 138005018599603)) (leaf 470758843163))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(monoC true 16 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 57 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩,⟨(endC h 38 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 19 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 4 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,(incC false 18 36 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (leavePort h 21 (sub (by decide)) [21, 24, 18, 30, 6, 54, 85, 88, 82, 94, 70, 118] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 476799378221)) (.fork (leaf 54516201) (leaf 139105067032699))) (.fork (.fork (leaf 4456873) (leaf 105015105904687)) (leaf 50467438656))) (.fork (.fork (.fork (leaf 4276563) (leaf 69827109511271)) (.fork (leaf 57465681) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 48502539) (leaf 131406606491847)) (leaf 437468783299)))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 61029808201775)) (.fork (leaf 56007327) (leaf 841863304062557165278745624596))) (.fork (.fork (leaf 4522433) (leaf 123709890961617)) (leaf 397735486167))) (.fork (.fork (.fork (leaf 4407779) (leaf 96216999387271)) (.fork (leaf 42414448713) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 51173457) (leaf 136905641074869)) (leaf 461496689413))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 9 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩,(incC false 9 18 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 23 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 37933755179011)) (.fork (leaf 55253571) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 4489617) (leaf 119309428007063)) (leaf 53286355050))) (.fork (.fork (.fork (leaf 4325755) (leaf 89619258433539)) (.fork (leaf 58384687) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 50239455) (leaf 133606435217507)) (leaf 454113813233)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 66524279136309)) (.fork (leaf 56695539) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 5218508) (leaf 125909316690019)) (leaf 409816556279))) (.fork (.fork (.fork (leaf 4424189) (leaf 100617059360903)) (.fork (leaf 47111585806) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 53205321) (leaf 138004616012003)) (leaf 467671458581))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(endC h 22 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(incC true 15 31 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(incC false 17 34 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 26941189365801)) (.fork (leaf 54876693) (leaf 140204578398331))) (.fork (.fork (leaf 4473257) (leaf 113811198713999)) (leaf 51541311568))) (.fork (.fork (.fork (leaf 4292991) (leaf 85218258313243)) (.fork (leaf 58022805) (leaf 1119166711812874212685653246020))) (.fork (.fork (leaf 49305453) (leaf 132507057856721)) (leaf 445254361817)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 62129454243881)) (.fork (leaf 56335047) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 4555235) (leaf 124806046703747)) (leaf 405118362349))) (.fork (.fork (.fork (leaf 4424109) (leaf 99513654517813)) (.fork (leaf 43756789853) (leaf 1218209169838954549289179250796))) (.fork (.fork (leaf 51894441) (leaf 138003407790235)) (leaf 464584073995))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩,(carry (missingC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(incC false 14 29 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 56628003282983)) (.fork (leaf 55777923) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 4506025) (leaf 122609976533143)) (leaf 54762930304))) (.fork (.fork (.fork (leaf 4407727) (leaf 95118293082253)) (.fork (leaf 58384767) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 50632719) (leaf 136901614280857)) (leaf 457335431929)))) (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 68725718556749)) (.fork (leaf 57072417) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 47961801) (leaf 130303738880045)) (leaf 414783218435))) (.fork (.fork (.fork (leaf 4440533) (leaf 102814740275227)) (leaf 48856629288)) (.fork (.fork (leaf 53959077) (leaf 139100905971885)) (leaf 472369652513))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)) (by decide +kernel))⟩,(carry (missingC h 63 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,⟨(endC h 62 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 20 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 6 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩,(incC false 20 40 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 475322802985)) (.fork (leaf 54483429) (leaf 139105066262651))) (.fork (.fork (leaf 4456849) (leaf 103916265447477)) (leaf 50198970428))) (.fork (.fork (.fork (leaf 4276521) (leaf 69826975162423)) (.fork (leaf 57285435) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 48322293) (leaf 131403384971311)) (leaf 434381398715)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 57731273482279)) (.fork (leaf 55974555) (leaf 831958574084535202057401466896))) (.fork (.fork (leaf 4522395) (leaf 123709622509721)) (leaf 396258910933))) (.fork (.fork (.fork (leaf 4407759) (leaf 96214716899371)) (.fork (leaf 41877512257) (leaf 1183547452574598831010953281630))) (.fork (.fork (leaf 50993211) (leaf 136905372803273)) (leaf 460288582399))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(monoC true 10 3 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 29 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 8 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 2 4 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel))⟩,(incC false 8 17 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 22 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 35737953558581)) (.fork (leaf 55220799) (leaf 653673446877058986333161201670))) (.fork (.fork (leaf 4473321) (leaf 118209782161559)) (leaf 52615184480))) (.fork (.fork (.fork (leaf 4325665) (leaf 86322065858587)) (.fork (leaf 58384681) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 50059209) (leaf 133605898084451)) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 65427854876743)) (.fork (leaf 56531679) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 5021748) (leaf 125906229502117)) (leaf 408608449269))) (.fork (.fork (.fork (leaf 4424177) (leaf 99517816152117)) (.fork (leaf 46843117578) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 53008689) (leaf 138004481728683)) (leaf 466329117457))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(incC false 16 33 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 18144022454287)) (.fork (leaf 54843921) (leaf 140203907735727))) (.fork (.fork (leaf 4473219) (leaf 109412615250051)) (leaf 51272843340))) (.fork (.fork (.fork (leaf 4292977) (leaf 80823433846787)) (.fork (leaf 57842559) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 49256295) (leaf 132506789388489)) (leaf 444985893593)))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 62127843434569)) (.fork (leaf 56302275) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 4538755) (leaf 124805644050563)) (leaf 402299445987))) (.fork (.fork (.fork (leaf 4424093) (leaf 98416693764227)) (.fork (leaf 43219853397) (leaf 1208302022488926717672722595944))) (.fork (.fork (leaf 51714195) (leaf 138001394393243)) (leaf 464315605771))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩,(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(incC true 9 19 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩,(incC false 12 24 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 26 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 48934106603593)) (.fork (leaf 55614063) (leaf 817101480593356629586108497930))) (.fork (.fork (leaf 4497955) (leaf 120409073868827)) (leaf 54494462076))) (.fork (.fork (.fork (leaf 4407703) (leaf 95115071037483)) (.fork (leaf 58384761) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 50599947) (leaf 134705812644067)) (leaf 457066963705)))) (.fork (.fork (.fork (.fork (leaf 4260105) (leaf 66528440279127)) (.fork (leaf 56924943) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 47781555) (leaf 129207986053219)) (leaf 414514750211))) (.fork (.fork (.fork (leaf 4440501) (leaf 101717107974297)) (leaf 48588161060)) (.fork (.fork (leaf 53926305) (leaf 138005152948451)) (leaf 472101184289))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 5 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,(incC false 20 40 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 27 55 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 478275953455)) (.fork (leaf 54663675) (leaf 139105067180253))) (.fork (.fork (leaf 4456895) (leaf 107211444477955)) (leaf 50735906884))) (.fork (.fork (.fork (leaf 4276569) (leaf 72019286728707)) (.fork (leaf 57629541) (leaf 1084509830141125496230477217846))) (.fork (.fork (leaf 48682785) (leaf 132505178546321)) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 61029808365639)) (.fork (leaf 56138415) (leaf 846815668756404478836625424406))) (.fork (.fork (leaf 4522463) (leaf 123710025179345)) (leaf 400420168417))) (.fork (.fork (.fork (leaf 4407803) (leaf 96218610196615)) (.fork (leaf 42686259806) (leaf 1188499817268455153417153937504))) (.fork (.fork (leaf 51353703) (leaf 136905775456473)) (leaf 461765157637))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (missingC h 33 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 10 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(incC false 11 23 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 24 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 44535120453641)) (.fork (leaf 55417431) (leaf 747749031476021552104815771662))) (.fork (.fork (leaf 4489629) (leaf 119311441272983)) (leaf 53689057392))) (.fork (.fork (.fork (leaf 4325759) (leaf 89620063739907)) (.fork (leaf 58384705) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 50403315) (leaf 134702322458677)) (leaf 455456154355)))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 66527500754985)) (.fork (leaf 56728311) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 47415999) (leaf 128106595147973)) (leaf 411561599739))) (.fork (.fork (.fork (leaf 4440451) (leaf 101716972740661)) (.fork (leaf 47514288148) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 53565813) (leaf 138005018271867)) (leaf 470490374939))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 4] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(endC h 31 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC false 3 6 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,(incC false 18 36 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 31339772813353)) (.fork (leaf 55024167) (leaf 140204578791547))) (.fork (.fork (leaf 4473285) (leaf 114908697059469)) (leaf 51809779796))) (.fork (.fork (.fork (leaf 4309293) (leaf 85221748859011)) (.fork (leaf 58186665) (leaf 1124119076801860423673539772486))) (.fork (.fork (leaf 49633173) (leaf 132507192074449)) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 62129722466349)) (.fork (leaf 56367819) (leaf 931005867666333555936184696888))) (.fork (.fork (leaf 4563499) (leaf 124807791796355)) (leaf 405521064685))) (.fork (.fork (.fork (leaf 4424137) (leaf 99516876496949)) (.fork (leaf 44964896879) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 52254933) (leaf 138003542139035)) (leaf 464852542219))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(incC false 14 29 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 56630151028807)) (.fork (leaf 55810695) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 4506065) (leaf 123709085524113)) (leaf 390084141765))) (.fork (.fork (.fork (leaf 4407735) (leaf 95119231787051)) (.fork (leaf 38118957065) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 50796579) (leaf 136903762026649)) (leaf 458677773053)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 68727060930605)) (.fork (leaf 57105189) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 47994573) (leaf 130303739125805)) (leaf 419212944143))) (.fork (.fork (.fork (leaf 4440549) (leaf 103915459813421)) (leaf 49393565744)) (.fork (.fork (leaf 54139323) (leaf 139103322218653)) (leaf 473711993635))))) :=
  ⟨⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩,(incC false 4 9 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 21 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 18 37 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel))⟩,(incC false 23 46 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (missingC h 23 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 475188568873)) (.fork (leaf 54335955) (leaf 139104664461493))) (.fork (.fork (leaf 4440573) (leaf 103915996995637)) (leaf 50064736314))) (.fork (.fork (.fork (leaf 4276489) (leaf 69826438291503)) (.fork (leaf 57269049) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 48174819) (leaf 131403384938543)) (leaf 431159780145)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 56631493189671)) (.fork (leaf 55958169) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 4522393) (leaf 123709622493337)) (leaf 396124676821))) (.fork (.fork (.fork (leaf 4407755) (leaf 96210421899303)) (.fork (leaf 41206341687) (leaf 1183538385630951721292142985310))) (.fork (.fork (leaf 50976825) (leaf 136905372803241)) (leaf 460154348287))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(incC false 31 63 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel))⟩,(incC false 8 17 3 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 22 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 35737953542185)) (.fork (leaf 55073325) (leaf 140204713140347))) (.fork (.fork (leaf 4473315) (leaf 118207768879239)) (leaf 52480950366))) (.fork (.fork (.fork (leaf 4309361) (leaf 86322065793051)) (.fork (leaf 58383297) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 50042823) (leaf 133605897822307)) (leaf 452503003883)))) (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 65427854876711)) (.fork (leaf 56515293) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 5014111) (leaf 124808731320451)) (leaf 408205746933))) (.fork (.fork (.fork (leaf 4424165) (leaf 99517816021045)) (.fork (leaf 46574649350) (leaf 1242968575382764907675556429942))) (.fork (.fork (leaf 53002939) (leaf 138004481663099)) (leaf 466194883345))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (missingC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 17 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(incC false 16 33 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 11545476112387)) (.fork (leaf 54712833) (leaf 140202833862863))) (.fork (.fork (leaf 4465183) (leaf 107213323526147)) (leaf 51138609226))) (.fork (.fork (.fork (leaf 4292945) (leaf 80823165411331)) (.fork (leaf 57826173) (leaf 1104319288916514748262704726078))) (.fork (.fork (leaf 49108821) (leaf 132506789388457)) (leaf 443643552467)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 62127843418185)) (.fork (leaf 56187573) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 4530727) (leaf 124802288115811)) (leaf 402030977763))) (.fork (.fork (.fork (leaf 4424089) (leaf 97318524526737)) (.fork (leaf 43085619283) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 51697809) (leaf 138001260109979)) (leaf 463241732871))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (missingC h 36 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,(incC false 12 24 3 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 48933703852041)) (.fork (leaf 55597677) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 4489713) (leaf 120407060602907)) (leaf 54225993848))) (.fork (.fork (.fork (leaf 4407687) (leaf 95111849812011)) (.fork (leaf 58384753) (leaf 1143928535577245169356555534414))) (.fork (.fork (leaf 50452473) (leaf 134705544077493)) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 66528440279095)) (.fork (leaf 56908557) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 47617695) (leaf 129207851573347)) (leaf 413038174977))) (.fork (.fork (.fork (leaf 4440493) (leaf 101716973658265)) (leaf 48453926946)) (.fork (.fork (leaf 53762445) (leaf 138005018599635)) (leaf 470893077275))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩,⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 19 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 4 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩,(incC false 19 39 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 476933612333)) (.fork (leaf 54532587) (leaf 139105067163771))) (.fork (.fork (leaf 4456879) (leaf 106115288703129)) (leaf 50601672770))) (.fork (.fork (.fork (leaf 4276567) (leaf 72018749857795)) (.fork (leaf 57613155) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 48551697) (leaf 132503030833297)) (leaf 440421933773)))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 61029808365607)) (.fork (leaf 56122029) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 4522461) (leaf 123710025162959)) (leaf 399212061403))) (.fork (.fork (.fork (leaf 4407799) (leaf 96218475782191)) (.fork (leaf 42548682827) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 51337317) (leaf 136905641205941)) (leaf 461630923525))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,(incC false 10 20 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 40134925950981)) (.fork (leaf 55401045) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 4489627) (leaf 119311307448473)) (leaf 53554823278))) (.fork (.fork (.fork (leaf 4325757) (leaf 89619526868995)) (.fork (leaf 58384695) (leaf 1134023806189555049689116655690))) (.fork (.fork (leaf 50255841) (leaf 134702322327605)) (leaf 454248047345)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 66524816023605)) (.fork (leaf 56711925) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 47235773) (leaf 127008827564131)) (leaf 411427365627))) (.fork (.fork (.fork (leaf 4432411) (leaf 100617059377319)) (.fork (leaf 47380054034) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 53385567) (leaf 138004750229731)) (leaf 467805692693))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 54 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(endC h 26 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 18 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC false 2 5 1 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(incC false 18 36 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 4 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 29140078338053)) (.fork (leaf 54893079) (leaf 140204578660475))) (.fork (.fork (leaf 4473269) (leaf 113812943986823)) (leaf 51675545682))) (.fork (.fork (.fork (leaf 4301323) (leaf 85221614641283)) (.fork (leaf 58039191) (leaf 1119166712108040132263515553860))) (.fork (.fork (leaf 49485699) (leaf 132507191861423)) (leaf 450892194535)))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 62129454243913)) (.fork (leaf 56351433) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 4555249) (leaf 124806583574659)) (leaf 405386830573))) (.fork (.fork (.fork (leaf 4424133) (leaf 99516339658901)) (.fork (leaf 44562194537) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 52074687) (leaf 138003407855771)) (leaf 464718308107))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩,(carry (missingC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,(incC true 13 26 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩,(incC false 14 29 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 6425) (leaf 56628540203047)) (.fork (leaf 55794309) (leaf 822053845287149898848545570828))) (.fork (.fork (leaf 4506029) (leaf 122609976631447)) (leaf 388607566527))) (.fork (.fork (.fork (leaf 4407731) (leaf 95118829920301)) (.fork (leaf 58399683) (leaf 1168690358751333830316596461656))) (.fork (.fork (leaf 50780193) (leaf 136903761928345)) (leaf 458543538941)))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 68726792233005)) (.fork (leaf 57088803) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 47978187) (leaf 130303739076653)) (leaf 419078710031))) (.fork (.fork (.fork (leaf 4440541) (leaf 102814874558491)) (leaf 48990863402)) (.fork (.fork (leaf 54122937) (leaf 139103053717661)) (leaf 473577759523))))) :=
  ⟨⟨⟨⟨⟨(limitC h false),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 75] (by decide)) (by decide +kernel))⟩,(incC false 3 6 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 18 37 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel))⟩,(incC false 23 46 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 20 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel))⟩,(incC true 28 56 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 475457037097)) (.fork (leaf 54499815) (leaf 139105066770555))) (.fork (.fork (leaf 4456857) (leaf 105015105675311)) (leaf 50333204542))) (.fork (.fork (.fork (leaf 4276553) (leaf 69826975162455)) (.fork (leaf 57449295) (leaf 1074605100974805312646807699506))) (.fork (.fork (leaf 48338679) (leaf 131404458745903)) (leaf 437334549187)))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 57731273482311)) (.fork (leaf 55990941) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 4522397) (leaf 123709890928797)) (leaf 397601252055))) (.fork (.fork (.fork (leaf 4407775) (leaf 96214716915759)) (.fork (leaf 42280214599) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 51157071) (leaf 136905372803301)) (leaf 461362455301))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 8 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel))⟩,(incC false 9 18 3 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,(incC true 20 41 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 35738221977645)) (.fork (leaf 55237185) (leaf 713101823203226734181090525200))) (.fork (.fork (leaf 4473337) (leaf 118211393167559)) (leaf 52883652708))) (.fork (.fork (.fork (leaf 4325697) (leaf 87421576536091)) (.fork (leaf 58384685) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 50075595) (leaf 133606032564323)) (leaf 453979579121)))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 65427989127267)) (.fork (leaf 56548065) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 5021876) (leaf 125909316427875)) (leaf 408742683381))) (.fork (.fork (.fork (leaf 4424185) (leaf 100615582834823)) (.fork (leaf 46977351692) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 53188935) (leaf 138004481728715)) (leaf 467537224469))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 17 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(incC true 15 31 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩,(incC false 16 33 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 18144022454295)) (.fork (leaf 54860307) (leaf 140204577906811))) (.fork (.fork (leaf 4473241) (leaf 111610833232003)) (leaf 51407077454))) (.fork (.fork (.fork (leaf 4292987) (leaf 85214231765019)) (.fork (leaf 58006419) (leaf 1119161876109595754168954421316))) (.fork (.fork (leaf 49289067) (leaf 132507057823917)) (leaf 445120127705)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 62127843434573)) (.fork (leaf 56318661) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 4538769) (leaf 124805778268291)) (leaf 402433680099))) (.fork (.fork (.fork (leaf 4424105) (leaf 99509627953203)) (.fork (leaf 43488321625) (leaf 1208304440340565946931072008296))) (.fork (.fork (leaf 51878055) (leaf 138001528610971)) (leaf 464449839883))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(incC true 9 19 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,(incC false 12 24 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 52229017165851)) (.fork (leaf 55761537) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 4506001) (leaf 121510599237829)) (leaf 54628696190))) (.fork (.fork (.fork (leaf 4407707) (leaf 95115071070253)) (.fork (leaf 58384765) (leaf 1148880900271092483464258715728))) (.fork (.fork (leaf 50616333) (leaf 135801968418967)) (leaf 457201197817)))) (.fork (.fork (.fork (.fork (leaf 4260129) (leaf 68723570810925)) (.fork (leaf 57056031) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 47797941) (leaf 130303738617901)) (leaf 414648984323))) (.fork (.fork (.fork (leaf 4440517) (leaf 102814740209691)) (leaf 48722395174)) (.fork (.fork (leaf 53942691) (leaf 138005287166179)) (leaf 472235418401))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(endC h 61 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 20 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 5 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,(incC false 20 40 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 18 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 478410187567)) (.fork (leaf 54680061) (leaf 139105067229307))) (.fork (.fork (leaf 4456913) (leaf 107211712913411)) (leaf 50870140998))) (.fork (.fork (.fork (leaf 4292897) (leaf 72020360470531)) (.fork (leaf 57645927) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 48715557) (leaf 132505178595473)) (leaf 443375084243)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 61029942616163)) (.fork (leaf 56154801) (leaf 851768033450251791294591041560))) (.fork (.fork (leaf 4522465) (leaf 124801482793059)) (leaf 400688636641))) (.fork (.fork (.fork (leaf 4407807) (leaf 96218744217647)) (.fork (leaf 42817151055) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 51517563) (leaf 137997233135739)) (leaf 462973264647))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (missingC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 10 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,(incC false 11 23 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(incC true 21 42 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 44535523156041)) (.fork (leaf 55433817) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 4489645) (leaf 120406926254107)) (leaf 53823291506))) (.fork (.fork (.fork (leaf 4334095) (leaf 91819355463811)) (.fork (leaf 58384717) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 50419701) (leaf 134702591025205)) (leaf 455590388467)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 66528037642343)) (.fork (leaf 56875785) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 47421063) (leaf 128108474425541)) (leaf 411695833851))) (.fork (.fork (.fork (leaf 4440475) (leaf 101716973494325)) (.fork (leaf 47648522262) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 53582199) (leaf 138005018534011)) (leaf 470624609051))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(incC false 18 36 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 34636831121435)) (.fork (leaf 55040553) (leaf 140204578857083))) (.fork (.fork (leaf 4473289) (leaf 116008879808643)) (leaf 51944013910))) (.fork (.fork (.fork (leaf 4309295) (leaf 85222151577731)) (.fork (leaf 58203051) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 49682331) (leaf 132507192107217)) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 62129856897071)) (.fork (leaf 56482521) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 4972718) (leaf 124807926014083)) (leaf 406997639919))) (.fork (.fork (.fork (leaf 4424157) (leaf 99517413531813)) (.fork (leaf 45099130993) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 52435179) (leaf 138003676356763)) (leaf 465926415121))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 104] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩,(incC false 15 30 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 23 47 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 56630687899719)) (.fork (leaf 55827081) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 4506093) (leaf 123709085573265)) (leaf 391694951111))) (.fork (.fork (.fork (leaf 4407743) (leaf 95119232573485)) (.fork (leaf 40132468775) (leaf 1178595087991454503741959667804))) (.fork (.fork (leaf 50812965) (leaf 136904298930329)) (leaf 458812007165)))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 68727329169461)) (.fork (leaf 57236277) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 48142047) (leaf 130304812884013)) (leaf 425119245087))) (.fork (.fork (.fork (leaf 4440557) (leaf 103915996749877)) (leaf 49527799858)) (.fork (.fork (leaf 54303183) (leaf 139104127590573)) (leaf 473846227747))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel))⟩,(incC false 5 10 3 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 21 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 7 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(incC false 27 54 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 24 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 473980461859)) (.fork (leaf 54319569) (leaf 139104396091565))) (.fork (.fork (leaf 4440571) (leaf 103915996946589)) (leaf 49796268086))) (.fork (.fork (.fork (leaf 4268551) (leaf 68727597867061)) (.fork (leaf 57252663) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 48158433) (leaf 131403384741935)) (leaf 426595820325)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 56630687948871)) (.fork (leaf 55941783) (leaf 827006209981051255051862458382))) (.fork (.fork (leaf 4506097) (leaf 123709622395033)) (leaf 395990442709))) (.fork (.fork (.fork (leaf 4407751) (leaf 95119232770093)) (.fork (leaf 40266702889) (leaf 1178595087991454503742496931932))) (.fork (.fork (leaf 50960439) (leaf 136904835899561)) (leaf 460020114175))))) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 35737416622125)) (.fork (leaf 55056939) (leaf 140204578889919))) (.fork (.fork (leaf 4473305) (leaf 117110136316053)) (leaf 52212482138))) (.fork (.fork (.fork (leaf 4309323) (leaf 85222285795459)) (.fork (leaf 58219437) (leaf 1124119076801887445821395845190))) (.fork (.fork (leaf 49862577) (leaf 132507192107241)) (leaf 452368769771)))) (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 65427854778423)) (.fork (leaf 56498907) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 5014110) (leaf 124808194449539)) (leaf 407131874031))) (.fork (.fork (.fork (leaf 4424161) (leaf 99517815234611)) (.fork (leaf 45501833335) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 52822711) (leaf 138004481400955)) (leaf 466060649233)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 7147429601283)) (.fork (leaf 54696447) (leaf 139105067245789))) (.fork (.fork (leaf 4456945) (leaf 107212249784323)) (leaf 51004375112))) (.fork (.fork (.fork (leaf 4292929) (leaf 76425118900227)) (.fork (leaf 57662313) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 48731943) (leaf 132506252353681)) (leaf 443509318355)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 62125695688749)) (.fork (leaf 56171187) (leaf 861672762837928402911926845468))) (.fork (.fork (leaf 4522491) (leaf 124801751244899)) (leaf 400822870753))) (.fork (.fork (.fork (leaf 4424081) (leaf 96218744414255)) (.fork (leaf 42951385169) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 51533949) (leaf 138001260044443)) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 44535523156043)) (.fork (leaf 55581291) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 4489697) (leaf 120406926319643)) (leaf 53957525620))) (.fork (.fork (.fork (leaf 4407683) (leaf 94018647187587)) (.fork (leaf 58384719) (leaf 1143928535060736335292688089166))) (.fork (.fork (leaf 50436087) (leaf 134705007239381)) (leaf 455724622579)))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 66528305913909)) (.fork (leaf 56892171) (leaf 1005271996146404660473263865878))) (.fork (.fork (leaf 47601309) (leaf 129207851311203)) (leaf 411830067963))) (.fork (.fork (.fork (leaf 4440477) (leaf 101716973625397)) (.fork (leaf 48051224604) (leaf 2631743855013002399413158475791326184317681676))) (.fork (.fork (leaf 53746059) (leaf 138005018599603)) (leaf 470758843163))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 476799378221)) (.fork (leaf 54516201) (leaf 139105067032699))) (.fork (.fork (leaf 4456873) (leaf 105015105904687)) (leaf 50467438656))) (.fork (.fork (.fork (leaf 4276563) (leaf 69827109511271)) (.fork (leaf 57465681) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 48502539) (leaf 131406606491847)) (leaf 437468783299)))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 61029808201775)) (.fork (leaf 56007327) (leaf 841863304062557165278745624596))) (.fork (.fork (leaf 4522433) (leaf 123709890961617)) (leaf 397735486167))) (.fork (.fork (.fork (leaf 4407779) (leaf 96216999387271)) (.fork (leaf 42414448713) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 51173457) (leaf 136905641074869)) (leaf 461496689413))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 37933755179011)) (.fork (leaf 55253571) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 4489617) (leaf 119309428007063)) (leaf 53286355050))) (.fork (.fork (.fork (leaf 4325755) (leaf 89619258433539)) (.fork (leaf 58384687) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 50239455) (leaf 133606435217507)) (leaf 454113813233)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 66524279136309)) (.fork (leaf 56695539) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 5218508) (leaf 125909316690019)) (leaf 409816556279))) (.fork (.fork (.fork (leaf 4424189) (leaf 100617059360903)) (.fork (leaf 47111585806) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 53205321) (leaf 138004616012003)) (leaf 467671458581)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 26941189365801)) (.fork (leaf 54876693) (leaf 140204578398331))) (.fork (.fork (leaf 4473257) (leaf 113811198713999)) (leaf 51541311568))) (.fork (.fork (.fork (leaf 4292991) (leaf 85218258313243)) (.fork (leaf 58022805) (leaf 1119166711812874212685653246020))) (.fork (.fork (leaf 49305453) (leaf 132507057856721)) (leaf 445254361817)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 62129454243881)) (.fork (leaf 56335047) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 4555235) (leaf 124806046703747)) (leaf 405118362349))) (.fork (.fork (.fork (leaf 4424109) (leaf 99513654517813)) (.fork (leaf 43756789853) (leaf 1218209169838954549289179250796))) (.fork (.fork (leaf 51894441) (leaf 138003407790235)) (leaf 464584073995))))) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 56628003282983)) (.fork (leaf 55777923) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 4506025) (leaf 122609976533143)) (leaf 54762930304))) (.fork (.fork (.fork (leaf 4407727) (leaf 95118293082253)) (.fork (leaf 58384767) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 50632719) (leaf 136901614280857)) (leaf 457335431929)))) (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 68725718556749)) (.fork (leaf 57072417) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 47961801) (leaf 130303738880045)) (leaf 414783218435))) (.fork (.fork (.fork (leaf 4440533) (leaf 102814740275227)) (leaf 48856629288)) (.fork (.fork (leaf 53959077) (leaf 139100905971885)) (leaf 472369652513)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 475322802985)) (.fork (leaf 54483429) (leaf 139105066262651))) (.fork (.fork (leaf 4456849) (leaf 103916265447477)) (leaf 50198970428))) (.fork (.fork (.fork (leaf 4276521) (leaf 69826975162423)) (.fork (leaf 57285435) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 48322293) (leaf 131403384971311)) (leaf 434381398715)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 57731273482279)) (.fork (leaf 55974555) (leaf 831958574084535202057401466896))) (.fork (.fork (leaf 4522395) (leaf 123709622509721)) (leaf 396258910933))) (.fork (.fork (.fork (leaf 4407759) (leaf 96214716899371)) (.fork (leaf 41877512257) (leaf 1183547452574598831010953281630))) (.fork (.fork (leaf 50993211) (leaf 136905372803273)) (leaf 460288582399))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 35737953558581)) (.fork (leaf 55220799) (leaf 653673446877058986333161201670))) (.fork (.fork (leaf 4473321) (leaf 118209782161559)) (leaf 52615184480))) (.fork (.fork (.fork (leaf 4325665) (leaf 86322065858587)) (.fork (leaf 58384681) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 50059209) (leaf 133605898084451)) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 65427854876743)) (.fork (leaf 56531679) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 5021748) (leaf 125906229502117)) (leaf 408608449269))) (.fork (.fork (.fork (leaf 4424177) (leaf 99517816152117)) (.fork (leaf 46843117578) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 53008689) (leaf 138004481728683)) (leaf 466329117457)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 18144022454287)) (.fork (leaf 54843921) (leaf 140203907735727))) (.fork (.fork (leaf 4473219) (leaf 109412615250051)) (leaf 51272843340))) (.fork (.fork (.fork (leaf 4292977) (leaf 80823433846787)) (.fork (leaf 57842559) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 49256295) (leaf 132506789388489)) (leaf 444985893593)))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 62127843434569)) (.fork (leaf 56302275) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 4538755) (leaf 124805644050563)) (leaf 402299445987))) (.fork (.fork (.fork (leaf 4424093) (leaf 98416693764227)) (.fork (leaf 43219853397) (leaf 1208302022488926717672722595944))) (.fork (.fork (leaf 51714195) (leaf 138001394393243)) (leaf 464315605771))))) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 48934106603593)) (.fork (leaf 55614063) (leaf 817101480593356629586108497930))) (.fork (.fork (leaf 4497955) (leaf 120409073868827)) (leaf 54494462076))) (.fork (.fork (.fork (leaf 4407703) (leaf 95115071037483)) (.fork (leaf 58384761) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 50599947) (leaf 134705812644067)) (leaf 457066963705)))) (.fork (.fork (.fork (.fork (leaf 4260105) (leaf 66528440279127)) (.fork (leaf 56924943) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 47781555) (leaf 129207986053219)) (leaf 414514750211))) (.fork (.fork (.fork (leaf 4440501) (leaf 101717107974297)) (leaf 48588161060)) (.fork (.fork (leaf 53926305) (leaf 138005152948451)) (leaf 472101184289))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 478275953455)) (.fork (leaf 54663675) (leaf 139105067180253))) (.fork (.fork (leaf 4456895) (leaf 107211444477955)) (leaf 50735906884))) (.fork (.fork (.fork (leaf 4276569) (leaf 72019286728707)) (.fork (leaf 57629541) (leaf 1084509830141125496230477217846))) (.fork (.fork (leaf 48682785) (leaf 132505178546321)) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 61029808365639)) (.fork (leaf 56138415) (leaf 846815668756404478836625424406))) (.fork (.fork (leaf 4522463) (leaf 123710025179345)) (leaf 400420168417))) (.fork (.fork (.fork (leaf 4407803) (leaf 96218610196615)) (.fork (leaf 42686259806) (leaf 1188499817268455153417153937504))) (.fork (.fork (leaf 51353703) (leaf 136905775456473)) (leaf 461765157637))))) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 44535120453641)) (.fork (leaf 55417431) (leaf 747749031476021552104815771662))) (.fork (.fork (leaf 4489629) (leaf 119311441272983)) (leaf 53689057392))) (.fork (.fork (.fork (leaf 4325759) (leaf 89620063739907)) (.fork (leaf 58384705) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 50403315) (leaf 134702322458677)) (leaf 455456154355)))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 66527500754985)) (.fork (leaf 56728311) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 47415999) (leaf 128106595147973)) (leaf 411561599739))) (.fork (.fork (.fork (leaf 4440451) (leaf 101716972740661)) (.fork (leaf 47514288148) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 53565813) (leaf 138005018271867)) (leaf 470490374939)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 31339772813353)) (.fork (leaf 55024167) (leaf 140204578791547))) (.fork (.fork (leaf 4473285) (leaf 114908697059469)) (leaf 51809779796))) (.fork (.fork (.fork (leaf 4309293) (leaf 85221748859011)) (.fork (leaf 58186665) (leaf 1124119076801860423673539772486))) (.fork (.fork (leaf 49633173) (leaf 132507192074449)) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 62129722466349)) (.fork (leaf 56367819) (leaf 931005867666333555936184696888))) (.fork (.fork (leaf 4563499) (leaf 124807791796355)) (leaf 405521064685))) (.fork (.fork (.fork (leaf 4424137) (leaf 99516876496949)) (.fork (leaf 44964896879) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 52254933) (leaf 138003542139035)) (leaf 464852542219))))) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 56630151028807)) (.fork (leaf 55810695) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 4506065) (leaf 123709085524113)) (leaf 390084141765))) (.fork (.fork (.fork (leaf 4407735) (leaf 95119231787051)) (.fork (leaf 38118957065) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 50796579) (leaf 136903762026649)) (leaf 458677773053)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 68727060930605)) (.fork (leaf 57105189) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 47994573) (leaf 130303739125805)) (leaf 419212944143))) (.fork (.fork (.fork (leaf 4440549) (leaf 103915459813421)) (leaf 49393565744)) (.fork (.fork (leaf 54139323) (leaf 139103322218653)) (leaf 473711993635))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 475188568873)) (.fork (leaf 54335955) (leaf 139104664461493))) (.fork (.fork (leaf 4440573) (leaf 103915996995637)) (leaf 50064736314))) (.fork (.fork (.fork (leaf 4276489) (leaf 69826438291503)) (.fork (leaf 57269049) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 48174819) (leaf 131403384938543)) (leaf 431159780145)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 56631493189671)) (.fork (leaf 55958169) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 4522393) (leaf 123709622493337)) (leaf 396124676821))) (.fork (.fork (.fork (leaf 4407755) (leaf 96210421899303)) (.fork (leaf 41206341687) (leaf 1183538385630951721292142985310))) (.fork (.fork (leaf 50976825) (leaf 136905372803241)) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 35737953542185)) (.fork (leaf 55073325) (leaf 140204713140347))) (.fork (.fork (leaf 4473315) (leaf 118207768879239)) (leaf 52480950366))) (.fork (.fork (.fork (leaf 4309361) (leaf 86322065793051)) (.fork (leaf 58383297) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 50042823) (leaf 133605897822307)) (leaf 452503003883)))) (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 65427854876711)) (.fork (leaf 56515293) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 5014111) (leaf 124808731320451)) (leaf 408205746933))) (.fork (.fork (.fork (leaf 4424165) (leaf 99517816021045)) (.fork (leaf 46574649350) (leaf 1242968575382764907675556429942))) (.fork (.fork (leaf 53002939) (leaf 138004481663099)) (leaf 466194883345)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 11545476112387)) (.fork (leaf 54712833) (leaf 140202833862863))) (.fork (.fork (leaf 4465183) (leaf 107213323526147)) (leaf 51138609226))) (.fork (.fork (.fork (leaf 4292945) (leaf 80823165411331)) (.fork (leaf 57826173) (leaf 1104319288916514748262704726078))) (.fork (.fork (leaf 49108821) (leaf 132506789388457)) (leaf 443643552467)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 62127843418185)) (.fork (leaf 56187573) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 4530727) (leaf 124802288115811)) (leaf 402030977763))) (.fork (.fork (.fork (leaf 4424089) (leaf 97318524526737)) (.fork (leaf 43085619283) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 51697809) (leaf 138001260109979)) (leaf 463241732871))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 48933703852041)) (.fork (leaf 55597677) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 4489713) (leaf 120407060602907)) (leaf 54225993848))) (.fork (.fork (.fork (leaf 4407687) (leaf 95111849812011)) (.fork (leaf 58384753) (leaf 1143928535577245169356555534414))) (.fork (.fork (leaf 50452473) (leaf 134705544077493)) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 66528440279095)) (.fork (leaf 56908557) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 47617695) (leaf 129207851573347)) (leaf 413038174977))) (.fork (.fork (.fork (leaf 4440493) (leaf 101716973658265)) (leaf 48453926946)) (.fork (.fork (leaf 53762445) (leaf 138005018599635)) (leaf 470893077275))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 476933612333)) (.fork (leaf 54532587) (leaf 139105067163771))) (.fork (.fork (leaf 4456879) (leaf 106115288703129)) (leaf 50601672770))) (.fork (.fork (.fork (leaf 4276567) (leaf 72018749857795)) (.fork (leaf 57613155) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 48551697) (leaf 132503030833297)) (leaf 440421933773)))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 61029808365607)) (.fork (leaf 56122029) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 4522461) (leaf 123710025162959)) (leaf 399212061403))) (.fork (.fork (.fork (leaf 4407799) (leaf 96218475782191)) (.fork (leaf 42548682827) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 51337317) (leaf 136905641205941)) (leaf 461630923525))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 40134925950981)) (.fork (leaf 55401045) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 4489627) (leaf 119311307448473)) (leaf 53554823278))) (.fork (.fork (.fork (leaf 4325757) (leaf 89619526868995)) (.fork (leaf 58384695) (leaf 1134023806189555049689116655690))) (.fork (.fork (leaf 50255841) (leaf 134702322327605)) (leaf 454248047345)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 66524816023605)) (.fork (leaf 56711925) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 47235773) (leaf 127008827564131)) (leaf 411427365627))) (.fork (.fork (.fork (leaf 4432411) (leaf 100617059377319)) (.fork (leaf 47380054034) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 53385567) (leaf 138004750229731)) (leaf 467805692693)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 29140078338053)) (.fork (leaf 54893079) (leaf 140204578660475))) (.fork (.fork (leaf 4473269) (leaf 113812943986823)) (leaf 51675545682))) (.fork (.fork (.fork (leaf 4301323) (leaf 85221614641283)) (.fork (leaf 58039191) (leaf 1119166712108040132263515553860))) (.fork (.fork (leaf 49485699) (leaf 132507191861423)) (leaf 450892194535)))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 62129454243913)) (.fork (leaf 56351433) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 4555249) (leaf 124806583574659)) (leaf 405386830573))) (.fork (.fork (.fork (leaf 4424133) (leaf 99516339658901)) (.fork (leaf 44562194537) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 52074687) (leaf 138003407855771)) (leaf 464718308107))))) (.fork (.fork (.fork (.fork (.fork (leaf 6425) (leaf 56628540203047)) (.fork (leaf 55794309) (leaf 822053845287149898848545570828))) (.fork (.fork (leaf 4506029) (leaf 122609976631447)) (leaf 388607566527))) (.fork (.fork (.fork (leaf 4407731) (leaf 95118829920301)) (.fork (leaf 58399683) (leaf 1168690358751333830316596461656))) (.fork (.fork (leaf 50780193) (leaf 136903761928345)) (leaf 458543538941)))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 68726792233005)) (.fork (leaf 57088803) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 47978187) (leaf 130303739076653)) (leaf 419078710031))) (.fork (.fork (.fork (leaf 4440541) (leaf 102814874558491)) (leaf 48990863402)) (.fork (.fork (leaf 54122937) (leaf 139103053717661)) (leaf 473577759523)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 475457037097)) (.fork (leaf 54499815) (leaf 139105066770555))) (.fork (.fork (leaf 4456857) (leaf 105015105675311)) (leaf 50333204542))) (.fork (.fork (.fork (leaf 4276553) (leaf 69826975162455)) (.fork (leaf 57449295) (leaf 1074605100974805312646807699506))) (.fork (.fork (leaf 48338679) (leaf 131404458745903)) (leaf 437334549187)))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 57731273482311)) (.fork (leaf 55990941) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 4522397) (leaf 123709890928797)) (leaf 397601252055))) (.fork (.fork (.fork (leaf 4407775) (leaf 96214716915759)) (.fork (leaf 42280214599) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 51157071) (leaf 136905372803301)) (leaf 461362455301))))) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 35738221977645)) (.fork (leaf 55237185) (leaf 713101823203226734181090525200))) (.fork (.fork (leaf 4473337) (leaf 118211393167559)) (leaf 52883652708))) (.fork (.fork (.fork (leaf 4325697) (leaf 87421576536091)) (.fork (leaf 58384685) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 50075595) (leaf 133606032564323)) (leaf 453979579121)))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 65427989127267)) (.fork (leaf 56548065) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 5021876) (leaf 125909316427875)) (leaf 408742683381))) (.fork (.fork (.fork (leaf 4424185) (leaf 100615582834823)) (.fork (leaf 46977351692) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 53188935) (leaf 138004481728715)) (leaf 467537224469)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 18144022454295)) (.fork (leaf 54860307) (leaf 140204577906811))) (.fork (.fork (leaf 4473241) (leaf 111610833232003)) (leaf 51407077454))) (.fork (.fork (.fork (leaf 4292987) (leaf 85214231765019)) (.fork (leaf 58006419) (leaf 1119161876109595754168954421316))) (.fork (.fork (leaf 49289067) (leaf 132507057823917)) (leaf 445120127705)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 62127843434573)) (.fork (leaf 56318661) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 4538769) (leaf 124805778268291)) (leaf 402433680099))) (.fork (.fork (.fork (leaf 4424105) (leaf 99509627953203)) (.fork (leaf 43488321625) (leaf 1208304440340565946931072008296))) (.fork (.fork (leaf 51878055) (leaf 138001528610971)) (leaf 464449839883))))) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 52229017165851)) (.fork (leaf 55761537) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 4506001) (leaf 121510599237829)) (leaf 54628696190))) (.fork (.fork (.fork (leaf 4407707) (leaf 95115071070253)) (.fork (leaf 58384765) (leaf 1148880900271092483464258715728))) (.fork (.fork (leaf 50616333) (leaf 135801968418967)) (leaf 457201197817)))) (.fork (.fork (.fork (.fork (leaf 4260129) (leaf 68723570810925)) (.fork (leaf 57056031) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 47797941) (leaf 130303738617901)) (leaf 414648984323))) (.fork (.fork (.fork (leaf 4440517) (leaf 102814740209691)) (leaf 48722395174)) (.fork (.fork (leaf 53942691) (leaf 138005287166179)) (leaf 472235418401))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 478410187567)) (.fork (leaf 54680061) (leaf 139105067229307))) (.fork (.fork (leaf 4456913) (leaf 107211712913411)) (leaf 50870140998))) (.fork (.fork (.fork (leaf 4292897) (leaf 72020360470531)) (.fork (leaf 57645927) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 48715557) (leaf 132505178595473)) (leaf 443375084243)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 61029942616163)) (.fork (leaf 56154801) (leaf 851768033450251791294591041560))) (.fork (.fork (leaf 4522465) (leaf 124801482793059)) (leaf 400688636641))) (.fork (.fork (.fork (leaf 4407807) (leaf 96218744217647)) (.fork (leaf 42817151055) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 51517563) (leaf 137997233135739)) (leaf 462973264647))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 44535523156041)) (.fork (leaf 55433817) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 4489645) (leaf 120406926254107)) (leaf 53823291506))) (.fork (.fork (.fork (leaf 4334095) (leaf 91819355463811)) (.fork (leaf 58384717) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 50419701) (leaf 134702591025205)) (leaf 455590388467)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 66528037642343)) (.fork (leaf 56875785) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 47421063) (leaf 128108474425541)) (leaf 411695833851))) (.fork (.fork (.fork (leaf 4440475) (leaf 101716973494325)) (.fork (leaf 47648522262) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 53582199) (leaf 138005018534011)) (leaf 470624609051)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 34636831121435)) (.fork (leaf 55040553) (leaf 140204578857083))) (.fork (.fork (leaf 4473289) (leaf 116008879808643)) (leaf 51944013910))) (.fork (.fork (.fork (leaf 4309295) (leaf 85222151577731)) (.fork (leaf 58203051) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 49682331) (leaf 132507192107217)) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 62129856897071)) (.fork (leaf 56482521) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 4972718) (leaf 124807926014083)) (leaf 406997639919))) (.fork (.fork (.fork (leaf 4424157) (leaf 99517413531813)) (.fork (leaf 45099130993) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 52435179) (leaf 138003676356763)) (leaf 465926415121))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 56630687899719)) (.fork (leaf 55827081) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 4506093) (leaf 123709085573265)) (leaf 391694951111))) (.fork (.fork (.fork (leaf 4407743) (leaf 95119232573485)) (.fork (leaf 40132468775) (leaf 1178595087991454503741959667804))) (.fork (.fork (leaf 50812965) (leaf 136904298930329)) (leaf 458812007165)))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 68727329169461)) (.fork (leaf 57236277) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 48142047) (leaf 130304812884013)) (leaf 425119245087))) (.fork (.fork (.fork (leaf 4440557) (leaf 103915996749877)) (leaf 49527799858)) (.fork (.fork (leaf 54303183) (leaf 139104127590573)) (leaf 473846227747))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xffc1c68299080e07bc14f840b07120a8c19a82eb057217e4301849f0942135433284890dfe0ccc33a85b9020e1a2408980f48e07002c00a8003001e001c00980110a9e005c0b482bd0de6059c166815f09a6126c24e84b109ee1c0c335823b01a2041412280eb0226093c06680f304b2098c1ec827107d20c9c2d385650dd617e42ff86828e2b00040058009002a001c009848b0a9e17842ba8303064e0fa413883d904c60964127824504761c0c37b82e48df3001c00985510aa60cb401e82bb050e1be41fb833508160a6414a83ff07f20cbc1f885a906511c3600380130a9e15442a9832d007a0aec150829b0ace15c42d1832706520cbc1f4840105060fe41f8470b8002002c00480150006003c003801309161234247854f0aa2154c178832d007a0aec150829b0c1217bc2f185310a5e14d419a832f06520bac1728303081610041c2829907f207a437d83ff071209c41fb81ef04d60fbc1c68265050207e412d8251048e08f41d8822f074a1bdc110823b04320914108824f041209641018263072609a4179826f0ace0f9c19347098002002c001800f0916123424782f10e120bcc3858221043208441048203072607e41c681ef0e260c0c38685310a5e0bac172838903d20e12386c003001e126438683208e2700040058003001e122c24684f909ee0bac172838903d20e12386c0010016001c009848b0aa21c3419486fd04e209ac1ec826504c6096c12c8251049e091c122823d04760ec4381822f0dee0b92386c0010016122c196870d052a0fe41f8828304f609cc1ed826504b60944123823d076208bc37d827107b2098c12c824f048a08ec38186f705c91bee13c86fb05011c36000800b00120054001800f000e004c00280110916123420b841f0aa615ac00b801902d20bc4196803d057a0aec150829b0de605940b382cd02be134c14c8407053e102c151840f05560ab419b861f0c3a188c1978335080211dc1fc83f1050609ec13983db04ca096c1288247047a0ec4117870d05ca126c24e84950e0619ac175823b076e03440828129026e0e1c12280eb022604d40a981ed049e032407d81170232053c1c582590da207dc131856507220f64100839707c6081c192820f042e087c1ce83a307521c3c388831108560be4340867f0b820afc2758333060211a4239862e8e23005c01882bd0de6059c29e85410d9219dc16c85210d791c3e0018005083e1bcc0b281670a1613b418484210c611c36000800b0006003c0038013000a0044246841f0a9e0bc4379816502ce0e1437b81e904760edc0f58389048a07b4175824f0716127c25084d504b207dc131839107b208041cb827107c6081c1f48325041e0c9c10b8565043e0e8c1d4870d0a1613b418484210c611c360028011002e05a401882bd0de6059c166815f09a619cc08381170286044c09a815301ea03ec094813102721c3421583110a7a150433686c909fa0b6435e85b30d111c3600980050022005c0b482bd0de6059c166815f09a60be4340867f0b6a132c34484fd0cd51c2e00480150006003c0038013093215442a9832d007a0aec150829b044e08b41d7823b048a093c12c82630e160c841ec827104f21bf4140832907de1c041fb832f07fe100414c83f9053e0fc42078283066e09ec30c827306060f6c1d28265045e096c1d88251048e08f2385c009002a000c0078007002615442a9832d007a186c2f785e30a6a0cdc19783290606103c1d2829f045e0a641d883ff047a0fdc12383ef04a20a0412d827904ca09c413547098002002c00480150006003c00380130916123424c854f0aa2154c178832d007a0aec150829b0ace15c42d184ab095a0c9c194832f05ca0bac200838507f207a41f88389050607bc1f4838d04e207e413581fd04ca080412d820704a2083c1238217047a087c1d88225045e08ac1d682390486093412b82610e0e0c0c37b823b048a093c12c826304d20f64137832107ce186c140833707de103c1fb829f05320ffa383c009002a000c0078499065a00f430c8535066e0c8420783d7053e09bc14c83e707fe0a041fb83ee8def0004005848d091e0bc41d282210432084410482030dee0bac256851109260bcc18582e3075e07841168385074607a410f81eb042e07b4107838b040e07dc10083908def0bc4382830b075e08b41d1821f042e083c103820103fa1bdc0fc838d03dd1c16000800b091e0bc4286851305c60bcc0f08393070a07e40f4838d03de0e22381c0010016000c007848d091e0bc427b84950956143c248830305d60bcc18582e3075e078411681e50746079c10f8387042e07b4107838b040e07dc10083908e03002400a80070026153c196803d0c3e169c19b8327081e0fa414f828305320fc414a83f88dff0cb401e82bb05420a6c20083ff07f2101c1f88333050616fc13d83e306491bf60048015000e004c2a78553065a00f430e85a90aea0cdc1978327081e0fa414f828305320a1c1ff83f68df7001c009854f0aa60cb41f883ef05060fdc1f483ff064e169c19746f98012005400380130aa2154c196803d05760a8414d860f0c160cbc194840107f20fc237bc0010016123c1788387071207b40f4838b070a07dc0f0839105c612a417946f58012005400380130aa600f430c85ed066e0cbc20783fd08120a5a379c16302c1) (ReplayFast.packedGroup 5 0xa8414d86f3059a057c185870903c20b8c2648491092612a417282eb05e6078c0f3838703da0e2c0fb83910402081c1078217043e089411583ad0472090c126825704c21c2c2ee85df0c12186c2f785e30a6a0cbc194830308020e8c1fc822d075e08ec122824f04b2098c134826f04ee09fc1f683f507fa0a5c14e86f505321bec13883e104d60c94132825b04a20f0c12383b70df21c5415882a3081a102419b85cf06691be6008801702d20af437982cd02be134c33786cd026e054c0a746f58012005401e82bb053e102c20783350b9e0cda385c009002a000c00780070026004424c84a70aa2154c00b8169065a00f415e82bb05420a6c37982cd02be134c19083d704de09dc13f870b060619ec1d180b7045a03ac1d780d1047619bc122824f04b2098c1ec827104f20a0437a82830df2173c37e832907e21c041fc8401065d1bd600380130a9e15442a9832d04f60fa413983e3064e0f6c19285750b4e0994194832f04b60fbc12883c307ee091c1ff83b705321c5414f82b105451c2e0048015001e001c00985510aa60cb401e82bb05420a6c2eb86070c3217b42f085d3065e0ca420083ed07f20fd41fe8297053a1c2c37d8299053e102c20783350b9e0cda385c00700260014008854f002e05a415e86f302ca059c166815f09a609c41f083d9064a098c1e78259049e0f04122823b076a0ebc11683a7044e08841ce8219042208241cb870b066e1bd4383840d066a0c9c15682b108ee159438787150cde04140948137022604d40a980fb022e04640a78711062210ac17c84cd0cfd1c560018415086e00a4168853d0a7e0c4418b8449087a190a385c009002a000c20f8437002e05a401e82bd05761bcc0b382cd02be120c2e783350816102420282a3057219942448487090a0ccc18f83010b7216fc29284e90cf21a2c06980eb01791c26000800b00120054001800f000e004c245848f0932153c2a8855305e20cb401e82bb05420a6c0f281e70e12185c24185cf0e160c8437c828304f609cc1ed826504b60944123823d076208bc38a83290e060b941c281e90dee0c0c30385ed0e260cd419781ef081610041c6829907f207e41ff86fb03fa0fdc138820107de0f64103828104c6083c12c8217049e087c1228225047608ac1d783ad045a08e411382430442093410c82570422098410483d7040609bc1c983e705e6159c19346f78002002c001800f000e004c008848d091e107c21b854f0aa6005c178832d007a0af415d82a10de6059c1d286f7044208ec10c82450422093c10482590406098c1ec827104f21c341f4828105e60c9c1f783930b4e15941fb81f9065e)) (q (ReplayFast.packedGroup 3 0xf415d82a105361bcc2b485730b4a143c288832706520cbc17282eb08021c141fc820307e20824141821107d208641388221044e08b411982390486093412b82610e120c841eb83d904de098c1f382590502093c1f7824507ee08ec1ff8235053208bc37a83a50c0e0c0a384c0010016002400a8003001e001c009848b091a153c2a88553065a1bcc2b485730b4a143c288832706520cbc17282eb0e0a080c10482110432088430485350dea0c0c14c83a507fe08bc1fb823507de08ec140824507ce093c137825904d2098a379c0010016002400a8003001e001c009848b091a123c2a8855302d20bc4196803d0576) (q (ReplayFast.packedGroup 2 0x122c24684990a9e15442a9832d007a0aec150829b0de615a42b985a50a1e14441938329065e0b9417584010e0a0fe410183f104120a0c10883e9043209c411087090c361864190830307b20e94131822f04b208d4127824504751c26000800b00120054001800f000e004c245848d0932153c2a88553065a) (ReplayFast.packedGroup 0 0x40058009002a000c00780070026))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x10001000000001000000000011202000100010081000000040400800291010260 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10001000000001000000000011202000100010081000000040400800291010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x18497001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0xa0000000 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x1c1c19486f9066a0fe423b848107e2198c141847b04f60c5413983bd07b60944132825a8e0f002400a803d05761bfc14c829f0816103c305861d066a173c19b4703800a1bfc21c84190e051bfe00380130a9e15442a9832d0dfe0a541fc8707065216a42ba832f064e0ffc1f483f7050e0a0a383c0070026153c2a9832d0dfe09e414083ef07e20fdc14183ff07d20cbc2d383268e07001401e82bb05421bcc0b2816708361bf42dc84ed09e60a64203829f06660a8c23682a50c511bf600580150006003c0038013000a004424c85510aa612e425284a309f614cc00b8169001a0c0c190832d007a0af415d82a105361bcc0b28167059a136c280815f09a61bec37e86f70cfa1bd418586ff04f20a043818667099219ac0688105025204dc0758113026a054c05c80bb017e032407a80fb022e052433b8673095e139c383870906520fbc1fb87050b4e1594197840107fe0fe414c83f1053e102c14182a304f60ab413983db04ca096c1288247047a0ec411783a50e16085c1078207072a1c0420c842b0e1a184434484e10d0d1c36001800f000a004425c84fb0a6600c418186f302ca059c26d85010df607fc102820d042a08741d086f70cfa0b6437a830b066a11dc3868309074e0ebc1db83110a561504360470d8006107c3798165084618c2380c70105f11c2e001800f000a107c27d83030de6059410f839d07460c041d483090842109c21286308e0b001c009854f065a1bfc193870507d21be414183f907e11c2600480150006003c0098011094e107c27d81690de60b340af84d30bd618742f286930d091c1e008801f02d21bcc0b382cd0a02057c26982c50d291be60048015007a0aec14a86f90532173c20583348e0b002400a8007002615ac37e86f50c1e182c368470380120054001800f000e004c008856b097214cc00b8169005200c415e86f302ce0b3426d850102be134c37e86f70cfa0b6437a80b101da0554075811302ba034406980d901be043c0ac866d0cd619dc1688519099e152435b852b0d82183c305860d0da2159434147018016000c007801109721294251801702d2003415e86f302ce0b340af84d30dfa1bd426f87010cce02c407580d101ae19ac265867e8e03004425c801702d20af437982cd02be134c26484cd0cd619fc094813502311bfe000800b0006003c008848b091a123c24c84b9094a128c27d8533002e05a417282eb06060c8415e86f302ce0b3426d815f09a61bec0ff8205041a085410e83a104561bf417986f506160eb411c8243049a095c13083d704e20f841ec832504c60964127824504760ed41d7822d074e0e8c10f839b042e083c1038201072a0e440fb81f303de0e240f4838503c20b8c264866b025204d408b81190dfe19dc3398541095e0c4421582f909be19fa37fc003000e001420b841f0de605940b3841b0a1613b427a84f306120c0417c8421084e10ec3188059012201a404d8041010a18bc23386288deb00040058003001e001c00980050022122c246848f0932153c2a885530972129425184fb0a6600c417282eb06060c84196803d05761bcc0b2816709b6140437e82f30dee19f416c85690ae6169428686f5064e0ca419782e304e207841ec838504c607a412c8389049e07bc0f981f707220804103820f042e087c1d1822d046608e412183bb049a0c5412b83c904c20f5c13783e107ce0c9414085fd0a8e0fbc18e83f707fe0a6414f840b05460cd415b847708f611fc33146f78002002c001800f0022122c246848f093212e425284a309f614cc00b8169001a0b94175830306420af43798167059a057c26986fd05e6035407880eb022602c408281090cda19ac26484cb05c6199c0f086f5070a09c40f483d90712098c0f7825903e6093c0fb8245072208ec1008235040e08bc10783a5042e088410f821907460844116820904660e5c11c83b50486093412b826107ae0f84192853d062210ac17c84df09e619fa37ec0010016002400a8003001e001c00980110932107c21b854f0aa2154c25c84fb0a6600e41818321065a00f415d82a105361bcc0b384db0a021bec0ff8205041a085410e83a10456155c2ad85670ae2168c289832706520cbc1858401075a0fe411c83f104860a0c12683e904ae09c413083d907ae098c1e7826f07c209641f38325049e0a0412283bb07de08ec18a83f7075e0ffc1168299080e0e8c14f840b07360a8c20782af05721bf431185fd066e19f424180d50cca03ac24482e1090e121405e8333063e0c042dc85250d191bf600080050022104421484b9002e05a40148031057a1bcc0b382cd09b614040af84d3066a11ec37e86f70db203fc09f811302a604140a3866d0cfa0b4416c863e8dfb00040088411085212e400b8169005200c415e86f302ce0b3426d850102be134c079813b0226054c08281470cda19f416882d90c7d1bee000800b0006003c245848d091e129425182e505d6078c0f3838703da07c40fa81fb071e07dc17981f3095207bc171838903c207a41c246f98012005400380130aa600f415d82a105360a542008299065e0a7c30f840f066d1bde0058013002212e40b486f302ce0b34280815f09a615542ac86828deb001c009854f0aa2154c196803d05760a8414d85690ae616941938329065e0fa4200828307f20fc2379c16302c1) (q (ReplayFast.packedGroup 2 0x101c14f83330546103c15c86fb0c460cdc24184890cc91bee001800f000e004c00280110932154425c84fb0a6600c41818321065a00f415d82a10de605940b384db0a021bec37b867d05b21bd418586fd0b7213cc37f8299080e0a7c205833305460adc38182f9072a081c1078217043e0e8c11683af0476) (ReplayFast.packedGroup 0 0x9002a000c20f8437007a0aec15086f302ce1bf42dc86ff0532)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x10001000000001000000000012202000100010081000000040400800291010260 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10001000000001000000000012202000100010081000000040400800291010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x18497001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0xa0000000 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x126c24e84b10a2e13dc297866d06060c840688105025204dc1d180eb022604d40a9822d016a031406680f301f6045c0a783af04760914127825904c60f64138870d065e0ffc1478289050a1bec19485eb0c1615d419383eb04e60f8c1ed832504ca096c12883c3048e0c5c1db86b10622149c2a086c905b21af429086770cea13d433846fb802a001c00980110a9e05a43798167059a057c26986fb07e20994141825b04f60fa412883c307c60c9c1238317064a15d42b283b70622150436586130dd617e42ff86828e1b002400a8003001e001c00984a7082e153c2a8801700620af437981670c1e169c2d4832706520fa414186f704e60f8c1ed832504ca096c12883c3048e0c5c1db83110a821b2436582d90d7a152c29086770cea13d433846f58016002400a8003001e001c00984a70aa6003437a832f0bde17b42d1867b0cce04ac09a81148deb00040058009002a000c00780070026004424784a70aa2005c0b4800d057a1bcc166815f09a60ffc1478289050a1bd417986670e1602c408a822d01d604d41d780d1025608ec33782450a320c5c1e1825b04ca1bec19485e30bc219ea37dc003001e12641f8828304f609cc37d83db06411bd600480150006003c00380130022126425384170a9e154400b816900620af43798167059a057c26985670ae21bd4193832904e20fac37d832107ae0f641f08263064a096412783c1048a0c5c11d83b50a320ebc188866f045a15040688105025204dc1d180eb022604d40a98303016a03ec08b814f0c0e1b2436582d90d7a152c29086770cea13d433846ff8002002c001800f000e004c002848b082210a424c8415083e10dc228855108be005c00f8025004e0af437981650cb2019403f8095014601a4040809b015e010c022806d01060294053863b0c4e0b2c31b82c5084e0b3c3188643084610f431246fb8002002c00480150006003c0038013000a122c20884290932105420f843708a2154422f8017003e009c01482f1057a1bcc0b285dd0bbe182430d852f0a6a17641728303070a0e8c0f4822d07120ebc0f7823b071a09140fc824f04b2098c134826f0df60b4432c806500fe025405180690102026c0578043008a01b404180a5014e18ec3138637058a109c16786310c86108c21e86248df7002400a80070026001400884510a9e117c00b8169057a1bcc166815f09a61bec2b386f5064e09c41f083e704d60c9414082650d9a0fbc12d814f051a0f0c0a983fd026e0a5c337829d0a320c5c22b865905660a8c2068409066e173c19a46fb8002002c247800d05e6199c1c980b1040603ac10480e104221b3410c832504420f8c1d2826b045e09941d8825b047a094412346fd8002002c00a8003001e001c009848f0932153c2a88553001a0bc438282e303c21c1c0f6838b03ee1c241008207041e085c10f822504560eb411c83bb049e096413186fd04e21bd417986fb06520fcc14286ff064e169c19783ff051e0fc4141827b04e60f8c136832504ce097412983bf0e1608b41d7823b076e0ef412883c504b61c0413283db064217742ef85310a5e1b3433380e101d602c2385c0010016000c007848d07461c2c18184f905d51bee00380130aa616a437d832f050a0ffc14782888e1700040058003001e122c178822707460884181821909ee08441728209070a080c0f48393071207e41c681ee8e130004005848b091a123c17881fd072207e4179838d095612b40f782e505d60e141c481e88e0f0004005848b091a1be40f381eb070e07a41758385092a0b92382c0010016001c009848d091e15442a9816905e21bcc166815f0df2079c264849309520bac179838703da0e2c0fb83910402081c1078217043e089411583ad04720eec127825904c61bf41388705065216a437d832f050a0ffc14782888e0b0054001800f000e004c008854f0aa6005c0b482bd0de6059c166815f09a60fcc14286ff064e169c2b2832f07fe0a3c1f8828304f609cc1f1826d064a099c12e8253077e1c142ee85df0a6a0c0c1d1822d075e08ec1db83bd078a1c0433786cd026e054c0a7470580120054001800f000a004424c841f08a2005c0b482bd0de605940b382cd0836057c269832107b6099412d825107860ef411d83b5075e08b41d38227074608841ce83030432181c1088209072e1c043378105025204dc089813502a603ec08b8119029e1c1428584f509e613b4184830105f2109c21d84590c6218a4048809b01091c1600b8031057a1bcc0b3870308560c442a086c90cee0b6429086bc8e07004400b8169057a1bcc166815f09a60be4266867e8e03000c0028415086e114422f802905a214fc29e83170622116c21e86570c86019403480448dff002400a8003001e001c00984990aa60fac1f4827305060fc414783ff065e17bc2f6832106060f6c1d18265045a096c1d78251077a08ea37ec003001e126413583d904ca0c8412d853504a20c0c1de83a304760ebc11646fb80120054001800f000e004c24c854f0bc617842ba832106060c9c1d183eb045a09cc1d783db047609941de825b04a11be6000800b091607940f181e105ca124417146f7800e004c2a7855307e60fc4142828f07d60ffc19385a7065d1bd600380130a9e15442a985670ae2168c1938329065e0fa41ff8283051e0fc2379c16302c1) (ReplayFast.packedGroup 6 0x8ac379830b0aba157c2b485730b4a143428785110a260c9c194832f05c60b9417582f3080207841c2829103d20fcc37a8389050a0a640f783eb053e102c1c682730546103c0fc82a905660ae437e870d07261c043818321060619ec101862307b602dc104833504ca03ac108847d04b6037410c865b04a2088416d845b048e0e94352822f06220edc11a46f38002002c00480150006003c0038013000a122c24c8415083e10dc22885510aa6117c00b801f004a009c01e82bd05760a8414d86f302ca059c1d6823904861bdc14c8407053e102c151840f05520ab415882b3056e0ae437e83210e1a0c0c1d1822d075e08ec12286fb065e1004148871306520fcc142827d04ea0f7413387010e06188c19a847d08ee196432d846f08b6116422383330c4a16e4028808300d2026c021808f0126189c162863109b2198c38882cf0e1e190416586348e23002c001800f000a0044253801702d20af43798167059a057c269864508f21c4409a8129025619bc3368519093a12ec27e83170cf60f0c24f84a109aa0f34339831d020e172408980f50d111c4600b82bd0de6059c08b81270e2209441e6831d0a4216f433b47038006107c21b845f0cca0cda380c003000e00140088415083e114422f846708c6196c25a862c8e27002400a860b0c3a0cd42e783368df7002400a860f0c3e0cd42e783368e230014228845f002e00cc15e86f302ca059c12383bd076e0c5422e86ff0cb6114c23782db06220ccc2dc85bb0cee16ac372470d801200543038619066a173c19b46fd80120054304861b066a173c19b46f78002002c00a8003001e0014008848d091e005c0b482f1057a1bcc166815f09a61be40f3829505221bdc37e82730e1a132424884a90a1a1c14175866f05e60c541c380d1020a04a409b845d0e1e07b40758113026a054c37f838b016602dc05c80c3018a031c06480fb022e046408f814f08a607dc1c88201040e083c10b87110bba177c29a85d90d9a0c0c19283a307c608b413583af04ca08ec12d824504a20f0c1238317076e1abc28d83108e23002400a8003001e001c00980110932129c21b856b0de6059c190867b07b6175c30386190bda17842e882650da2096c2b28251048e1c4437d832507c60f641318259049e0f041228317076a0c4428d86af0e26148c36346fb8006003c2538437002e00c415e86f302ce1bec12283b50622150438086c90d961b1416c85230d7a148433a46fb801600440b480310de60b340af84d3049e0f0c12c831707a21c0418883b7075e08b41138221073a08641088209072e1bec2a18545063e1c0c38985150d0a162436682d90d791c4e00b8169057a1bcc166815f0cd2160c3584711804a0b2c35547038006001420b841f08a2006c37981650836139c29483010e0610ec20e846108b20b04314862f00aa01a402046fb8006001420b841f08a2005c01882bd0de605940b3841b0d921b2c16c854b0d7a0c7c29086750cee139c27984ed06020be421d846108b218a4317805500d20102380c013002e0af42a0851b0d4615bc35446fd8002002c002848d00520bc417181e10e0e07b41c581f70e120804103820f042e087c112822b0e1a0bac37a82d10e160c5422e86fe8e171c2c37e830a8e17000400580070026123c2a785510aa615a42b985a50a260c9c194832f05e60ffc385828f045a0fc4119828304720fa41dd8271049e09ac12c826504c6096c134825107860f841de8325076a1c0237ac0010016000c00780070026122c24784990a9e15442a982f10dea0c2c2ae855f0ac215a42b985a50a1e144c1938329065e0b9417983ff070a1c2c14781e9045a0fc41c48233050607bc11c83e9071a090c13881f9049a09ac1c9825704ca080c130825b04120944108821904421bec387831507760ef4127823b04b208d4131822f07b20e94190853506051c3e002845d08ae1bfa37dc003001e00140088499002e05a415e86f3059a057c26986fb06420f5c1ec83e104c60c9412c824f078209141dd8317076a0c5428c845d0dfe19bc2298129062204d42a0811f0d451bee00a8003001e004400b8169057a1bcc166815f09a6177c29a8303074a08bc11a823b048a0f0c18b85190cde1abc06880eb01891bd6000800b0006003c00380130916123c24c854f0aa2154c17883ad0472090c126825704c21bd42b485730b4a143c289832706520cbc17282f307fe0e1414781e907e20e2414181ef0df60fa41c6832104e207e429a826b07260c0c132820304b608241288211048e086411e8221076208bc1d246f5800a1bf437a831508ae117437f46fb8002002c0038013091e153c2b48513064e0bcc1f4870b04e208b41ec83af04c608ec12c824f04891bd600286fd062a117437f84530de91c36000800b0006003c00284990052127c25084f90a621444181832106161bf41d18315045a117437f83af05a2114c22b823b048a093c386825907b2098a37bc0070026153c2a8855304f60a0c37b83290b5215d4197832707fe0fac147828905091c36008801702d20af437982cd02be134c13983e307b60c94132825b04a20f0c1238317076e1464188866f0a8204a433a8135022d1bd6000800b00120054001800f000e004c008848d0932129c20b854f0aa2154c00b816900620af43798167059a057c26982eb0dea)) (q (ReplayFast.packedGroup 3 0x2c37f83150a1a1c1c18546ff800a00a437c8201040e083c10b821f0de60b4422e86fe8e0f00f4383870505320a7c151840f05520acc15c87010e051c1614a82910e091c1e0048015000e004c00284510aa6117c014803d05760a8414d86f90402081c1078217043e1bcc168861f0c460cbc20082910e0a0a6414f840b05460cd4159847d0cb11be6000800b091a123c17886f903ce1c1c0f082e3092612a417582f3070e0e440f681f707151c1e17887070e1207b40fb838a8de700040058009002a000c007800700260014245848d091e126425384510a9e15442a9845f002e00cc178803d057a0aec150829b044a) (ReplayFast.packedGroup 2 0xdf20804103820f042e087c37986ff062a1c1c17181e10e020a6414a82910e151c060048015000a114422f8029007a0aec37c8201040e083c10b821f0de60b4414f840b0546103c15482b305721c0432c870308fa188c19a47078002)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x10001000000001000000000011202000100020081000000040400800291010260 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10001000000001000000000011202000100020081000000040400800291010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x18497001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0xa0000000 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x4c00280110852126420a841f08a215442a9845f0972005c017803100720af4379816709b61404170846508c618b425e84b50df6044c07880f301ea040433e82d90e1604a409a81170242049409386770ce60b5c296863308a60c5438886630e1e1984243831e8e2300540038013002215ac25c81690de6059c166850102be134c30685fd0c2217ec34186bb09be159436a86e88e1f0054001800f000e004c24c84fb0a660c0c1908709066a102414b8293051e0a24142827d04ea0f741e9825b04a20ef411d870d040e083c10b821f074608b41d7830b0ae61694375470d8002002c00a8003001e001c00980110916123424784a5094613ec29982e505d6078c0f3838703da07c40fa86f302ce136c28087090e1a1bac2fa85a30be21a2417984df071e0e5417c470d8002002c00a8003001e001c00980110916123424784b9094a128c0b482e505d6078c0f3838703da07c40fa86f302ce0b34280815f09a617a42b8868305e6137c1c7839505f11c2e000800b0012000c0078007002600442468413085212642a885530972005c0b48029005600bc15e86f302ce0b3426d815f09a619b433582d10a3218cc16b86770286054c09e86b70bfa151c3318661090e193c32482d30c8d1bee0008011085212e400b8169005200bc15e86f302ce0b3426d815f09a60414083866d0cee0b4416b86328e13000400480150006003c0038013000a00442148499083e11442a8855308be12e42998017003e008c0b48029005e00c419082bd0de605940b382cd09b614040af84d30e06185c30f861d0c460cbc19483ff051e0fc4141827b04e60f6c132825b04a21c2423384650df6198423e84770cb61c1403f80950146020404d80af00e6021c05280a70c4e0b1431884d909da108c331862505b20b2433e80f102260414083866d0cee0b4416b86328df7013403880690102019403c86fe8e13000400580090006003c0038013000a0044245848d091e126420b8415083e10dc22885510aa6117c25c84a5094613ec00b801f02d200a417282eb0606078c0f3838703da07c40fa82bd0de605940b382cd09b6057c26986fd05221c24330804d00e201a4040805100a60164032807900fa1c1c31386570cb60b14213863105a215dc25a845d09da108c336862d062a189406881050252110c1de843308aa03ac089813504760314079811702321bd433b867305e614b41c7864d063e1bdc26f82f90df60e5411682070746083c10f82168e1300040058003001e001c0098005002210442098429094e105c20f843708a215ac22f84b9094a005c00f802302d200c400682e7067205ac0b7803b057a0e0c0ef81dd03b61bcc0b28167059a106c26d850102be0bb4269833d05fa05dc0bd8181030e11f423b83050e0a1c1c32d806500fe028c0348081015e012c0358073014a029c315862709860b14318865309ae136427684230cc6189416c82c9085a19f406a80f1025a03ac0898135016a033c0828107021e0474336866b0cee19cc26485190996141c2c0852d0ce21adc17b83070656150c2a6834706fe0c8c377818f03a616dc1a781cf05fe0d540e5819706f60d6c0e0835f037606d40d781a9034a0d94186855d0d2d1c1e00b82bd08b61164312470580060014008841f08a2117c25c8017003e05a40148031057a1bcc0b28167059a136c280815f09a601d40418081013601cc0478091012a189c32c82c50c620b4426c866d0cc6041416c811301e219f2381c009002a000c00780050022114422f84b90a66005c0b48029006200f415e82bb05421bcc0b382cd09b614040af84d30532101c14f840b0546103c15482b305721bfc3808623066a11f432c865b05a211bc3368333020a04a42dc8113026a03c407d81170cfa19dc16c85bf0b7a1b02380c003083e10dc22f8665066d1bfe0018007000a004420a841f08a2117c23384630cb612d431646fd8012005400380130aa600f415d82a105360a542008299065e0a7c205860f0c3e103c19a85cf066d1bee000800b0006003c245848d094a128c27d82e505d60c0c11a83af045e0c2c1d2850d04420b8c10c81e104220e1410481e9072e0e241c881ef03ee07ca37cc0010016002400a8003001e001c00980050022122c246848f0932107c21b84510a9e15442a9856b08be12e425284a309f614cc00b801f004605a4014803905ca0bac181832103c6079c1c381ed03e207d415e86f302ca059c16684db02be134c01f8079013e0aa40348081015e0a8c028805300b2019403880ad053e1894313829908b60b241628427052a196c32b8631052215dc23e845d05a21154276846b0cc20c5433686170cca0344082812905c2121c0758113026a031407981170232049409386770ce614b418f86f505e60e3c37b84df0aca16b417c83270daa0e5437482070666083c20282170526087c14783a3051208b4142823307d608e413983bb07b6093c1e882588def002c00a8003001e001c00980110932154425c84fb0a66005c0b4830306420af43798167059a14040af84d30d0616142f284d1099e0ca433f83f305f20a141ca827d040e09d410783dd042e0f4c10f825b0746094411683bd046608ec11c83af07760c2c1e1855f0ac21ac418b46f58016004c00884b902d21bcc0b382cd0a02057c26985550ab21a0a379c16302c1) (q (ReplayFast.packedGroup 5 0x13b402980590c4e109c318470380120054001800f000e004c24c85510aa614cc19087030dea1bf4302860f0c160cbc19483ff051e0fc4141827b0df609cc1ed82648deb000c0028011082a107c228845f00361bcc0b2841b0e1610e422c82c10cb612d4316803f00d2014c02a8627084618a237dc0010016000c007800700260014008848b091a123c20984290932107c228854f08be12e425284a309f614cc00b801f004600c417282eb06060c840f181e7070e07b40f881f5057a1bcc0b2816709b6140438586f90dfe1c24034805100a6016402d805f0e0e189431386570cb60b242298433085a0b1421386310aee0c5437d84d9022603c4079867d0dea0b642fe85fb05e6192c192838f063a07fc1e58205049e08341dd8215047208741d0822b04620eb411b830b048215a41258327078e0fa413083e107ad1c260048003001e001c0098499083e10dc2a8855308be1c24026804f0cca198237ec0090006003c0038013000a004424c8415083e10dc22885510aa6117c38486fd08ce116422287070df201443168069096612d4026804f0e0a199433046fd8002002c001800f000a0044245848d091e105420f845108be12e425284a3002e006c0b48029005e0b9417581e303ce0e1c0f681f103ea0af4379816502ce0b3420d84db02be134c38586570cb60b442bb847d096a1174336831501a2041409480eb022604d406280cd01e603d408b81190dea19dc33982f305ae14b41c786fd08720b04316803f00d2014c02a8627084618a237ec003000e00140088417082a107c21b845108be005c15e86fd05221c2438586f90dfe18b422187010cca013c04c82b900d2026c1518051011618943268455063e1bdc260870e8e030024001800f000e004c00280110932105c21b85510aa6005c01e82bd0dfa0a4438483370cc2103c026807100d20204028807d0c4a193422a831f0dee1304387470b8002002400a8003001e001c00980050022104424c841f086e11442a885530ad6117c25c84fb0a66005c00f802302d200c41818321057a1bcc0b28167059a106c26d850102be134c384806500fe025405182b300d2020404d80af054600fc023804b009a013c035806f00e6020c043808d014a029c3838627058a109c31884d909da108c235862505921c2c3808665081a198414e860508fa0a5c331862b05260b6425e84c3051e19f4329828901aa03c40968147087a10fc14280eb022604d40a9827d019a0414083811b027609d433586770ce61c341ee85190a5a081c18b831f041e0f4c10b825b043e0f0c1d18245045a08ec1d7830b0ae61694375470b80020024001800f000e) (ReplayFast.packedGroup 1 0x9002a0014228845f0de6059438586f50df21bfc38180690e12181423e84770cb61c1438347038006001420f84510de605940b387030a16)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x10001000000001000000000012202000100020081000000040400800291010260 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10001000000001000000000012202000100020081000000040400800291010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x18497001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0xa0000000 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x14008858b002e0af409b81410cda15e436f46fd8016000c007800700261264253854f0aa20034190867b07b202dc095827101d604d407281150df60c9c1f482830dfa0ca42b985710ccd1bf6008858b07e60fc4142828f07d60ffc1f18299064a1c242c886010dbd1c2e00480150006003c0038013000a004424c84a70a9e15442c58017057a187430d861906520c84181867b07e60e8c05b812b050a08b4075813501a2039408a870704760914127825904c60f6437d832707d60f8c19285910dbe15e433646fb8016001c009800d0ad2159c33347078002002c2478235075e08bc18583a50a26088417982190726084410482028df3002c0048015000e004c2a785510df20ca41f982850e0e0c2c1d682390486093412b82610df6155c2ac8567064e0fac385861b0c320c0c37e83a304c608b412c83af049e091411d470b80120054001800f09321c2c2c883250e1a181c29a870906420a641eb83ff07c20a3c1f483f105051c36004801506060e8c11683af04760914127825904c609a437e86090e011c2e00a8003001e0044253858b002e05a415e86f3059a057c33780d1026e055c075815302ba02dc05c814f02b61a1436f85d70c020c0c33d8709074617742ef8299045a1b341ff83af064a0a3c11d83f1048a0a0c12783e904b20f8413482628e0f00040058009002a000c007800700260014008848f094e153c2c58017057a15742af85690a260c9c17983eb0726080c104821104320884113822d046608e4121824d04ae0984383866f01a204a409b815701d604d40a9815d016e02e405e811f029e056c36f86dd0c0215f438583030cf60e942ee85df0c3608bc3668709046a0c9414c823b07fe0914147824f07e20964141826307d20f84134470b80120054001800f002212642c58017003205a415e86f3059a057c2eb86190a6a174c3428321057e0f5c13783e705020fbc14683fd052e0a743848299080a0ffc14783f105060fa413883e107b20c9413183cf04b2093c122823b076a08d4117822904460e7c10d821304160e643858409066a173c19b840d05561c3417c842b06221504351470d8006105c20f81690de60594166815f0b8613ac199830108d211cc317470b8006107c21b8039007a1bcc0b382a3081e0ae419b866509120b84243848506660c7c18085b90a4a1a3a384c009002a00f415d829f0816103c19a85cf066d1c1e001800f0932105421b80290b220b442c7858d064a0f8c383853506420f5c1ec83e104c60fa412c8283049e0f041f88245062e0a3c1da83ff06220a6421e829f0c860ac415147078012005418183a5045e08d411d8245049e096413182690dfa182430d87008df3001c00985730df20c2a382c00b00120054001800f000e004c253800d0bde17b42d285a30cf6199c095813502291bfe000800b001200540038013091e153c2a8816905e200f415d86f3059a057c37b81ed071607dc26484a90a1a0bcc18583910402081c1078217043e089411583ad0472090c126825704c21be419486fb0c1e187c2f785ed0b4e0c0c19383a3045a0ebc11d8245049e096413186fd07d60a141f98291052a0a6414f840b081e0cd42e783368df7002400a8003001e001c0098499082a10dc2a98029007a0aec150829b065e100414883f3050a09f437d83ff051e0fc4141827b0dfe181c30c853506420f5c381859105a2163c2c6832507c20f8c13c83d90502098c1f78259051a093c1e083fd048a0c5c14b83b5053a0c4421e864305620a8c2068409066e173c19a4703800e004c008856b0b16005c15e866f01a2055c075815d0192056c36885970dbd1bfe0048015000e004c008856b0b16005c15e8303074608b41d7823b048a093c12c826304d21bf4304861b0dfe03ac06486d10b2e1c0436f866f02b605740ab4701801200540018415086e00a42c882d10b1e163419283e107c609e4135828104ca0fbc12d828d04a20f0c1fe8247062e0a5c1db829d062210f432182b10546103420483370b9e0cd237fc00700260014008854f0b16005c15e80d101ca19bc33585910b1a15e419286e107c20f8c1f4826b064e09942c9825b04a2091c11e83b707620c44117842b074a0be411083970432084410446fd8006003c0088499094e162c00b82bd064219ec1ec80b707c603ac19280d10b2219ba37dc009002a000c007800700260044253841f086e15ac2c5803d05760a8414c8407053e102c151840f05620ae437d83370b9e199419a84890c12181c30083330cf602dc09580eb026a039409186e10b8e1b4237dc009002a000c00780110932129c20a84370b16005c01482bd0c361864190867b060602dc1d180eb045a03441d7866f04761644168858f0b1a091419283e507b6099412d82510786091c18b83b70c8610f418846f980120054001800f000e004c0088499094e153c2a9858b002e00f415e82bb05420a6c305861d0bc617842d48575064219ec181832f064e02dc1d1840101d608b414880d1075e19bc11d8591048a0c94127825904c60f641f183eb050a1bd414c829f0816103c19a85cf066d1bde000800b091612340f581e90dee0784171849109260b9417581e3070e079a37bc0010016122c24681e5070a079c1728387092a0baa37ac007002615442a9828907e60a3c19483ff0b520cba379c16302c1) (q (ReplayFast.packedGroup 5 0x103c15c833709121992383c001000e004c214854f0066003413983e307b60c9413283d10a8a15042a1825b063e1a5c12883c30da6091c1de831705b60edc18a8441062210bc3878633008a01a402d46f9802a001c009854f0df20ffc14783f105060fa419385750b4e1baa385c001001200540038013002210a42a785510aa6162c0b48033001a1bcc166815f0c3e1874311832f0e060ca428c86f907fe0a3c1f8828304f60fa413983e3064e0f6c192859704ca0f442a285410a861b7c12d831f022209441e18113048e0ef418b80f701fa0edc18a84410d2e0c44369842f0e1e0b6c319804500d2016a37cc007007a0aec15086f302ca0a64203829f08160ccc151833509020ad432f84670cb91c160048015000e004c2a88553005200f415d82a105361644168858f0b1a0c941f1827b05061c1430f861d065e0ca420083f105220a3c1f983ff050a0a6413e829f07ca0a8c1ed82b104ca096c12883c3048e0ef418b83b7062a1c3c18847058012005400380130a9e15442a9803d05760a8414d87050652182c2d485750e120cbc193829908020fac14886f505091c160048015000e004c2a7855307e20a3c382832f0c1e169c384832705320fac14a828505220fca382c003000e105420f8437007a0aec150829b08020ffc148829907e60a7c14282a3081e09f415882b9066e0f9433283db08ca0994321825b07860c5a37fc0010016002400a8003001e001c0098011091a12642a785510aa6162c0b482f1007a0aec150829b0de6059c166815f05d61bfc17181e1070a07a41c481ef071a07e40fe8201040e083c10b821f044a08ac382832f08020a4437c8519099e1c2c38385d50c0e178429a870906520c8414c83ff051e0fc414187010472090c126825704c20f5c13787130b22147419283e107d20c9c2cb85650df61a0c05880eb01b11c4e00180070026105420f84370a9e00f438686fd02a60c9c0a783e907ce09c41f0828107b20c941f78263051a09641fe824f07820a5c12283bb062e0a741da83150e220cd420482a3081e0ac415c83370cca119432184310c811c460008009002a001420884290062173c23d8337081a0abc158870f0622150436482d90c7a10c431f470f8006105421b843d085e190a380c0010016123c11983ad045a0c2c113851304420bcc10c83930422082410146fd8022162c2cb86fb0dbe02c407580e48e0f002400a800f000e004c008854f0aa2162c18183a3045a1c1c11d8245049e096413182690dfa17742ef86090bc61c24194829907fe0a3c1f8828304f61c043868153029e1b3419283e107d20c9c2cb86fb0dbe02c407580e48e1b) (ReplayFast.packedGroup 4 0x199418884890b8a0cca386c0010016002400a8003001e001c0098011091e1264253858b002e0bc415e86f703da0e2c0fb870b0bd2178c2f085730ae20c84181830b05e60e441008207041e085c10f83a3045a0ebc11d8245049e096413183d90e0a1c3436f815302b605140ae867b02ae126c336470b8002002c00480150006003c00380130022123c24c84a7086e153c2a8858b002e05a4017803105e20af4379816502ce0b340af86f703da0e2c0fb849f094213e429884ad0a220c0c19082f306160e441008207041e085c10f83a3045a0ebc11d8245049e096413183d904e21c1438681530286052c0a6814f02a219d433982d70b7213b427885af0e161c0414a82910dea0a1437c83290bd2182c2ba86df064e056c1f5815d07c6055c192866f0a8a150c28c86c50d9a0b6435e46f98012005400180070026105c21b854f0aa61bcc0b286f9065e183c2d38709064e0fa41f5828304e60f8c1f883db064a0a3c13283d10a8a15042a1829304b60f2c18f840504a20c74199824708e211d41db865f0622019c21f80690092193237cc009002a001c00980110a9e162c0b486f3059a057c37c83ff0c1e182c300828f0e061b7c1f8851902220a0c089827b07d203dc07e8707064d1c06001841f086e00f415d82a10532101c14f83330546))) (q (ReplayFast.packedGroup 3 0x57c385870d0b4e15a42b387030992127437e47118002002c00480150006003c00380130022123c25385510aa615ac2c580170042009c016803105e20af437981670dee07b41c581f70e161c3419483eb07d209cc1f1828307b60c941f88265051e096c14983ff04a20f0c14b8405065e091c14e85f50bde17b42d285a30be619ec181830b05e6126c24e851709220e44336820101a2055c10380eb02ba083c06080c502b6085c36e821f074608b41d7823b076e0ef418a8711059e1ad4358854b058e1a742a0856d0d920b6435e82d50a421ae2388c003083e10dc01e83170e220cd420482a3081e0ac415c83370e1e) (q (ReplayFast.packedGroup 2 0x127427b852f0956143c335830306420bcc18580d1020a04dc1c880eb0226054c10080b701f203ec0a78207041e085c10f83a3045a0ebc11d8245049e096413183d904e21c143798703064e183c30f870905320a5438882910dea0a12385c0010016122c38586ff05c91bce005800f000e004c0b486f3059a) (ReplayFast.packedGroup 1 0x800b00120054001800f000e004c008848f0932153c2c5801705e20af437b81ed071607dc386870b0936))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x10002400000001000000000011202000100014081000000040400800291010260 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10002400000001000000000011202000100014081000000040400800291010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x18497001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0xa0000000 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (q (ReplayFast.packedGroup 5 0x19ac2c884c9099e0c941f183eb064e165c2b485670d06199c06c80eb01611bee00380130022153c2c58017057a1bcc0b384db0dee0a1406881050252055c0758113026a057405880bb01ea045c092815b0cee19cc37d86ff0dc20fac2cb83268df7002c001800f000e004c00884a5094613ec019800d0de605940b384db0a020b6c37d85b50b4e15a42b386890cce138427386868df7001c009854f0ad61bdc14283270dae0fac2df83e306491bde0048015000e004c2a88553007a0aec37b829105120fcc14783290c1618742d4832f07fe0a6414f840b081e0cd42e783368dfb000c00784fb060608ec37e8235041208bc10883a504420862380c0150006003c0038013000a00442a884b90a66005c01882bd0de6059c26d85010dee0a4430085e90af60ca41f9828507d61c04068810502521bfc0758113026a02d407880fb022e046433e82d90e061bec2dc86770b7e16f436047038006003c00884a7082e12942c58017003605a415e86f302ce0b3426d815f09e60b0433b86730cfe14b427584cd0ce11c0600480150006003c00980110932129c20b84370972129427d85330b16005c00d816900620c0c19082bd0de6059c16684db0a02057c336866b0b22163c26484cb0a0e0c941f183d904c609641278245047608d411783a50442086410882090dfa13cc160867f01ae042409c80eb0226054c05a80c7019a033c07880f501f6050c33e86770ce60b6429686c10d8619c42d886890be216dc37586170ddd1bfe001800f0022126427d85330b16005c00d830306420af437981670252055c09a815d0232056c36e8591064a0f8c1ec826304b2093c122823b046a08bc1d282210432084410486fd09e60b0434046fd8002002c001800f0916123424784a5094613ec17282eb06061bf4185850d0a260b8c17981e1070a07a41c481ef03e607dc1c88201072e081c17c820f0856085c188821f076a0e8c119822c8dfb000c00784fb06061bf40ff8205041a085410e83a104560ebc1d6822d076a0e8c188821f0856085c17c820f040e0e5237ec0010016000c007848b091a123c25284a305ca0bac0f181e7070e07b40f881f503f60e3c0fb82f303e612a40f782e3071207840f483848df7001c00980110ad612e42c5801700660af42cc82db0cda1b5c094813502491be60038013002215ac25c858b002e05a401982bd0de6059c166850102be1a0c267866b0252055c09a815d024a056c37082db0dad1bde0048015000e004c2a9803d05760a8414d829508020a64197829f0816183c30f840f066a173c19b46f5802212e42c58017057a19b436f815702ba056a379c16302c1) (q (ReplayFast.packedGroup 4 0x45c0ad86dd05b61c0433b84ed0dfa026c04180850c4a10e420c86288dfb000c0028011083e12e42c58017057a1bcc0b2816709b61bdc2c6866d025204d408b87010cee142c276808f0122189c21084270c611c06001800f002212e4299858b002e00c415e86f302ce136c28086f70b1a19b437a81050c02044c07880fb0cfa0b642a0852b0d811bde00380130022153c25c858b002e006c0b482bd0de6059c166850102be1bdc26f84f305821c0c33584cf099619fc084811301e61a0c2cb8701064d1c0e068812901d604d405a811702321c0a37bc003001e001c0098005002212642a7853306421bcc0b386f7050a1bf4122824f04b2098c1ec86ff0aca15ec19386f507d616441f183248dff001c00980110a9e12e401886f302ce136c28086ff020a1bec08985b901e203cc33e82d90e0a0c9c38086f88e0b0004001800f000e004c0028011082210a424c8415083e10dc2a88553097214cc2c5802906421bcc0b385010dee0a1413e85970aea169c37a868306520cbc2c882d10b1e12f419283e507c60f6c13d82650506096c1f8825107860a3c1de831707fe0c5414c829f05460aa415782b10c7e190c25b84430c591bfe0058003001e001c00980110a9e12e425284a30b16005c0b4800d057a1bcc0b382cd0a02057c37b82850cda) (ReplayFast.packedGroup 1 0x1400884b90b16005c0118033057a1bcc0b281670836136c37b858d059219b437a812902ae15ec09a815d0e06)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x10002400000001000000000012202000100014081000000040400800291010260 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10002400000001000000000012202000100014081000000040400800291010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x18497001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0xa0000000 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x284313862b058a15dc32a863109b213b423584d708461894164870105a21bec16586368e0300442c58017057a19bc36f815702ba056a37dc0010016000c00780070022122c246848f082210a424b8499089e113400b802d005e00c415e86f302ce18cc31c82d705b2194421a82d50df60b940f181e70e021bdc24984a90a1a0bac179830b070e07b437c850109b612e433b867d020e044c07846f980120054001800f000e004c24b85510aa6005c15e82f1071607dc1c88201040e083c10b821f0df2177c2f785e30a6a1bf4197832906060a5c1d183fd045a0a341d783ef04760a041228279049e09c412c826b04c60f44134831f07c2148c19286790d9e045c09a81308df30054001800f000e004c00280110932129c2a8858b002e0af419086f906521bfc2e884bf0cf619ac05b80eb01a11bde17186f703c11c06000800b0006003c0038013091a12642a9802b05a6191a37fc0010016002400a8003001e001c0098011091e129c2a785530906162c01e86f302ce12a417983910402081c1078217043e089411583ad0472090c126825704c20f5c137827704fe0fb414586ff0cf6181c30c85ed066a0cdc197840f07f6102414b840307fa0ccc14683ef05020f9c19385c70b961b843728133026a049a37fc00b00120054001800f000e004c0028011094e107c2a9858b002e05a401e82bd05761bcc0b28167059a057c05b80ef01d6044c06880d301ce03a4085810d0cde19ac33b86790b2213f42d584af09ce0c94376868507c20cd42eb827908161a4c140861f0c420fbc19786e7051a0ccc20283fc8df3002c00480150006003c00380130022129c20f858b002e05a400682bd0de60b340af861d0bc215cc2b885e50cf602dc077812b01d6044c09a80d30216043408a86790cce12bc27386930d091bee005800f0022162c00b82bd0de605940b3849b096219ac0828129022604d407981170cee13fc26e86828def000400580150006003c0038013000a004424584130852125c20b856b0b16005c0b4800d05d20ce40b6817102ea05e40bf803b057a0e0c0ef81dd03b607640ea81d1039a07240e281bf0de605940b382cd0836057c26384c505fa1bd4172838503d21bdc25c84bf097613f417882fb05ea0c141a086fb093e128426a851f095a1444176867705de0bfc18d833d01a6041c08b833f06f203ac089813502fa06c406480f501ee04cc0c186890d2e1b841a285f50b6a0c340c586d10322179c1a8831306ae0dbc0cc81a506ba0d940cf46fb8002002c00480150006003c0038013002212342a885530892162c00b82bd05d60e240f7838d03f207f41008207041e085c10f8225045608c411b82410496095412f86fb0cee034c083811701d6044c09a80b701ea04a4099866f0dc216442c78325062e1be42f785e30a6a1bf4197832906060a5c1d183fd045a0a3411983ef04720a04121827907820f8412c826904c51be600480150006003c00380130932129c2a785510aa6120c01e86f302ce0c8433d83d50c0e18642f685e10ba60f7c19a8337065e0ca4344840f0b6a1024193829707ce0ff4140828d07dd1bee000800b002a000c00780070026004424c84a70a9e15442a9844b0b1605a4174833902da05c40ba817902fe06140c4818d007600f41c182bb03be0a840ee829b0de605940b382cd02be131c17e834d09c616ac17f833106a60e040ca81d706b2074c0ce81cf0396071c0e181bd036e06c40d581a70df6155c2b385710b46144c17b832706520cbc185834708020d2c148835107e60d5c142819907d60d7437c85d706060e8c11683af04760914127825904c609a413783e705020fbc14683fd052e1bf4190867b07b202dc1f180eb064a03842c886c88dfb002400a8483007a182430d8335066e103c20446fb8002002c0048015000e004c008848f0aa2154c224858b002e003401e82bd05760bcc1c982030412084410c8221044e08b4119823904861bec1858667075e02c408a823b01d604d412280d101d204ac33786ed0b22163c19a8325062e102c1e1829904b60a54132829104d60f8c13d82830dfa17bc2f1832f06520ffc14783f08dfb002400a8003001e001c0098499094e1544190867b07b617841f2832904fa0fcc14246fb8002002c00a8003001e001c0098429093210dc2a785510aa61134224803d05760a8414d855d0abe15842b185690ae61694186830f06260c6c1938329065e0d8c1bb840106d20a441b583f3035a0dcc142837506320fac0dd85910b1e0704192831706f60f8c1e0832304b2177c13183d906411be6000800b0006004c0088429083e162c0b4800d0de60b340af83070d0a0d8405c836701d60c3406d855d0d2d1bde000800b002a000c00780070026001400884110852129c20f844b0b16005c0b4800d05d20ce401d82bd0706077c0ee81db03b207540e881cd039207140df81b903661bcc0b28167059a106c0af84c705fa1bd4173866b02d603440828129067603ac089813502e602c405b80f3022e05dc33b817b09b6138c27f84dd093e060417f83050d060bd428485d109a215641a183070cf60bdc33385d9069215741898191061a0dc41a881a706ae0d9c0cc836106b91bd60048003001e001c0098005092e12642a8855309061bcc0b2842708ee189c330805300d20132379c16302c1) (ReplayFast.packedGroup 6 0xc341a5867b06a2177c2ec835706460c4c0cc837d06ba070c0cf81bd06ca06dc0d281b106dd1bf6000800b00120054001800f000e004c0028011091a123c20884970932129c20f854f0ad6162c00b801f02d20af4379816502ce0b3420d815f098e131437a86fd050a1c042f485770af615e42bf85970c5619ac193806b01a2041409483eb010203ac089813504e601dc03d80b7019203d408c8627058a18c4276842508461bec17882f30dfe0c2c36885f50bde17b42f8868906420c0c24f83db05d619ec132849104b60b8c12881e1048e079411e81e707620e1c11781ed074a0e2c11081f704320e4410882010412081c1cb820f05f2085c33f84eb073a0c0237fc0010016002400a8003001e001c00980050022122c2468411092e12642a785510aa6120c0b486f302ca0b3420d815f098e131437a87010bd215dc2cb83290c560c9c15382a3053e0a6437d82f10abe15842d2850d0a1e144419782e305ca0bac1ff81e1051e0e141f881e905060e241f481ef04e20e3413581f904ca0e4c12d82030412084410c8221044e08b411982390486093412b82610dfe186429a8337064210341eb829d04de0a5c1f383fd05020a341f746ff802a000c00780050022129c224858b002e0af438085790cd6034407580b7018a1bec181867b074a177c11786b3046a0c5c11d83c304891bee0008009002a000c00780050022104424b841f0b16005c00f816900620af4379816502ce0b3420d815f098e131437a86fb0c0a1c042bb85790afe18ac335806b013a041404080af022601dc03d80ab01e2189c162863109b2198c16c84db0cf91c06000800b0006003c00380130022122c246848f092e12642a784490b16005c15e86f302ce1bf4142827d0e0216442c7858d064a0c5c1f2826d04ce09741e286ff05e2140425c84a5094613ec299866b05d60b94181832101a204140f183db01d6044c0f38265016203cc1c3825b03da0f0c0f8824503ea08ec38182f30df215a4286832705c60fac0f083e3070a0f640f48263071209640f783c103e6090c0fb8239072208cc100822d040e0e8c107821f042d1be618583af0df208b410383a3041e087c10b47038016004c008858b0aaa156434146f98002002c247800d0de6059c1798667071e1be40ff839509e6081417c820d08560854188821d076a0e841d6822a8dff00040058003001e122c246848f09321bfc17584f90a6212b42888493092a0c0c19082f306160b8c17283db03c20e1413281e904b607ac1e181ed048a0e2c11d81f7075e0e4411682010746081c10f8217041d1bfe00480150006003c00380130932153c2a886fd050a1bfc17181e103ca079c1c381ed071607dc0fd81ff040a083410a821d0e060ca42f185e10ae615d4190830306160c9c1d083eb04560f8c1d683d90472098c121825907811c0e000800b0006003c245848f09321c0c19083db04ca096c1e18245047608d4117870503f20e340f7838903d20e1417284f70956143c18182f306160e441d78201045a081c1d1820f043e085a382c0010016002400a80070026123c2a98483007a07f41008207041e085c10f822504561c1418186190bda0cdc197840f053e0a641ff828f07e20a0c13d83e307b2098c12c83c1048608e411983ad045a0c2c113851304420bcc10c83930422082410147058002002c24783a5074608841168219075e084418582090a26080c1c982f28e0700040058009002a000c00780070026122c2a78553090600f430d85ef0a5e14d419b832f05ca0c0c2078385053e07a414c838907fe07bc147838d07e207e414181fd04f608041f1820704d6083c132821704b6087c1e183a3048a08b411d8233075e08e418582430ad20f04193825907d2098c1f082688dff00040058009002a000c007800700260014245848f082212642a88553090605a43798165059a106c0af84c7098a1bd437d84910952143417282f30616078c0f3838703da0e2c0fb83910402081c1078217043e089411583ad0472090c1e0825904c609a41f0827905021bfc190861b0bde178c29a8337065e0ca418183ef07460a3411683fd075e0a5c11d829d077a103418a82a708f618aa37fc001000e004c00284110a9e15442a981690de60594166841b02be131c26286f50df61bf414283d907b60f8c132827b07d6096c1418327078615d42d383bb06520cbc18a83f108f60a3c31583ff054e0a64151829e8dfb002400a8007002615442a98483007a0a2414786fd065e187c2d483370652103c1f9829f05220a6414a46fd8012005400380130aa2120c01e82bb05420a6c20083ff05220a641f9829f0652103c30e83368df3002400a8003001e001c0098011092e15ac227858b002e00c415e86f302ce1bec302850109b612e427d85330cd60344082812902ae03ac089813502ba02ec07880f501f6045c092815b0cfa19dc33986e105b2139c36085b10b7a1be434484df0aca1b5a37cc01500261bcc0b281670be2138434346f78002002c001800f000e004c24584990aa2112401282cb0c6d1bee000800b0012000c007800700260014008848b0822125c24c841f0a9e15442a984830892005c00f8023004a05a401482bd0de605940b382cd0836057c26384c50dea19840268097015201a404d80af00a2014c02b805900b6017403080630112)) (q (ReplayFast.packedGroup 2 0x76c0ec81d503a20734379816502ce0b3420d815f098e131417e86f50e0215dc2be857b0af215fc2cb862b05f60bd4335830500ae01ac1a080d1020a01a404080eb0226010c03a807700f602dc05c80f70dee189c162863109ae108c31282c90df61bf42ab855b0a2612ac25682f70d0a0bfc34c83470bae) (q (ReplayFast.packedGroup 1 0x54001800f000e004c0028011082210a424b84a7083e10dc225858b002e007c0118169001a0ba419c816d02e205d40bc817f00760af41c181df03ba) (ReplayFast.packedGroup 0 0x10016))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x10002400000001000000000010202400100018081000000040400800281014260 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10002400000001000000000010202400100018081000000040400800281014260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
set_option maxRecDepth 65536 in
private def pr_13 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x4150005)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_13 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_13).2 = 0x280008000 := by rfl
theorem last_13 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x280008000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_13 ok_13
set_option maxRecDepth 65536 in
private def pr_14 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xebc108830b0412144c101839305e51c260048015000e004c2a88483007a18642f083370652103c1f8829f051e0a641ff47078002002c0038013091e153c22481690de60b340af8519062e1c04116822704420864108820904060e4c17985670a260c9c18583e9075a09c411c83d90486098c12c83c08e0b000c0078497044a0e8410f8303042e13ec10782f1040e0e3410081fd03f11c0e001800f092e0e441c9820103f2081c1c6820f05e2085c27d821f07460c0a380c0070026153c22481690de60b340af8519062e08cc1d782390616090c2b483c1064e09641f4826304e20f6237fc0010016004c00280110822162c0b486f302ca0b3420d815f098e131426786f50df6155428986f1061611ec1d68315077608e237ec0010016000c007848b091e125c24e816905ca1bcc166815f09920b8c0f0838503d207ac0f684a509f212b428882f106060bcc185838b075e07dc11683910746080410f8207042e083a37bc001000e004c00284110a9e154422481690de60594166841b02be131c2628519062e1bd437d86f9050a09141de83c3062a096c23d82650c560f6c1538273054609ec1f5829f05060c9c14c857507fe0ca414783f08df3002400a8007002615442a98483007a1be4148828907e60a3c194861d0b520cdc197840f07fe0a7c14c46f98012005400380130aa6120c01e82bb05420a6c14a840105320cbc14f861f081e0cda37dc00100160024001800f000e004c00280110916104424b8499083e153c2a885530906112400b801f004600940b48029057a1bcc0b28167059a106c0af84c7098a1bd4330804d012e02a4034809b015e0144029805700b2016c02e806100c6022405086270c560b142bb86550c62136427684d70846189416486fb05a21be416586368df700040058003001e0014008848b092e126424e858b002e05a417282bd0de60b340af84c909960b8c0f0838503d207ac0f686df01ca04cc0a0815b01d604d40a9815d016e045c08c814f02ae19b425c84bb05e219fc1c582f903ee07ec1ca8207041e085c10f86fb06421bdc24f84a10ce51bde000800b00120054001800f000e004c245848d094e15442a98483089212740b482e5007a1bcc166815f0a32132418b82e303c20e140f482eb0cf60e2430386190bda17840f78335066e0cbc194838d081e07e420481fd052e0e5c1fe8209051a08441f782190502088413c822704e208b41ec823304c608e412c83c104851bee00480150006003c00380130aa2154c241844902d200f437982cd02be146418b85dd0bbe182430d85ef0bc614d43668335066e0cbc1948303064a103c1d18409045a0a5c11983fd04720a3412183ef07820a0412c827904c60f8413446f98002002c001800f000e004c24684110852125c24c8553089e1134015802d005e00c4319863905ae0b64328843505aa1be437d82d30c8d1be6000800b00120054001800f000e004c00280110916123424b85510aa6120c224849d0b16005c0b482e5007a0af415d86f302ca059c166815f0a321324265831705c607841c281e90972147425d84fd05e21b7c0728111026605040758113026a054c05b8103022e04640a786770cfe1b242d5849f05f20c9437682eb066a0e2420581ef05320e340fc81fd072e082410882190442089c11682330472090c1e0825904c609a41f0827905021be430d85ef0bc60cdc1978329081e0fbc204828d052e0ff237cc00b00120054001800f000e004c24c84a70aa2154c24e83210cf60f642f685e107c60cbc194827b07fe0a0c14783f08df7000400580150006003c0038013002210442098429083e112c24e858b002e05a4006833900760af41c181df03ba076c0ec81d503a207340e481c5037e1bcc166815f098e13142838519099e132c17e830705f60bdc173816b02de05c40ba817902fe1bec17686770df20cf4069810709aa147c298851102ee03ac08982ff063605ec06180f706f2060434b81b1030e0c341a3818f06960d3c1a88355032e1bdc1af8365034a0dbc18985e70d591bee0008003000e00140088429083e112c2c58169067200ec1c181df03ba1bcc0b28167059a106c0af84c7098a141c26784cb05fa0c1c17d82f70dea138c27f84dd0b560bfc182868305ea0cc4079812f06820e040898135068e075c088811d0696074c37086fb06a2073c1868357039606640e3835d03860d840de8367036e069c0d881aa8df300040058003001e001c0098011082610a420f844b093a162c00b8169001a0ce401d82bd0706077c0ee81db03b207540e881cd039207140df86f3059a057c26384c50a0e132426784cb05fa0c1c17d82f705da19dc19e80d3020e045c0bb80eb022604d40bd80b1016e03cc07b813303021b840c3834706960d440c981970dee0d7c0d081a30df21bec1868365034a1bf434185550cce15842b1831306360dbc1bc81b08dfb002c00a8003001e0044253849d0de6059c2ea85010cf51bee000800b002610a4006856f0aba1a6a37cc0150006003c21b833900760e0c0ef81dd03b607640ea81d1039a177c2ed85d906460c6c189837d06da070c0d781bd06ed1bde379816502ce1bd40cd835b03320c141ab850305fd1bd60048003001e001c0098005092e12642a8855309061bcc0b2842708ee189c330805300d20132379c16302c1) (q (ReplayFast.packedGroup 4 0x165c37e83290c560c9c17582a707120a8c0f7829f03e60a640fb83ff03f60a3c0ff83f1040a0a0c106870107d208541168271043a089c1ec87050442098c115821904b208441e082090486080c11c86fb075a0c2a381c0010016002400a800f000e004c245848d091e153c224849d02d20b9437982cd02be1464264831705c607841c281e90df20a142f685a50b46169c181830b05e60c9c1d883eb045e09cc1d283db0442099410c825b04220f0c1048245040608ec37e83af05d608b41c481ef03e61c0c0fb47078002002c001800f000e004c008848b091a123c24b854f089212740b482e50de6059c166815f0a32132418b82e303c20e140f486f9050a1bdc11d8235045e1bf4175838903de07cc0fb81fb03fe08141068215043a1c14115870703f20e341788501097213ec18183a504420864108820904061bec18583af045a1c0c17985670dfe0c9c1e183eb04b609cc1ed82648df7000400580070026001424784110a9e154422481690de60594166841b02be131c2628519062e1bd437d86f9050a15a42b98513064e0ca417983eb0e0609cc11683db04661c0413282390506096c1f883c3051e0eec1ff8315053211ec14f862b054e0a8a383c0010016123c0fe8201040e083c10b821f0e0e0a0c3848303074a0e8c110822d0432) (ReplayFast.packedGroup 3 0x112424e816905ca00f437982cd02be1464264831705c607841c281e90dea0c8430d85ef0bc614c42998535066e0cbc19482eb05e20c0c2078389053e07bc14c838d07fe07e414781fd07e20804141820704f6083c139821704da087c13383a304ba08b41e28247047a0ec41d7822f04760e9412282210786086412d821104ca0824135820304e20e4c1f482f30ace0c9a37ac00100160054007800700260014008848b091a10442a785510aa6112424e816905ca1bcc0b282cd0836057c26384c50a32132418b82e303c20e140f486f50df20a1413e827507ba099c12e83c5048e08f4381832f0dee1c1c11d85e90aee))) (q (ReplayFast.packedGroup 2 0x186c2f785e30a6214cc29a8337065e0ca417582f10606103c1c4829f03de0a641c683ff03f20a3c1f882830df20c2c2b48513064e0bcc1f4839304e2080c135820904ca084412d82190786088412283a5047608d411746f98002002c00480150006003c00380130916123424784970932153c2a885530906) (q (ReplayFast.packedGroup 1 0x2400a8003001e001c009848b091a123c24b84990a9e15442a98483089212740b482e5007a1bcc166815f0a32132418b82e303c20e140f486f50642) (ReplayFast.packedGroup 0 0x10016))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_14 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_14).2 = 0x10002400000001000000000010202800100018081000000040400800281010260 := by rfl
theorem last_14 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10002400000001000000000010202800100018081000000040400800281010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_14 ok_14
set_option maxRecDepth 65536 in
private def pr_15 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x4150005)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_15 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_15).2 = 0x280008000 := by rfl
theorem last_15 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x280008000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_15 ok_15
set_option maxRecDepth 65536 in
private def pr_16 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x17e433d86db09b612e434186ff09ca13c42aa86770ce61b44296850d0ce20b0c34882e10b9a1b8a385c0010016002400a8003001e001c0098011091e125c25385510aa6162c2f582eb06521be40f3838703da1bf438383250e161c14178867b071617b40fb832f0e120a641ff828f07e20a0c13d83e307b2098c12c824f048a08ec386830b075e08b411382210432084410487030b2e159c36d82f30b2616541c88201072e081c17c820f0856085c188821f076a08941d6822a8e0700040058015000e004c245854f0ad617ac17586fd05ca1c1c19283270da20fa425483e105c60f5c0f08261070a095c0f4824d0712090c0f78239071a0eb40fc822b03fa0894100821f040e085c107470d8002002c0038013091e153c1758707064a15a428986f5064e0bcc0f483e907120f840f783d7071a09840fc8257072609341018243041208e41088233043208b411382208e13002400a8169007a0aec37982cd02be185414f840b081e0cd42e783368e0b000c0078011092e1bcc0b3850109b612e433e470b8002002c00a8003001e001c0098011091e153c2a885eb002e05a401882eb06520af43798167059a057c30a86f903ce0e1c0f681f103ea1bec14883f3050a1c1c19282d90d821afc2908501097213ec18186eb0dfe17d42d285a30be20c9c18582f307d60e3c1f181ff07b20814131820d04b20854127821d048a0e8411d822b075e0eb411683a704720ed41d18243043e093410b8257041e098410383d7072a0f841f4828307e20a3c1498297053a1c3c156870b0d1219dc26f852b05f210ac188470b8006001420f86f302ca059c28584ed0612108421386308e0f002400a8003001e004424c84a70b16005c0b48031057a1bcc0b382cd02be160437e85910cde03440828129026e055c0758113026a054c0ae80b1016602dc06080c7019a03d407b80f901f6045c08f8125029e056c38383210e16136c290867b0c0e17b438285450d920b6435e470b8002002c00a8003001e001c0098005091610a424b84a7083e10dc2a785510aa617ac00b802302d200cc00682eb06520af4379816502ce0b340af86150b361bf4172870b0d921b2c33b86750e121b1428584ed0b5e13cc29c852305c607841c281e9071207bc38683270e060b2435187010aba1a6c16d830b0cce151c2d182f1065e0e340fc81fd0402081c1078217043e089411583ad0472090c126825704c20f5c13783e705020fbc14683fd052e0a7438782a5055a1c4431280830136023c3138421084e18c2388c0050de6059420d8439083218a2387c009002a05a437982cd02be1854151840d08120cdc2e783348e1b002c0038013001a1bf42b485670ccd1c2e00580150006003c0038013000a004425384370ad6162c00b8169006200cc00682bd0de6059c166815f0c2a166c2c185810dfa16fc2a285430a821b1436682d90e121c1435e85f50b4a168c2d385f10a02199c38586690a521a2426f857b0db60b6c36b470b800e004c2b5802102d21bcc166815f0b360b1c350470980120054001800f094e1bf430385fd0cf51c1e00a800f0bba177c3664705802a000c0078013094e10dc2f5816900621bcc166815f0c2a166c36286eb0d9a13ec16c86bc8e07002c00a8003001e001c00984a7086e17ac00b8169005a00c415e86f3059a057c30a859b0d921b2c33a82d90bba1b14291853b0e0615742d286eb09f61af416a86b88e07000400580150006003c0038013085217ac0b4802d001a1bcc166815f0c2a1bf434c86670b461bac27d86bd05aa1ae2380c0150006003c2538437002e05a415e86f3059a057c30a859b0a821aa436486cb0cea14e42ee86c48dfb000400580150006003c00380130022123c24b84990a9e15442b5858b0bd6005c010816905d60ca415e86f302ca059c166815f0b3616142c086f903ce0e1c0f686fb05220fcc142849b094613dc29784ab0a1e124433582f106060c84179830b01a204140948137071603ac089813502a607dc05a80bd0182032406680f301ea03dc08b8119023e053c1c88201040e083c10b821f074608b41d7823b048a093c12c826307b21bf437f83270da20fac2fa85f70be209cc1f183db064a099412d8251048e08f41db83b1045e0e941108219042208241cb87010e061a0c2d0870509de13cc17c842b0622150435486cb0cea14e4163869e8e0b000400884290b16005c0b4800d057a1bcc0b382cd02be160c34485210d361c14215867f05f11c1600b82bd0622150435347038022005c15e86f302ca059c26f84f109ba0be433b842b0a820c42380c003001e129c20b8017003a05a415e86f302ca059c166815f0b0e160c27f85050cee19cc2a2867105861a4237fc015000e004c008858b0bd605a43798167059a057c30a85850b2e169c2b286eb0bf21a0a37ec015000e004c008854f0aa2162c2f5816906521bcc0b382cd02be18542c286fb05220fcc14285910b3e0c941f183eb064e169c2b286eb0bf21a0a37dc009002a001c009855302d200f415d82a105361bcc166815f0c2a0a542008299065e0a7c205860f081e0cd42e783368df30004005848b03ca078c0f082e509220b8a37bc0010016000c00780110916125c17584b909360bc4172838b03c607b41c381e68deb0004005848b0a1a143c17182e5070a0782379c16302c1) (ReplayFast.packedGroup 5 0xf640f48263071209640f7824f03e609140fb871103f60eb40ff822b040a0894106821f042a085c10e820f0742081c181820109f607f417881f907191c0e000800b0012005400380130022123c2a785510b1617ac00b816905d60ca415e86f302ce0b340af85810df2079c1c381ed03e207d437d829107e60a14383832505e60e3c0ff8205041a085410e8703064e0fac1f183d904c60964127824504760ebc11687130bda0c0c1d083a30456087c1d68217076a083c1888207085608041ca82f90722137c279868103ee046437b8135025219aa389c0070026154c19787050e2208041d682070456083c112821f042d1c0e00a800f000e004c00885510aa617ac19486f302ce1c1c19285a70aca0cbc1ff828f07e20a0c13d83e307b2098c12c824f048a1c441d6822b044a0e8410f8303042e17541078703040e1bdc100839103ed1c4600a8003000e004c20a84370aa217ac0b483290de60b340af859b0e0e0c9411c83b504860c4412683c104ae0c5c130843d07ae190c1f082b104f20a041f7828d07fa0a5c387829c8e0300040058009002a000c0078007002600442478429094e153c00b800d057a1bcc0b386fd0c0a183c30385f906061bfc2b485670aca180c18582f3076208bc1d2822104320844104870309721bdc33d81f7016e0e440758201072e034c06d80e301d2081c36986ed041e1a5c10b85210a6e087c33b83a309e608b417c83af08560edc18847038022162c00b8169057a1bcc166815f0b0a16043358683020a044c07946ff8002002c00a8003001e001c00980110916125c2a785510b1617ac00b816905d60ca415e86f3059a057c2c285810df60a441f982850dfa0b943838325064e0fac1f183d904c609641278245047608d411783a504420864108820904061bfc18583af045a0e8c10f8217041e081c10081fd03f21c142aa84a905c607841c281e9071207bc1c682f1097219ac3418105022603ca382c0010016005400380130022123c2b5858b0bd6005c0b482bd0de60b340af858105e61b441c880c903ee03ac37b80d10cd51bfe000800b0006003c008848f092e162c00b816905d60af43798167059a057c2c285810a261bd417981e907260e240fc81ef071a07cc17881f709720e443358201072e04141038113041e03cc10b8683043e137c1d182f9045a10ac11983b506211c2e000800b00120054001800f000e004c00884a7082e15ac2c585eb002e00740b48039057a1bcc0b28167059a057c2c386150b0a160c2c086fd0cde0344082812902ae03ac089813502ba02d405b80bd0192032c06680f101e603d407d811702b61c2c30786070c02)) (q (ReplayFast.packedGroup 4 0x154c2f5816905d60ca437982cd02be166c37c81e7070e07b438383250df618242f785330a6a1c2419782f106060a641ff838b051e07dc1f8828304f60f8c135826504b6094437e85690ace0c2c17983910402081c1078217043e0e8c11683af047609141de824f07860c5412c831704c609a41f0827905020fbc14683fd052e0a7438782b1085e10f432146fd8002002c00480150006003c00380130916125c2a785510aa617ac17583290dfa0b9438383250df618242f785330a6a1c2419782f106060a641ff828f07e20a0c19383e907c209a41318259049e091411d8235045e0e9411082190422082410186f506160ebc11683a3043e085c1078207040207f438281f909520e3417181ef03c20e240f483848deb00040058003001e123c24b82eb0df614cc17885130dea0bcc0f48393071207e41c681ee8df70054001800f000e004c0088497093215442a985eb00520ca437981670df60a441f9828504fa1c1c19283e506420f6c132825b04a2091c11e870b0b3e1674168858d0e021c2414c87030ad2169419783ff051e0fc4141870d05e2140427d86ff06051c0e000800b002a000c00780070026122c24b854f0aa2154c2f582eb06521bec14883f3050a1bf41728707064a0c2c38185670b4612a4193832f05c60fac0f083e3070a) (q (ReplayFast.packedGroup 2 0x1c1c19286fb0c1217bc29985350e120cbc178830305320ffc1c5828f03ee0fc4141827b07c609ac132825b04a2091c37e85970ad2159c18582f307220804103820f042e087c1d1822d075e0edc38783110b1a165433786db02ae05740ad470f8002002c00480150006003c0038013091e125c20a84370aa2) (ReplayFast.packedGroup 1 0x40058009002a000c00780070026004424784970aa2154c2c585eb002e05a41758329057a1bcc166815f0b021be40f3838703da))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_16 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_16).2 = 0x10002800000001000000000010206000100014081000000040400800281050260 := by rfl
theorem last_16 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10002800000001000000000010206000100014081000000040400800281050260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_16 ok_16
set_option maxRecDepth 65536 in
private def pr_17 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x848d0015)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_17 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_17).2 = 0x80020 := by rfl
theorem last_17 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80020 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_17 ok_17
set_option maxRecDepth 65536 in
private def pr_18 : ReplayFast.Prog := (ReplayFast.packedGroup 5 0x1001600540038013002215442a9856b095a14442c585eb002e05a419482bd0de60b340af85810df20a441f9828504fa1bec19786f70cde034407580c90da2165c37a46fb8002002c00480150006003c00380130022122c24784970932129c21b854f0aa2124c24a84ad0a22127c25084a509f214c42c585eb002e05a401882e305ca0bc4179830306160c8419481e1070a07a40f581ed071607dc1c88201040e083c10b821f074608b41d7823b048a093c12c826307b20af437982cd02be18542cd85810df20a441f982850c1e169c19383eb07c60c942c8866f01a20414094813701d6044c09a8153018e03ec08b814f0cea15142a186c50d9a0b6435e46f98012005400380130aa605a401e82bb05420a6c37982cd02be185414a840105320cbc14f840b0c1e103c19a85cf066d1bd6000800b002a000c00780070026004424c85510aa6144424f84a10a62162c2f5801702d200bc019830b06420ca401e82bd05760a8414d86f3059a057c2cd85810b4e0cbc200829107e60a1413e827507ba099c12e8253049208fc1d986f70cde04a40ab813502ba045c0ad86750db60b5c16d85950dea0ec411e83b9048e0c441e286f9087a0c5a37ac0010016000c00780050916123c24b841f0926125425684a509f20b8c17282f105e60c0c0f0838503d207ac0f6838b03ee0e441008207041e085c10f83a30de605940b3841b0dea142c27684f509e608bc1d483a5061208841ce8421084e08641808631042210ec048820901360e5c042862905f11be6000800b0006003c002848b091e10a424b841f092612542568511094a13e40b482e305ca0bc41798303061607841c281e903d607b41c581f707221bcc0b28167059a057c2cd86f50a1613b4279842b05f20e5c1048211043208841d2822f07560ec4184823d0842109c12383bf0c620f1418a8091062e026c21780870c651bde000800b002a000c00780070026122c24784970932105421b8551092612542568511094a13e429885eb02d200a417182e505e20bcc181830b06420ca40f0838503d207ac0f6838b03ee0e441008207041e085c10f83a3045a0ebc11d8245049e096413183d90de60b340af859b0b220b442c6832507c60f9413d83db050609941f8825b051e09441e183ff048e0c5c14c83b7053e0c44151843d0562190a37ac00100160054001800f000e004c00280110ad612b4288849f0942135427c85310b1617ac00b8169057a1bcc0b382cd02be18542c0867301a6041c08b80eb022604d406480cd01ea04a433584bb09fa1a242fa86d10c061baa379c16302c1)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_18 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_18).2 = 0x1000280000000100000000001020a000100014081000000040400800281010260 := by rfl
theorem last_18 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000280000000100000000001020a000100014081000000040400800281010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_18 ok_18
set_option maxRecDepth 65536 in
private def pr_19 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x848d0015)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_19 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_19).2 = 0x80020 := by rfl
theorem last_19 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80020 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_19 ok_19
set_option maxRecDepth 65536 in
private def pr_20 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x3505b9)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_20 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_20).2 = 0x800000000000000000000000000000008000000000000000000000000000 := by rfl
theorem last_20 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800000000000000000000000000000008000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_20 ok_20
set_option maxRecDepth 65536 in
private def pr_21 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x3705bd)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_21 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_21).2 = 0x2000000000000000000000000000000020000000000000000000000000000 := by rfl
theorem last_21 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_21 ok_21
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have b15 : plus l z d 15 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j10.mpr trivial)
  have b16 : plus l z d 16 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b8 : plus l z d 8 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b72 : plus l z d 72 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j15.mpr trivial)
  have b64 : plus l z d 64 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
  have b128 : plus l z d 128 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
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
      exact peel_all [113,241] _ (Reuse27.last_21 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b56,b120]) rfl
    ·
      have b56 : plus l z d 56 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 56 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 55 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_56) (eq.mp a))
      by_cases h_119 : (∃ i,(z i).2.val=54 ∧ (z i).1≠(z 0).1)
      ·
        have b119 : plus l z d 119 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 119 = true ↔ (∃ i,(z i).2.val=54 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 54 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_119)
        by_cases h_55 : (∃ i,(z i).2.val=54 ∧ (z i).1=(z 0).1)
        ·
          have b55 : plus l z d 55 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 55 = true ↔ (∃ i,(z i).2.val=54 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 54 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_55)
          exact peel_all [111,239] _ (Reuse27.last_20 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b55,b119]) rfl
        ·
          have b55 : plus l z d 55 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 55 = true ↔ (∃ i,(z i).2.val=54 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 54 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_55) (eq.mp a))
          by_cases h_73 : (∃ i,(z i).2.val=8 ∧ (z i).1≠(z 0).1)
          ·
            have b73 : plus l z d 73 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 73 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 8 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_73)
            by_cases h_9 : (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1)
            ·
              have b9 : plus l z d 9 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 9 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 8 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_9)
              exact peel_all [5,19] _ (Reuse27.last_19 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b2,b9]) rfl
            ·
              have b9 : plus l z d 9 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 9 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 8 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_9) (eq.mp a))
              exact peel_all [5,6,9,16,24,31,33,47,58,66,96,103,110,112,128,145,147,153,160,204,239,241,256] _ (Reuse27.last_18 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b16,b23,b29,b33,b48,b51,b55,b56,b64,b72,b73,b76,b80,b102,b119,b120,b128]) rfl
          ·
            have b73 : plus l z d 73 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 73 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 8 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_73) (eq.mp a))
            by_cases h_9 : (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1)
            ·
              have b9 : plus l z d 9 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 9 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 8 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_9)
              exact peel_all [5,19] _ (Reuse27.last_17 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b2,b9]) rfl
            ·
              have b9 : plus l z d 9 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 9 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 8 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_9) (eq.mp a))
              exact peel_all [5,6,9,16,18,24,31,33,47,58,66,96,103,110,112,128,145,146,153,160,204,239,241,256] _ (Reuse27.last_16 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b9,b12,b15,b16,b23,b29,b33,b48,b51,b55,b56,b64,b72,b73,b76,b80,b102,b119,b120,b128]) rfl
      ·
        have b119 : plus l z d 119 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 119 = true ↔ (∃ i,(z i).2.val=54 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 54 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_119) (eq.mp a))
        by_cases h_55 : (∃ i,(z i).2.val=54 ∧ (z i).1=(z 0).1)
        ·
          have b55 : plus l z d 55 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 55 = true ↔ (∃ i,(z i).2.val=54 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 54 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_55)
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
              exact peel_all [15,31,33] _ (Reuse27.last_15 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b7,b15,b16]) rfl
            ·
              have b7 : plus l z d 7 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 6 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_7) (eq.mp a))
              exact peel_all [5,6,9,16,24,31,33,47,58,66,96,103,111,112,128,143,145,153,160,204,238,241,256] _ (Reuse27.last_14 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b16,b23,b29,b33,b48,b51,b55,b56,b64,b71,b72,b76,b80,b102,b119,b120,b128]) rfl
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
              exact peel_all [15,31,33] _ (Reuse27.last_13 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b7,b15,b16]) rfl
            ·
              have b7 : plus l z d 7 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 6 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_7) (eq.mp a))
              exact peel_all [5,6,9,14,16,24,31,33,47,58,66,96,103,111,112,128,142,145,153,160,204,238,241,256] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b7,b8,b12,b15,b16,b23,b29,b33,b48,b51,b55,b56,b64,b71,b72,b76,b80,b102,b119,b120,b128]) rfl
        ·
          have b55 : plus l z d 55 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 55 = true ↔ (∃ i,(z i).2.val=54 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 54 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_55) (eq.mp a))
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
              exact peel_all [29,31] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b14,b15]) rfl
            ·
              have b14 : plus l z d 14 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 13 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
              exact peel_all [5,6,9,16,24,28,31,33,47,58,66,96,103,110,112,128,145,153,157,160,204,238,241,256] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b14,b15,b16,b23,b29,b33,b48,b51,b55,b56,b64,b72,b76,b78,b80,b102,b119,b120,b128]) rfl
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
              exact peel_all [29,31] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b14,b15]) rfl
            ·
              have b14 : plus l z d 14 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 13 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
              exact peel_all [5,6,9,16,24,28,31,33,47,58,66,96,103,110,112,128,145,153,156,160,204,238,241,256] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b14,b15,b16,b23,b29,b33,b48,b51,b55,b56,b64,b72,b76,b78,b80,b102,b119,b120,b128]) rfl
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
          exact peel_all [29,31] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b14,b15]) rfl
        ·
          have b14 : plus l z d 14 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
          exact peel_all [5,6,9,16,24,28,31,33,47,58,66,96,103,113,128,145,153,157,160,204,240,256] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b14,b15,b16,b23,b29,b33,b48,b51,b56,b64,b72,b76,b78,b80,b102,b120,b128]) rfl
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
          exact peel_all [29,31] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b14,b15]) rfl
        ·
          have b14 : plus l z d 14 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
          exact peel_all [5,6,9,16,24,28,31,33,47,58,66,96,103,113,128,145,153,156,160,204,240,256] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b14,b15,b16,b23,b29,b33,b48,b51,b56,b64,b72,b76,b78,b80,b102,b120,b128]) rfl
    ·
      have b56 : plus l z d 56 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 56 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 55 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_56) (eq.mp a))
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
          exact peel_all [29,31] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b14,b15]) rfl
        ·
          have b14 : plus l z d 14 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
          exact peel_all [5,6,9,16,24,28,31,33,47,58,66,96,103,112,128,145,153,157,160,204,240,256] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b14,b15,b16,b23,b29,b33,b48,b51,b56,b64,b72,b76,b78,b80,b102,b120,b128]) rfl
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
          exact peel_all [29,31] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b14,b15]) rfl
        ·
          have b14 : plus l z d 14 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
          exact peel_all [5,6,9,16,24,28,31,33,47,58,66,96,103,112,128,145,153,156,160,204,240,256] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b14,b15,b16,b23,b29,b33,b48,b51,b56,b64,b72,b76,b78,b80,b102,b120,b128]) rfl
