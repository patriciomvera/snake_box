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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 100615582834823)) (.fork (leaf 56318661) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 4440541) (leaf 138005018599635)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 4260177) (leaf 128107668906183)) (leaf 44562194537)) (.fork (.fork (leaf 5021876) (leaf 990405230067978467210733617168)) (leaf 65427854876743)))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 119311441666201)) (leaf 58022805)) (.fork (.fork (leaf 4489713) (leaf 742796666782183246296282071052)) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4407755) (leaf 134705544077493)) (leaf 440421933773)) (.fork (.fork (leaf 55024167) (leaf 1163737994057486516208356474966)) (leaf 85221614641283))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 29 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 107211444477955)) (leaf 57072417)) (.fork (.fork (leaf 4465183) (leaf 139105067245805)) (leaf 470490374939))) (.fork (.fork (.fork (leaf 4325665) (leaf 132506789159081)) (leaf 51272843340)) (.fork (.fork (leaf 54139323) (leaf 1104319288916514748262704726078)) (leaf 70926889607261)))) (.fork (.fork (.fork (.fork (leaf 4227417) (leaf 124801482793059)) (leaf 58399683)) (.fork (.fork (leaf 4538777) (leaf 831958574674898568059919335440)) (leaf 48934106603603))) (.fork (.fork (.fork (leaf 4424137) (leaf 138001260109979)) (leaf 454113813233)) (.fork (.fork (leaf 55630449) (leaf 1208304440340565946931072008296)) (leaf 95119231787051))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC true 24 7 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,(monoC true 31 11 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 15 31 6 (by decide +kernel))⟩,⟨⟨(monoC true 16 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 102814740275227)) (leaf 56695539)) (.fork (.fork (leaf 4456879) (leaf 139104664461493)) (leaf 464718308107))) (.fork (.fork (.fork (leaf 4292941) (leaf 130307497681093)) (leaf 48051224604)) (.fork (.fork (leaf 53565813) (leaf 1015176725534081272640691126410)) (leaf 66528440279095)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 123709085524113)) (leaf 58384693)) (.fork (.fork (leaf 4522433) (leaf 822053844696854088489839919116)) (leaf 34636831121435))) (.fork (.fork (.fork (leaf 4407807) (leaf 136904298930329)) (leaf 450892194535)) (.fork (.fork (leaf 55384659) (leaf 1183547452611514839355532492894)) (leaf 89619526868995))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩,(monoC true 22 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩,(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩,(endC h 25 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 13 26 4 (by decide +kernel))⟩,⟨⟨(monoC true 15 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 114912858284177)) (leaf 57465681)) (.fork (.fork (leaf 4473315) (leaf 140204578824415)) (leaf 473846227747))) (.fork (.fork (.fork (leaf 4407683) (leaf 133606032564323)) (leaf 53689057392)) (.fork (.fork (leaf 54663675) (leaf 1129071441495734758279226654792)) (leaf 72018749857795)))) (.fork (.fork (.fork (.fork (leaf 4243763) (leaf 124807926014083)) (leaf 42686259806)) (.fork (.fork (leaf 4563499) (leaf 901291679798411096616602468428)) (leaf 61029942616163))) (.fork (.fork (.fork (leaf 4432411) (leaf 138004481663099)) (leaf 457066963705)) (.fork (.fork (leaf 55974555) (leaf 1228113899115955198964373258352)) (leaf 97318390046765))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,(monoC true 26 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(monoC true 18 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 101716973625397)) (leaf 56498907)) (.fork (.fork (leaf 4456849) (leaf 139103322218653)) (leaf 463107498759))) (.fork (.fork (.fork (leaf 4276521) (leaf 129207986053219)) (leaf 45636067449)) (.fork (.fork (leaf 53008689) (leaf 1010214688548219814063071363096)) (leaf 66526426865737)))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 120407060602907)) (leaf 58219437)) (.fork (.fork (leaf 4506025) (leaf 767577834835439091427274178582)) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 4407779) (leaf 136901614280857)) (leaf 443643552467)) (.fork (.fork (leaf 55204413) (leaf 1178595087880760525202285363292)) (leaf 86322065793051))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩,(monoC true 21 5 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩,(monoC true 30 11 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨⟨(monoC true 14 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 109411541508227)) (leaf 57252663)) (.fork (.fork (leaf 4473269) (leaf 140204577906811)) (leaf 472101184289))) (.fork (.fork (.fork (leaf 4334095) (leaf 132507191861423)) (leaf 52212482138)) (.fork (.fork (leaf 54483429) (leaf 1119166712108040132263515553860)) (leaf 70927023808577)))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 124805778268291)) (leaf 41206341687)) (.fork (.fork (leaf 4555235) (leaf 846815668756404478286534066198)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4424169) (leaf 138003407855771)) (leaf 455590388467)) (.fork (.fork (leaf 55810695) (leaf 1223161534459014884902752075886)) (leaf 96218475782191))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(monoC true 25 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 27 55 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨⟨(monoC true 17 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 103915996946589)) (leaf 56892171)) (.fork (.fork (leaf 4456927) (leaf 139105067163771)) (leaf 466329117457))) (.fork (.fork (.fork (leaf 4309323) (leaf 131403384971311)) (leaf 50064736314)) (.fork (.fork (leaf 53926305) (leaf 1059748007188411278803332268172)) (leaf 70926621089857)))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 123709622509721)) (leaf 58384725)) (.fork (.fork (leaf 4522493) (leaf 827006209981051255601953816590)) (leaf 44535523156041))) (.fork (.fork (.fork (leaf 4424105) (leaf 136905372803273)) (leaf 452503003883)) (.fork (.fork (leaf 55450203) (leaf 1188499817268455153417153937504)) (leaf 94018647187587))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel))⟩,(endC h 41 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 118210990497927)) (leaf 57809787)) (.fork (.fork (leaf 4489627) (leaf 140204713140347)) (leaf 475457037097))) (.fork (.fork (.fork (leaf 4407727) (leaf 134702322458677)) (leaf 54628696190)) (.fork (.fork (leaf 54843921) (leaf 1143928535060736335292688089166)) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 4260129) (leaf 125908377215173)) (leaf 43219853397)) (.fork (.fork (leaf 4972718) (leaf 935920755438411884356153589818)) (leaf 62129454243913))) (.fork (.fork (.fork (leaf 4440493) (leaf 138004750229731)) (leaf 458677773053)) (.fork (.fork (leaf 56138415) (leaf 1247920940039705221736103870584)) (leaf 99516339658901))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(monoC true 28 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 18 37 7 (by decide +kernel))⟩,⟨⟨(monoC true 19 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 100617059377319)) (leaf 56351433)) (.fork (.fork (leaf 4440557) (leaf 138005287166179)) (leaf 461496689413))) (.fork (.fork (.fork (leaf 4268551) (leaf 129207851311203)) (leaf 45099130993)) (.fork (.fork (leaf 52822711) (leaf 990414902064898750246649135120)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 120406926254107)) (leaf 58186665)) (.fork (.fork (leaf 4497955) (leaf 757673105447744466510940487698)) (leaf 11545476112387))) (.fork (.fork (.fork (leaf 4407767) (leaf 135801968418967)) (leaf 443375084243)) (.fork (.fork (leaf 55056939) (leaf 1168690358751333830316596461656)) (leaf 85222151577731))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩,⟨⟨(monoC true 13 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 107212249784323)) (leaf 57105189)) (.fork (.fork (leaf 4473241) (leaf 140203773255855)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 4325719) (leaf 132507057823917)) (leaf 51809779796)) (.fork (.fork (leaf 54319569) (leaf 1109271653573455062323789299776)) (leaf 70926889607285)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 124802288115811)) (leaf 40132468775)) (.fork (.fork (leaf 4538849) (leaf 841863303177095435342177665044)) (leaf 56628003282983))) (.fork (.fork (.fork (leaf 4424161) (leaf 138001528610971)) (leaf 455321920243)) (.fork (.fork (leaf 55777923) (leaf 1208304440598833875863278780520)) (leaf 96214716899371))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC true 24 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 18 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 16 32 4 (by decide +kernel))⟩,⟨⟨(monoC true 17 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 103915459813421)) (leaf 56728311)) (.fork (.fork (leaf 4456913) (leaf 139105066770555)) (leaf 466060649233))) (.fork (.fork (.fork (leaf 4301323) (leaf 131403384741935)) (leaf 48856629288)) (.fork (.fork (leaf 53746059) (leaf 1049828770395719859609753681960)) (leaf 69826438291503)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 123709622395033)) (leaf 58384717)) (.fork (.fork (leaf 4522465) (leaf 822053845287203943693542785036)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4424089) (leaf 136904835899593)) (leaf 451160662759)) (.fork (.fork (leaf 55417431) (leaf 1188499817268446144018875940960)) (leaf 91819355463811))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,(monoC true 22 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨⟨(monoC true 15 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 117110136316053)) (leaf 57645927)) (.fork (.fork (leaf 4473337) (leaf 140204578889919)) (leaf 475188568873))) (.fork (.fork (.fork (leaf 4407703) (leaf 134702322065461)) (leaf 54225993848)) (.fork (.fork (leaf 54696447) (leaf 1134023806189555049689116655690)) (leaf 72020360470531)))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 124808731320451)) (leaf 42951385169)) (.fork (.fork (leaf 4587985) (leaf 921101138278652443468940214356)) (leaf 62127843418185))) (.fork (.fork (.fork (leaf 4440475) (leaf 138004481728715)) (leaf 457335431929)) (.fork (.fork (leaf 56007327) (leaf 1242968575382764907675556167798)) (leaf 97318524526737))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 101717107974297)) (leaf 56531679)) (.fork (.fork (leaf 4456857) (leaf 139104127590573)) (leaf 464449839883))) (.fork (.fork (.fork (leaf 4276565) (leaf 130303738880045)) (leaf 46843117578)) (.fork (.fork (leaf 53205321) (leaf 1010224360840251973481186525208)) (leaf 66527500755017)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 122609976533143)) (leaf 58384681)) (.fork (.fork (leaf 4522393) (leaf 817101480593356629586108497930)) (leaf 29140078338053))) (.fork (.fork (.fork (leaf 4407799) (leaf 136903761928345)) (leaf 445120127705)) (.fork (.fork (leaf 55237185) (leaf 1183538385630951721292142985310)) (leaf 87421576536091))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)) (by decide +kernel))⟩,(endC h 19 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 9 19 5 (by decide +kernel))⟩,⟨⟨(monoC true 14 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 113811198713999)) (leaf 57285435)) (.fork (.fork (leaf 4473289) (leaf 140204578660475)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4358447) (leaf 133605897822307)) (leaf 52883652708)) (.fork (.fork (leaf 54516201) (leaf 1124119076801860423673539772486)) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 124806583574659)) (leaf 42280214599)) (.fork (.fork (leaf 4555257) (leaf 851768033450251791294590943256)) (leaf 57731273482311))) (.fork (.fork (.fork (leaf 4424185) (leaf 138003676356763)) (leaf 455858856691)) (.fork (.fork (leaf 55941783) (leaf 1228113899115955196763739390064)) (leaf 96218744217647))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩,(monoC true 25 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨⟨(monoC true 18 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 106115288703129)) (leaf 56924943)) (.fork (.fork (leaf 4456945) (leaf 139105067229307)) (leaf 467671458581))) (.fork (.fork (.fork (leaf 4309329) (leaf 132505178595473)) (leaf 50601672770)) (.fork (.fork (leaf 53959077) (leaf 1079557465668652625655670014100)) (leaf 70926889590849)))) (.fork (.fork (.fork (.fork (leaf 4227409) (leaf 123709890961617)) (leaf 58384743)) (.fork (.fork (leaf 4538755) (leaf 831958574084535202057401466896)) (leaf 47834058006599))) (.fork (.fork (.fork (leaf 4424129) (leaf 136905641205941)) (leaf 452771472107)) (.fork (.fork (leaf 55597677) (leaf 1193447346517305449837751713954)) (leaf 95118293082253))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(monoC true 23 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 119311307448473)) (leaf 57842559)) (.fork (.fork (leaf 4489645) (leaf 713101823203226734181090525200)) (leaf 476933612333))) (.fork (.fork (.fork (leaf 4407743) (leaf 134702591025205)) (leaf 437334549187)) (.fork (.fork (leaf 54876693) (leaf 1148880900271092483464258715728)) (leaf 85214231765019)))) (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 125909316690019)) (leaf 43488321625)) (.fork (.fork (leaf 5014111) (leaf 955748349207967563039883952259)) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4440517) (leaf 138005018534011)) (leaf 460020114175)) (.fork (.fork (leaf 56171187) (leaf 1252872095844639916863203786938)) (leaf 99517413531813))))) :=
  ⟨⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 28 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 19 38 6 (by decide +kernel))⟩,⟨⟨(monoC true 19 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 100617059360903)) (leaf 56335047)) (.fork (.fork (leaf 4440549) (leaf 138005152948451)) (leaf 461362455301))) (.fork (.fork (.fork (leaf 4260209) (leaf 128107668971721)) (leaf 44964896879)) (.fork (.fork (leaf 5218508) (leaf 990414902064898750246514917392)) (leaf 65427989127267)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 119311441764505)) (leaf 58039191)) (.fork (.fork (leaf 4489723) (leaf 747749031476021552104815771662)) (leaf 7147429601283))) (.fork (.fork (.fork (leaf 4407759) (leaf 134705812644067)) (leaf 440556167885)) (.fork (.fork (leaf 55040553) (leaf 1163737994057491022557568614486)) (leaf 85221748859011))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩,(monoC true 20 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 20 41 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel))⟩,(monoC true 29 11 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩,⟨⟨(monoC true 13 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 107211712913411)) (leaf 57088803)) (.fork (.fork (leaf 4473219) (leaf 140202833862863)) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4325687) (leaf 132506789388457)) (leaf 51407077454)) (.fork (.fork (leaf 54303183) (leaf 1109271653573446052925511303232)) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 124801751244899)) (leaf 38118957065)) (.fork (.fork (leaf 4538781) (leaf 836910939368709853920291733522)) (leaf 52229017165851))) (.fork (.fork (.fork (leaf 4424157) (leaf 138001394393243)) (leaf 454248047345)) (.fork (.fork (leaf 55761537) (leaf 1208304440598833875861399470184)) (leaf 95119232573485))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(monoC true 17 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 102814874558491)) (leaf 56711925)) (.fork (.fork (leaf 4456897) (leaf 139105066262651)) (leaf 464852542219))) (.fork (.fork (.fork (leaf 4292945) (leaf 130307766132963)) (leaf 48453926946)) (.fork (.fork (leaf 53582199) (leaf 1020129090227928585098253926428)) (leaf 68723570810925)))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 123709085573265)) (leaf 58384695)) (.fork (.fork (leaf 4522461) (leaf 822053845287203942044074016780)) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4424081) (leaf 136904835899561)) (leaf 451026428647)) (.fork (.fork (leaf 55401045) (leaf 1183547452611514839356069363806)) (leaf 89620063739907))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 116008879808643)) (leaf 57629541)) (.fork (.fork (leaf 4473321) (leaf 140204578857083)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 4407687) (leaf 133606435217507)) (leaf 53823291506)) (.fork (.fork (leaf 54680061) (leaf 1129071441495734758279360872520)) (leaf 72019286728707)))) (.fork (.fork (.fork (.fork (leaf 4243787) (leaf 124808194449539)) (leaf 42817151055)) (.fork (.fork (leaf 4571537) (leaf 911196408632676376074215096368)) (leaf 62125695688749))) (.fork (.fork (.fork (leaf 4440451) (leaf 138004481728683)) (leaf 457201197817)) (.fork (.fork (leaf 55990941) (leaf 1242968575345848894931856703606)) (leaf 97318390276241))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(monoC true 27 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨⟨(monoC true 18 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 101716973658265)) (leaf 56515293)) (.fork (.fork (leaf 4456855) (leaf 139103322218709)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 4276533) (leaf 130303738617901)) (leaf 46574649350)) (.fork (.fork (leaf 53188935) (leaf 1010224359954776731096469012504)) (leaf 66527500754985)))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 120409073868827)) (leaf 58383297)) (.fork (.fork (leaf 4506029) (leaf 812149115899509319876720771140)) (leaf 26941189365801))) (.fork (.fork (.fork (leaf 4407791) (leaf 136902151184565)) (leaf 444985893593)) (.fork (.fork (leaf 55220799) (leaf 1178595087991454503742496931932)) (leaf 86322065858587))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,(monoC true 21 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel))⟩,(incC true 9 19 4 (by decide +kernel))⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 111610833232003)) (leaf 57269049)) (.fork (.fork (leaf 4473285) (leaf 140204578398331)) (leaf 472235418401))) (.fork (.fork (.fork (leaf 4342095) (leaf 132507191877839)) (leaf 52615184480)) (.fork (.fork (leaf 54499815) (leaf 1124119076506712518494186946630)) (leaf 70927023808625)))) (.fork (.fork (.fork (.fork (leaf 4227457) (leaf 124806046703747)) (leaf 41877512257)) (.fork (.fork (leaf 4555249) (leaf 846815668756404478836625424406)) (leaf 56630687948871))) (.fork (.fork (.fork (leaf 4424173) (leaf 138003542139035)) (leaf 455724622579)) (.fork (.fork (leaf 55827081) (leaf 1228113899115946189564484649072)) (leaf 96218610196615))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨⟨(monoC true 17 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 105015105675311)) (leaf 56908557)) (.fork (.fork (leaf 4456937) (leaf 139105067180253)) (leaf 467537224469))) (.fork (.fork (.fork (leaf 4309327) (leaf 132505178546321)) (leaf 50467438656)) (.fork (.fork (leaf 53942691) (leaf 1064700371882249584611865968782)) (leaf 70926889525313)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 123709890928797)) (leaf 58384727)) (.fork (.fork (leaf 4530727) (leaf 827006209981051255601953849358)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 4424109) (leaf 136905372803301)) (leaf 452637237995)) (.fork (.fork (leaf 55581291) (leaf 1188499817268455153417690808416)) (leaf 95115071037483))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,(monoC true 23 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨⟨(monoC true 16 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 119307280507029)) (leaf 57826173)) (.fork (.fork (leaf 4489629) (leaf 653673446877058986333161201670)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4407735) (leaf 134702322573365)) (leaf 434381398715)) (.fork (.fork (leaf 54860307) (leaf 1143928535577249675705230409806)) (leaf 80823433846787)))) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 125909316427875)) (leaf 43354087511)) (.fork (.fork (leaf 5014110) (leaf 950815326183454880137596502112)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4440501) (leaf 138005018271867)) (leaf 458812007165)) (.fork (.fork (leaf 56154801) (leaf 1247920940039705221737177612408)) (leaf 99516876496949))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel))⟩,(monoC true 28 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 2 4 2 (by decide +kernel))⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨⟨(monoC true 19 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 101716972740661)) (leaf 56367819)) (.fork (.fork (leaf 4440573) (leaf 139100905971885)) (leaf 461630923525))) (.fork (.fork (.fork (leaf 4276489) (leaf 129207851573347)) (leaf 45501833335)) (.fork (.fork (leaf 53002939) (leaf 1005271996146404660473263865878)) (leaf 66524279136309)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 120406926319643)) (leaf 58203051)) (.fork (.fork (leaf 4506001) (leaf 762606125262424593148619816980)) (leaf 18144022454287))) (.fork (.fork (.fork (leaf 4407775) (leaf 135804653068439)) (leaf 443509318355)) (.fork (.fork (leaf 55073325) (leaf 1178586625400023222798062420060)) (leaf 85222285795459))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩,(monoC true 20 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩,(monoC true 30 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 107213323526147)) (leaf 57236277)) (.fork (.fork (leaf 4473257) (leaf 140203907735727)) (leaf 470893077275))) (.fork (.fork (.fork (leaf 4325755) (leaf 132507057856721)) (leaf 51944013910)) (.fork (.fork (leaf 54335955) (leaf 1119161876109595754168954421316)) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 4227445) (leaf 124805644050563)) (leaf 40266702889)) (.fork (.fork (leaf 4555201) (leaf 841863304062557166928214392852)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4424165) (leaf 138003407790235)) (leaf 455456154355)) (.fork (.fork (leaf 55794309) (leaf 1218209169838954549289179250796)) (leaf 96216999387271))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC true 25 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 103915996749877)) (leaf 56875785)) (.fork (.fork (leaf 4456919) (leaf 139105067032699)) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4309295) (leaf 131403384938543)) (leaf 49796268086)) (.fork (.fork (leaf 53762445) (leaf 1049843277800734667185862017064)) (leaf 70922862534689)))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 123709622493337)) (leaf 58384719)) (.fork (.fork (leaf 4522489) (leaf 827006209981051255051862458382)) (leaf 40134925950981))) (.fork (.fork (.fork (leaf 4424093) (leaf 136905372803241)) (leaf 452368769771)) (.fork (.fork (leaf 55433817) (leaf 1188499817268455151218130681952)) (leaf 92919001391241))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,(monoC true 23 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel))⟩,(endC h 38 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨⟨(monoC true 15 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 118207768879239)) (leaf 57662313)) (.fork (.fork (leaf 4489617) (leaf 140204578889967)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4407707) (leaf 134702322327605)) (leaf 54494462076)) (.fork (.fork (leaf 54712833) (leaf 1143923699357457876775989264462)) (leaf 76425118900227)))) (.fork (.fork (.fork (.fork (leaf 4243795) (leaf 125906229502117)) (leaf 43085619283)) (.fork (.fork (leaf 4596271) (leaf 931005867408065628105368862776)) (leaf 62129454243881))) (.fork (.fork (.fork (leaf 4440477) (leaf 138004616012003)) (leaf 458543538941)) (.fork (.fork (leaf 56122029) (leaf 1247920940039696207939779362936)) (leaf 98416693764227))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(monoC true 27 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 18 37 6 (by decide +kernel))⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 102814740209691)) (leaf 56548065)) (.fork (.fork (leaf 4456873) (leaf 139104396091565)) (leaf 464584073995))) (.fork (.fork (.fork (leaf 4292897) (leaf 130303739076653)) (leaf 47380054034)) (.fork (.fork (leaf 53385567) (leaf 1010224360840251973481320742936)) (leaf 66528305913909)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 122610110881991)) (leaf 58384687)) (.fork (.fork (leaf 4522397) (leaf 817101480593356630685620125706)) (leaf 31339772813353))) (.fork (.fork (.fork (leaf 4407803) (leaf 136903762026649)) (leaf 445254361817)) (.fork (.fork (leaf 55253571) (leaf 1183547452574598831010953281630)) (leaf 89619258433539))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩,(monoC true 21 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 4 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(endC h 22 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨⟨(monoC true 14 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 114908697059469)) (leaf 57449295)) (.fork (.fork (leaf 4473305) (leaf 140204578791547)) (leaf 473711993635))) (.fork (.fork (.fork (leaf 4366867) (leaf 133605898084451)) (leaf 53286355050)) (.fork (.fork (leaf 54532587) (leaf 1129066605497276867736515969096)) (leaf 70927023825015)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 124807791796355)) (leaf 42548682827)) (.fork (.fork (leaf 4555261) (leaf 886434585716887172541300916262)) (leaf 61029808201775))) (.fork (.fork (.fork (leaf 4424189) (leaf 138004481400955)) (leaf 456932729593)) (.fork (.fork (leaf 55958169) (leaf 1228113899115955198962762645616)) (leaf 96218744414255))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 17 35 5 (by decide +kernel))⟩,⟨⟨(monoC true 18 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 106115557138605)) (leaf 57056031)) (.fork (.fork (leaf 4456953) (leaf 139105067245789)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4309361) (leaf 132506252353681)) (leaf 51004375112)) (.fork (.fork (leaf 54122937) (leaf 1084492905179650891422031331382)) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 123710025162959)) (leaf 58384753)) (.fork (.fork (leaf 4538769) (leaf 831958574674898568059785117712)) (leaf 48933703852041))) (.fork (.fork (.fork (leaf 4424133) (leaf 137997233135739)) (leaf 453979579121)) (.fork (.fork (leaf 55614063) (leaf 1198399711211152762293703704676)) (leaf 95118829920301))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(monoC true 24 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,(endC h 55 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(incC true 15 31 5 (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 119311441272983)) (leaf 58006419)) (.fork (.fork (leaf 4489697) (leaf 732911281978543932467369525284)) (leaf 478275953455))) (.fork (.fork (.fork (leaf 4407751) (leaf 134705007239381)) (leaf 437468783299)) (.fork (.fork (leaf 54893079) (leaf 1158785629216065251710269030484)) (leaf 85218258313243)))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 127008827564131)) (leaf 43756789853)) (.fork (.fork (leaf 5021748) (leaf 965653078595662189055595044870)) (leaf 65427854778423))) (.fork (.fork (.fork (leaf 4440533) (leaf 138005018599603)) (leaf 460154348287)) (.fork (.fork (leaf 56187573) (leaf 1257824460501553204927940493436)) (leaf 99517815234611))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨⟨(monoC true 12 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 100615582834823)) (.fork (leaf 56318661) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 4440541) (leaf 138005018599635)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 4260177) (leaf 128107668906183)) (leaf 44562194537)) (.fork (.fork (leaf 5021876) (leaf 990405230067978467210733617168)) (leaf 65427854876743)))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 119311441666201)) (leaf 58022805)) (.fork (.fork (leaf 4489713) (leaf 742796666782183246296282071052)) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4407755) (leaf 134705544077493)) (leaf 440421933773)) (.fork (.fork (leaf 55024167) (leaf 1163737994057486516208356474966)) (leaf 85221614641283))))) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 107211444477955)) (leaf 57072417)) (.fork (.fork (leaf 4465183) (leaf 139105067245805)) (leaf 470490374939))) (.fork (.fork (.fork (leaf 4325665) (leaf 132506789159081)) (leaf 51272843340)) (.fork (.fork (leaf 54139323) (leaf 1104319288916514748262704726078)) (leaf 70926889607261)))) (.fork (.fork (.fork (.fork (leaf 4227417) (leaf 124801482793059)) (leaf 58399683)) (.fork (.fork (leaf 4538777) (leaf 831958574674898568059919335440)) (leaf 48934106603603))) (.fork (.fork (.fork (leaf 4424137) (leaf 138001260109979)) (leaf 454113813233)) (.fork (.fork (leaf 55630449) (leaf 1208304440340565946931072008296)) (leaf 95119231787051)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 102814740275227)) (leaf 56695539)) (.fork (.fork (leaf 4456879) (leaf 139104664461493)) (leaf 464718308107))) (.fork (.fork (.fork (leaf 4292941) (leaf 130307497681093)) (leaf 48051224604)) (.fork (.fork (leaf 53565813) (leaf 1015176725534081272640691126410)) (leaf 66528440279095)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 123709085524113)) (leaf 58384693)) (.fork (.fork (leaf 4522433) (leaf 822053844696854088489839919116)) (leaf 34636831121435))) (.fork (.fork (.fork (leaf 4407807) (leaf 136904298930329)) (leaf 450892194535)) (.fork (.fork (leaf 55384659) (leaf 1183547452611514839355532492894)) (leaf 89619526868995))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 114912858284177)) (leaf 57465681)) (.fork (.fork (leaf 4473315) (leaf 140204578824415)) (leaf 473846227747))) (.fork (.fork (.fork (leaf 4407683) (leaf 133606032564323)) (leaf 53689057392)) (.fork (.fork (leaf 54663675) (leaf 1129071441495734758279226654792)) (leaf 72018749857795)))) (.fork (.fork (.fork (.fork (leaf 4243763) (leaf 124807926014083)) (leaf 42686259806)) (.fork (.fork (leaf 4563499) (leaf 901291679798411096616602468428)) (leaf 61029942616163))) (.fork (.fork (.fork (leaf 4432411) (leaf 138004481663099)) (leaf 457066963705)) (.fork (.fork (leaf 55974555) (leaf 1228113899115955198964373258352)) (leaf 97318390046765))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 101716973625397)) (leaf 56498907)) (.fork (.fork (leaf 4456849) (leaf 139103322218653)) (leaf 463107498759))) (.fork (.fork (.fork (leaf 4276521) (leaf 129207986053219)) (leaf 45636067449)) (.fork (.fork (leaf 53008689) (leaf 1010214688548219814063071363096)) (leaf 66526426865737)))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 120407060602907)) (leaf 58219437)) (.fork (.fork (leaf 4506025) (leaf 767577834835439091427274178582)) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 4407779) (leaf 136901614280857)) (leaf 443643552467)) (.fork (.fork (leaf 55204413) (leaf 1178595087880760525202285363292)) (leaf 86322065793051))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 109411541508227)) (leaf 57252663)) (.fork (.fork (leaf 4473269) (leaf 140204577906811)) (leaf 472101184289))) (.fork (.fork (.fork (leaf 4334095) (leaf 132507191861423)) (leaf 52212482138)) (.fork (.fork (leaf 54483429) (leaf 1119166712108040132263515553860)) (leaf 70927023808577)))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 124805778268291)) (leaf 41206341687)) (.fork (.fork (leaf 4555235) (leaf 846815668756404478286534066198)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4424169) (leaf 138003407855771)) (leaf 455590388467)) (.fork (.fork (leaf 55810695) (leaf 1223161534459014884902752075886)) (leaf 96218475782191)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 103915996946589)) (leaf 56892171)) (.fork (.fork (leaf 4456927) (leaf 139105067163771)) (leaf 466329117457))) (.fork (.fork (.fork (leaf 4309323) (leaf 131403384971311)) (leaf 50064736314)) (.fork (.fork (leaf 53926305) (leaf 1059748007188411278803332268172)) (leaf 70926621089857)))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 123709622509721)) (leaf 58384725)) (.fork (.fork (leaf 4522493) (leaf 827006209981051255601953816590)) (leaf 44535523156041))) (.fork (.fork (.fork (leaf 4424105) (leaf 136905372803273)) (leaf 452503003883)) (.fork (.fork (leaf 55450203) (leaf 1188499817268455153417153937504)) (leaf 94018647187587))))) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 118210990497927)) (leaf 57809787)) (.fork (.fork (leaf 4489627) (leaf 140204713140347)) (leaf 475457037097))) (.fork (.fork (.fork (leaf 4407727) (leaf 134702322458677)) (leaf 54628696190)) (.fork (.fork (leaf 54843921) (leaf 1143928535060736335292688089166)) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 4260129) (leaf 125908377215173)) (leaf 43219853397)) (.fork (.fork (leaf 4972718) (leaf 935920755438411884356153589818)) (leaf 62129454243913))) (.fork (.fork (.fork (leaf 4440493) (leaf 138004750229731)) (leaf 458677773053)) (.fork (.fork (leaf 56138415) (leaf 1247920940039705221736103870584)) (leaf 99516339658901)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 100617059377319)) (leaf 56351433)) (.fork (.fork (leaf 4440557) (leaf 138005287166179)) (leaf 461496689413))) (.fork (.fork (.fork (leaf 4268551) (leaf 129207851311203)) (leaf 45099130993)) (.fork (.fork (leaf 52822711) (leaf 990414902064898750246649135120)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 120406926254107)) (leaf 58186665)) (.fork (.fork (leaf 4497955) (leaf 757673105447744466510940487698)) (leaf 11545476112387))) (.fork (.fork (.fork (leaf 4407767) (leaf 135801968418967)) (leaf 443375084243)) (.fork (.fork (leaf 55056939) (leaf 1168690358751333830316596461656)) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 107212249784323)) (leaf 57105189)) (.fork (.fork (leaf 4473241) (leaf 140203773255855)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 4325719) (leaf 132507057823917)) (leaf 51809779796)) (.fork (.fork (leaf 54319569) (leaf 1109271653573455062323789299776)) (leaf 70926889607285)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 124802288115811)) (leaf 40132468775)) (.fork (.fork (leaf 4538849) (leaf 841863303177095435342177665044)) (leaf 56628003282983))) (.fork (.fork (.fork (leaf 4424161) (leaf 138001528610971)) (leaf 455321920243)) (.fork (.fork (leaf 55777923) (leaf 1208304440598833875863278780520)) (leaf 96214716899371)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 103915459813421)) (leaf 56728311)) (.fork (.fork (leaf 4456913) (leaf 139105066770555)) (leaf 466060649233))) (.fork (.fork (.fork (leaf 4301323) (leaf 131403384741935)) (leaf 48856629288)) (.fork (.fork (leaf 53746059) (leaf 1049828770395719859609753681960)) (leaf 69826438291503)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 123709622395033)) (leaf 58384717)) (.fork (.fork (leaf 4522465) (leaf 822053845287203943693542785036)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4424089) (leaf 136904835899593)) (leaf 451160662759)) (.fork (.fork (leaf 55417431) (leaf 1188499817268446144018875940960)) (leaf 91819355463811))))) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 117110136316053)) (leaf 57645927)) (.fork (.fork (leaf 4473337) (leaf 140204578889919)) (leaf 475188568873))) (.fork (.fork (.fork (leaf 4407703) (leaf 134702322065461)) (leaf 54225993848)) (.fork (.fork (leaf 54696447) (leaf 1134023806189555049689116655690)) (leaf 72020360470531)))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 124808731320451)) (leaf 42951385169)) (.fork (.fork (leaf 4587985) (leaf 921101138278652443468940214356)) (leaf 62127843418185))) (.fork (.fork (.fork (leaf 4440475) (leaf 138004481728715)) (leaf 457335431929)) (.fork (.fork (leaf 56007327) (leaf 1242968575382764907675556167798)) (leaf 97318524526737))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 101717107974297)) (leaf 56531679)) (.fork (.fork (leaf 4456857) (leaf 139104127590573)) (leaf 464449839883))) (.fork (.fork (.fork (leaf 4276565) (leaf 130303738880045)) (leaf 46843117578)) (.fork (.fork (leaf 53205321) (leaf 1010224360840251973481186525208)) (leaf 66527500755017)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 122609976533143)) (leaf 58384681)) (.fork (.fork (leaf 4522393) (leaf 817101480593356629586108497930)) (leaf 29140078338053))) (.fork (.fork (.fork (leaf 4407799) (leaf 136903761928345)) (leaf 445120127705)) (.fork (.fork (leaf 55237185) (leaf 1183538385630951721292142985310)) (leaf 87421576536091))))) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 113811198713999)) (leaf 57285435)) (.fork (.fork (leaf 4473289) (leaf 140204578660475)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4358447) (leaf 133605897822307)) (leaf 52883652708)) (.fork (.fork (leaf 54516201) (leaf 1124119076801860423673539772486)) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 124806583574659)) (leaf 42280214599)) (.fork (.fork (leaf 4555257) (leaf 851768033450251791294590943256)) (leaf 57731273482311))) (.fork (.fork (.fork (leaf 4424185) (leaf 138003676356763)) (leaf 455858856691)) (.fork (.fork (leaf 55941783) (leaf 1228113899115955196763739390064)) (leaf 96218744217647)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 106115288703129)) (leaf 56924943)) (.fork (.fork (leaf 4456945) (leaf 139105067229307)) (leaf 467671458581))) (.fork (.fork (.fork (leaf 4309329) (leaf 132505178595473)) (leaf 50601672770)) (.fork (.fork (leaf 53959077) (leaf 1079557465668652625655670014100)) (leaf 70926889590849)))) (.fork (.fork (.fork (.fork (leaf 4227409) (leaf 123709890961617)) (leaf 58384743)) (.fork (.fork (leaf 4538755) (leaf 831958574084535202057401466896)) (leaf 47834058006599))) (.fork (.fork (.fork (leaf 4424129) (leaf 136905641205941)) (leaf 452771472107)) (.fork (.fork (leaf 55597677) (leaf 1193447346517305449837751713954)) (leaf 95118293082253))))) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 119311307448473)) (leaf 57842559)) (.fork (.fork (leaf 4489645) (leaf 713101823203226734181090525200)) (leaf 476933612333))) (.fork (.fork (.fork (leaf 4407743) (leaf 134702591025205)) (leaf 437334549187)) (.fork (.fork (leaf 54876693) (leaf 1148880900271092483464258715728)) (leaf 85214231765019)))) (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 125909316690019)) (leaf 43488321625)) (.fork (.fork (leaf 5014111) (leaf 955748349207967563039883952259)) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4440517) (leaf 138005018534011)) (leaf 460020114175)) (.fork (.fork (leaf 56171187) (leaf 1252872095844639916863203786938)) (leaf 99517413531813))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 100617059360903)) (leaf 56335047)) (.fork (.fork (leaf 4440549) (leaf 138005152948451)) (leaf 461362455301))) (.fork (.fork (.fork (leaf 4260209) (leaf 128107668971721)) (leaf 44964896879)) (.fork (.fork (leaf 5218508) (leaf 990414902064898750246514917392)) (leaf 65427989127267)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 119311441764505)) (leaf 58039191)) (.fork (.fork (leaf 4489723) (leaf 747749031476021552104815771662)) (leaf 7147429601283))) (.fork (.fork (.fork (leaf 4407759) (leaf 134705812644067)) (leaf 440556167885)) (.fork (.fork (leaf 55040553) (leaf 1163737994057491022557568614486)) (leaf 85221748859011))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 107211712913411)) (leaf 57088803)) (.fork (.fork (leaf 4473219) (leaf 140202833862863)) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4325687) (leaf 132506789388457)) (leaf 51407077454)) (.fork (.fork (leaf 54303183) (leaf 1109271653573446052925511303232)) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 124801751244899)) (leaf 38118957065)) (.fork (.fork (leaf 4538781) (leaf 836910939368709853920291733522)) (leaf 52229017165851))) (.fork (.fork (.fork (leaf 4424157) (leaf 138001394393243)) (leaf 454248047345)) (.fork (.fork (leaf 55761537) (leaf 1208304440598833875861399470184)) (leaf 95119232573485)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 102814874558491)) (leaf 56711925)) (.fork (.fork (leaf 4456897) (leaf 139105066262651)) (leaf 464852542219))) (.fork (.fork (.fork (leaf 4292945) (leaf 130307766132963)) (leaf 48453926946)) (.fork (.fork (leaf 53582199) (leaf 1020129090227928585098253926428)) (leaf 68723570810925)))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 123709085573265)) (leaf 58384695)) (.fork (.fork (leaf 4522461) (leaf 822053845287203942044074016780)) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4424081) (leaf 136904835899561)) (leaf 451026428647)) (.fork (.fork (leaf 55401045) (leaf 1183547452611514839356069363806)) (leaf 89620063739907))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 116008879808643)) (leaf 57629541)) (.fork (.fork (leaf 4473321) (leaf 140204578857083)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 4407687) (leaf 133606435217507)) (leaf 53823291506)) (.fork (.fork (leaf 54680061) (leaf 1129071441495734758279360872520)) (leaf 72019286728707)))) (.fork (.fork (.fork (.fork (leaf 4243787) (leaf 124808194449539)) (leaf 42817151055)) (.fork (.fork (leaf 4571537) (leaf 911196408632676376074215096368)) (leaf 62125695688749))) (.fork (.fork (.fork (leaf 4440451) (leaf 138004481728683)) (leaf 457201197817)) (.fork (.fork (leaf 55990941) (leaf 1242968575345848894931856703606)) (leaf 97318390276241))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 101716973658265)) (leaf 56515293)) (.fork (.fork (leaf 4456855) (leaf 139103322218709)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 4276533) (leaf 130303738617901)) (leaf 46574649350)) (.fork (.fork (leaf 53188935) (leaf 1010224359954776731096469012504)) (leaf 66527500754985)))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 120409073868827)) (leaf 58383297)) (.fork (.fork (leaf 4506029) (leaf 812149115899509319876720771140)) (leaf 26941189365801))) (.fork (.fork (.fork (leaf 4407791) (leaf 136902151184565)) (leaf 444985893593)) (.fork (.fork (leaf 55220799) (leaf 1178595087991454503742496931932)) (leaf 86322065858587))))) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 111610833232003)) (leaf 57269049)) (.fork (.fork (leaf 4473285) (leaf 140204578398331)) (leaf 472235418401))) (.fork (.fork (.fork (leaf 4342095) (leaf 132507191877839)) (leaf 52615184480)) (.fork (.fork (leaf 54499815) (leaf 1124119076506712518494186946630)) (leaf 70927023808625)))) (.fork (.fork (.fork (.fork (leaf 4227457) (leaf 124806046703747)) (leaf 41877512257)) (.fork (.fork (leaf 4555249) (leaf 846815668756404478836625424406)) (leaf 56630687948871))) (.fork (.fork (.fork (leaf 4424173) (leaf 138003542139035)) (leaf 455724622579)) (.fork (.fork (leaf 55827081) (leaf 1228113899115946189564484649072)) (leaf 96218610196615)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 105015105675311)) (leaf 56908557)) (.fork (.fork (leaf 4456937) (leaf 139105067180253)) (leaf 467537224469))) (.fork (.fork (.fork (leaf 4309327) (leaf 132505178546321)) (leaf 50467438656)) (.fork (.fork (leaf 53942691) (leaf 1064700371882249584611865968782)) (leaf 70926889525313)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 123709890928797)) (leaf 58384727)) (.fork (.fork (leaf 4530727) (leaf 827006209981051255601953849358)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 4424109) (leaf 136905372803301)) (leaf 452637237995)) (.fork (.fork (leaf 55581291) (leaf 1188499817268455153417690808416)) (leaf 95115071037483))))) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 119307280507029)) (leaf 57826173)) (.fork (.fork (leaf 4489629) (leaf 653673446877058986333161201670)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4407735) (leaf 134702322573365)) (leaf 434381398715)) (.fork (.fork (leaf 54860307) (leaf 1143928535577249675705230409806)) (leaf 80823433846787)))) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 125909316427875)) (leaf 43354087511)) (.fork (.fork (leaf 5014110) (leaf 950815326183454880137596502112)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4440501) (leaf 138005018271867)) (leaf 458812007165)) (.fork (.fork (leaf 56154801) (leaf 1247920940039705221737177612408)) (leaf 99516876496949)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 101716972740661)) (leaf 56367819)) (.fork (.fork (leaf 4440573) (leaf 139100905971885)) (leaf 461630923525))) (.fork (.fork (.fork (leaf 4276489) (leaf 129207851573347)) (leaf 45501833335)) (.fork (.fork (leaf 53002939) (leaf 1005271996146404660473263865878)) (leaf 66524279136309)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 120406926319643)) (leaf 58203051)) (.fork (.fork (leaf 4506001) (leaf 762606125262424593148619816980)) (leaf 18144022454287))) (.fork (.fork (.fork (leaf 4407775) (leaf 135804653068439)) (leaf 443509318355)) (.fork (.fork (leaf 55073325) (leaf 1178586625400023222798062420060)) (leaf 85222285795459))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 107213323526147)) (leaf 57236277)) (.fork (.fork (leaf 4473257) (leaf 140203907735727)) (leaf 470893077275))) (.fork (.fork (.fork (leaf 4325755) (leaf 132507057856721)) (leaf 51944013910)) (.fork (.fork (leaf 54335955) (leaf 1119161876109595754168954421316)) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 4227445) (leaf 124805644050563)) (leaf 40266702889)) (.fork (.fork (leaf 4555201) (leaf 841863304062557166928214392852)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4424165) (leaf 138003407790235)) (leaf 455456154355)) (.fork (.fork (leaf 55794309) (leaf 1218209169838954549289179250796)) (leaf 96216999387271)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 103915996749877)) (leaf 56875785)) (.fork (.fork (leaf 4456919) (leaf 139105067032699)) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4309295) (leaf 131403384938543)) (leaf 49796268086)) (.fork (.fork (leaf 53762445) (leaf 1049843277800734667185862017064)) (leaf 70922862534689)))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 123709622493337)) (leaf 58384719)) (.fork (.fork (leaf 4522489) (leaf 827006209981051255051862458382)) (leaf 40134925950981))) (.fork (.fork (.fork (leaf 4424093) (leaf 136905372803241)) (leaf 452368769771)) (.fork (.fork (leaf 55433817) (leaf 1188499817268455151218130681952)) (leaf 92919001391241))))) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 118207768879239)) (leaf 57662313)) (.fork (.fork (leaf 4489617) (leaf 140204578889967)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4407707) (leaf 134702322327605)) (leaf 54494462076)) (.fork (.fork (leaf 54712833) (leaf 1143923699357457876775989264462)) (leaf 76425118900227)))) (.fork (.fork (.fork (.fork (leaf 4243795) (leaf 125906229502117)) (leaf 43085619283)) (.fork (.fork (leaf 4596271) (leaf 931005867408065628105368862776)) (leaf 62129454243881))) (.fork (.fork (.fork (leaf 4440477) (leaf 138004616012003)) (leaf 458543538941)) (.fork (.fork (leaf 56122029) (leaf 1247920940039696207939779362936)) (leaf 98416693764227))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 102814740209691)) (leaf 56548065)) (.fork (.fork (leaf 4456873) (leaf 139104396091565)) (leaf 464584073995))) (.fork (.fork (.fork (leaf 4292897) (leaf 130303739076653)) (leaf 47380054034)) (.fork (.fork (leaf 53385567) (leaf 1010224360840251973481320742936)) (leaf 66528305913909)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 122610110881991)) (leaf 58384687)) (.fork (.fork (leaf 4522397) (leaf 817101480593356630685620125706)) (leaf 31339772813353))) (.fork (.fork (.fork (leaf 4407803) (leaf 136903762026649)) (leaf 445254361817)) (.fork (.fork (leaf 55253571) (leaf 1183547452574598831010953281630)) (leaf 89619258433539))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 114908697059469)) (leaf 57449295)) (.fork (.fork (leaf 4473305) (leaf 140204578791547)) (leaf 473711993635))) (.fork (.fork (.fork (leaf 4366867) (leaf 133605898084451)) (leaf 53286355050)) (.fork (.fork (leaf 54532587) (leaf 1129066605497276867736515969096)) (leaf 70927023825015)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 124807791796355)) (leaf 42548682827)) (.fork (.fork (leaf 4555261) (leaf 886434585716887172541300916262)) (leaf 61029808201775))) (.fork (.fork (.fork (leaf 4424189) (leaf 138004481400955)) (leaf 456932729593)) (.fork (.fork (leaf 55958169) (leaf 1228113899115955198962762645616)) (leaf 96218744414255)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 106115557138605)) (leaf 57056031)) (.fork (.fork (leaf 4456953) (leaf 139105067245789)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4309361) (leaf 132506252353681)) (leaf 51004375112)) (.fork (.fork (leaf 54122937) (leaf 1084492905179650891422031331382)) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 123710025162959)) (leaf 58384753)) (.fork (.fork (leaf 4538769) (leaf 831958574674898568059785117712)) (leaf 48933703852041))) (.fork (.fork (.fork (leaf 4424133) (leaf 137997233135739)) (leaf 453979579121)) (.fork (.fork (leaf 55614063) (leaf 1198399711211152762293703704676)) (leaf 95118829920301))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 119311441272983)) (leaf 58006419)) (.fork (.fork (leaf 4489697) (leaf 732911281978543932467369525284)) (leaf 478275953455))) (.fork (.fork (.fork (leaf 4407751) (leaf 134705007239381)) (leaf 437468783299)) (.fork (.fork (leaf 54893079) (leaf 1158785629216065251710269030484)) (leaf 85218258313243)))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 127008827564131)) (leaf 43756789853)) (.fork (.fork (leaf 5021748) (leaf 965653078595662189055595044870)) (leaf 65427854778423))) (.fork (.fork (.fork (leaf 4440533) (leaf 138005018599603)) (leaf 460154348287)) (.fork (.fork (leaf 56187573) (leaf 1257824460501553204927940493436)) (leaf 99517815234611))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x4c1d983bf08c20a3414a84df07460e8430a82b9041e14b410382a903fe07d40f58625053a11f42108425055a0a2c147831f030a086c15d818d057e064c0cb819b058e0b340d681b5037a071416d81d703be079c0f881fb0c1a082c1014625800e004c008846103060a54301818104e205e41fa82ed03b20b740e381bf036e06bc16782c9033a189410d8319063e0aac156861b073a0e6c15a82b10992134426d84dd0a4e127c2f685f70282051409a461b8002000c007800700260d0c1aa83bd077e118c011853d0c360144150806d0aaa154c022835b04de153a313c001000a0d1400b82630c0605fc0c0834d072e0e742a382b507fe132426884dd0b1a1674086812101f51896000800b0006003c00883b306860d541de80170046060c013828d052a061c0c582630c060604138817907ea1844188828f041a0af4102819103fa06540f9819903d20b1417582cb03ae185c0d582db073a0e6c0d981c5056a0ac40dd81bd0992149c0e181b505b206b40ea82cd05d20b1c0f3819b03e20be40cb82c105fe0a840c982910aaa154c30383f907ba09d41ad826f031a160c15182bb01a604dc216818501e2051414580c3024a16e421485888c47002400a85150a560adc26f82b88c4300040058009002a000c007800700260ecc1de83bf08c2118c1468295007a0984233846b08da11ec2428427079e0f4c15682af053a0a2c1478327030a08b415d831f031a086c15f8193032e066c0cf82cb035606cc0dd81c30c420a6428a852b0896104c1548291058606740d082cd035a06d40de81c5039a075417481e703e207ec101820b061e086418e822b064a08d41988241048e0cf41a082b709be0ae2310c009002a000c00783bd077e0a5401e82d903aa0ba40f381f103f6080c105862109be0e8c1d0860d055214b422482b905220d041618247033a09040d08331059a08d40d68325036a08ac0de831d038a086416d821303ae0834175820503d207f40f9460d800200441a18355002e008c0c18027007a098c301827102f20fd4187831104320c5c106831d0556081411581fd05fe0c9417c823505420cc4120824704960d0412a82b90aaa154c13a835b04de0a8c21685230a4a16142dd80d301e2030a310c009002a000c0078011077a0efc14a803d04c2092430181810c420aa4187831104320c5c106831d0556081411581fd064a07cc11a832d03d20cc417582410672075c1708247067a0b6c1a082b7038a14e428381bd057206d40d682cd03420674161829107f20f7428485930c1a04ec2878521028a0ac409483a70756167414d84cb0569188600480150006003c1de8295007a098428b8449056e0a4419e82c30482067419881a1046a0b3419281ad045606d418e81bd0432071410982db041a075c10282eb03fa07cc0f4461f80120054001800f077e00f413082150626086c15482230a2e08ac15b8325067a08d412083308c3b000c007800700260efc231802304de153a30dc0010016000c007800700260ecc1da83bd077e11841468295064e08b4112821d0c2a083c10381ff05f607a417581d70c2e0b6c14981c508f60f3c1e981bd055a0a2c14781b5063e06140d6821b05760b340c681a1057e06740c981970586066c148819f08920b2c15481ab062206cc10681bb040a070c0fe82d905f207540f382e88c33002400a80070026119401e82610492090c11e833304820acc123853306820ae230bc0010016000c007801107660ef400b8183051a0a540c3818b04c6180c0c0827102f20fd40eb82db038a06f40da81ad059a0b1c0cd81970326181c0c682bb030a0a2c1f383b9051e0af40c881950582066414882c508320f7416585810356051c0d9815b037605440e182d905c20a6c20e85a28c2b002400a8003001e0efc01e82150626086c15482230a5a08ac15c8325068208d412382410661184e0008003001e001c009834306aa0efc23180230aaa154c1ac826f0a9d1846000800b0006003c1de83bf051a0a541e5844707720a44154828b05860c440c28193041a0aec102818d03fa181c0f9819b03d20b1c17582cd03ae06b416d81b5038a06f2307c007002611840ef82eb03ce0a740f8847d03f60ab4101831d04160864187460d8002002c001800f000e004c00883bd08c2060c301827102f20fd4233847b084e1664156829d02960c7c174815b03ce053c0f8859303f6142410182ab04160c5c187460b8016002400a8003001e001c0098011079a0d4423f80170306098c301817f030209c40bc83f508320fe41ee84130b02034c084813701e204840a280b9017a032407c81250bba13e429784f30b3210242c4840107aa16842cd46098002002c00480150006003c003801300220ecc1da83bd077e1184231801703060a3414a81870316098c301818104e205e41fa84fd09f612bc25684b109660aa414c829d05260ab41578327045a0c7c10d8311041a08140fe81f303d20bac0eb82db038a06f40da81ad059a0b1c0cd81970326181c0c682bb030a0a2c1f383b9051e0af40c881950582066414882c507f20f741658581035604dc0d98145037604941698297081a10042c446078002002c001800f07660ef40c782bf03220a3c16083cb052118160048015000e004c232803d04c20924121823d06660904159833d0a3a0ada301c17d02f5) (ReplayFast.packedGroup 6 0xa540c3818b0c0609c40bc8225063e087410d83130622083c1068207040a07fc0fe81f503e607ac0f482ed05d607640eb861705ba0b6c13581c7038a06fc0de81b7036a06bc0d682cf059a0b24163819d033618440cb828f03260af415f8191031a0b0415d8291030a0a2c1f3860a8c4700040058009002a000c00780070026001400883b306860d141aa83bd077e118400b8183051a0a540c3818b007a098c301817f030209c40bc8327045a089410e8623064a08ac111821b042a083c10381ff03ea07ac303829909c6139428a852b0822112c209828f05520a4415e8311032208341608205033607f416381f3059a07a40d6860f036a075c0de81cf038a071c0e681bf03aa0b840db81af059e0b240ce82c303260afc0c682bb030a0a2c1f38421053a0ba40f381f105f207ec17f82a104060c1c105830f04320c5c110831d055608a4156832308ee08cc197823f048a186c15c8341067e091c19d825104aa096419b82b7074a0e8c1d083930aaa154c1ad861d008a01b402780510a7614f41af8627086a159c152461b80120054001800f00220ef41a38363002e060c013803d04c60984301827102f20fd41ca84df056e0cf419d8241066e092c19882570656186c29e829b0b4a023c0a8809502b6021c0a3853b0b0a09d422982a306d21562303c0010016002400a8003001e001c009801107660ef41df834706c6118400b8183004e0a3414a8187031600f413182610c060604138817907ea181c15484eb09da145c296844708920a3c14882bd03220b040cd82c7059a06b40da81bd038a0b6c0eb8613053a0bb417581d905c607a416e81f3038e07f418081bf040a06dc106830b035e084c1678219062e0b24110831d0556067411482ad05860c8c0c98233057e0cbc0c6823f0576061414583e70c520adc19e833b04820cdc12583410662095c15c832b072a186c29e829b011e107420f80950b46021c0a881670a76056c0b8814702ca16142ed827508a6116415182a706ba156230dc0110c0606041d483a7056a0ac426e84a50c3518a6004801509be0e8c1d086290571184e000800b000e004c230828d052a11f421082ad05160c740c282190576084c0c6820d057e08140c981fd058607cc0ce81e90592078416781d9035e0b740db81c7037d18a6000801106860d5400b8183004e0a3414a82630c0609c40bc83f505da0bac0ec81e905ba07cc17d81c703fa0a840df8205036e08340d78213059e086418b82c904420aac0ce822905860c8c0c98233057e0cbc0c6823f057609140c2833f051609541f3855504ea16142ec814702b60552303c0010016002400a8003001e001c009800500220ecc1de8461002e060c018828d052a061c0c5803d04c60984124860302fe0604138817907ea0c44106820503fa07cc0f4860f03ae185c16d8353038a06f40da81ad059a0b1c0cd81970326181c0c682bb030a0a2c1f383b908420a3c14e82bd03220654160819905220b1420c83f907ba104c22482cb0b0206ac069810902be06cc078812102e206ec06780f701f205ac0e1859305b209fc0ea82e903ce07c417c81fb0542080c105830f04320c5c110831d055608a415686290646122425884770bfa08cc294832f047e184c1d2839b0c2a0ac4195833104820ce4123862704a2092a30ac0110306180c138817907ea127c25285270bdd184e0048003001e001c009800500220efc2318465002e060c01e826304c2180c138817907ea0adc2bc833d067601340538241049601b4054833104aa013c04c832b0a76184c245837b0b320ac424c849f0bdd188e0058009002a000c0078007002600441df83cd08c2060c14a803d04c20924301818104e205e41fa8235065a0cc41208339048e0cf4125834104aa095c31182990c2a187c15b820f0a72147428b8507040e0ae415481ff072a07d40f58625053a0bb40ec82dd038e06fc0db81af059e0b240ce860d04360c6418f82ab055a11dc288850d0c3618a40cd82c7059a06b40da81bd038a0b6c171829b083a168c06e811301e2048405b80fb020e17fc2848591078a0fdc2ce46298002002c001800f00220ecc1de801703060a340c3818b04c6180c0c0827102f20fd40cb81930c0e063415d818505160f9c1dc828f057a0644160829107f20f7428485810b26042409080f68c3700440c18603030209c40bc83f507520e9c15a82b10992134426d849f0bee17ac09a814502811836000800b0006003c00883b3077a005c00f8183051a0a540c3818b04c6180c0c0827102f20fd43088311051e083415e8205032207f40f981e905d6075c30b82db04d60ea41d381c5056a0ac40de850f036a06b416682c70336065c16081930522181c1ee818d0576061414583e70c16160423b84db0212057c090817101f205ac2cc84990be11896000800b0006003c003801300220ecc1de834706c6118400b8183004e0a3414a82630c060604138817907ea11f42108425055a0a2c147831f030a086c15d8311031a083415f8205032607f40cb81f3033607a416381e1059a07640d682dd036a071c0de81bf038a06dc16d81af03ae0b3c0ef82c903ce0bcc0ce81f1058607ec17f829104060fe41ee820b061e0c5c15585090b2603dc09081090b02160c216827508a20a8c14f83690ab11856000800b00120054001800f000e)) (q (ReplayFast.packedGroup 4 0x7ac0f482ed05d607640eb861705ba0b6c0e381c5037e06f40db81b5035e06b416782cd05920b1c0ce819b0c22065c1478193057a0afc0c8818d032a0b0415d819905220614162841907f20f7414582cb07ce06ac2c081b3021204dc0dd8121028a070c07b812505b2164c0ea827f05d2079c0f881fb04060c1c105830f04320c5c18e82ab0456116c19282a5046a08ec11f8337048a0cec19f82b704b20e941ce8567056a09f4264858c8c0b00040058009002a000c007800700260ecc1da83bf06920d44230846308ca00741468295030e062c31082b30a3a13f427d84af095a12c425982a905320a7414982ad055e137c1d78605056e08dc304832704d20d9c1168225063e087410d83130622083c1068207040a07fc0fe81f503e607ac0f482ed05d6076430b82dd072e071c2a481bf04a606dc12581af06760b3c11f82c90476067411a8611064a0a3c11582bd063a064410c8195061e066410582c504060b2c0fd81ab03e206cc0f381bb05d2070c0ea82d88c4300040058009002a000c007800700260ed41df846108c600f4130824904860ccc11b86210526188c15784f70a3214bc27884ef0966121c24482a905320a74156860b045a08c411a83310482091c19e8341056e137c15c460b8002002c001800f07660ef400f8183051a) (q (ReplayFast.packedGroup 2 0x4c00883b3076a0d141aa83bd077e11842318465002e060c0178031051a0a540c3818b007a098c301818104e205e41fa86210566147429984fd09f612bc25684b109660aa414c829d05260ab415786050c320ae411b8341064e091c1168225063e087410d83130622083c1068207040a07fc0fe81f503e6) (ReplayFast.packedGroup 0 0x800b00120054001800f000e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x10000000000001000000001010202040200000081000000040400810281010660 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000000001000000001010202040200000081000000040400810281010660 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x83b10015)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x820 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x820 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (ReplayFast.packedGroup 4 0xed41de83bf08c2118c1db83bb07a2108c1e4840f088a0a2c147829105260a5414c829d055206140c4818b057a0644160819b058e0b340d681b5037a071416d81d705d607a40f981fd040a0834188821b007a181c15784df0a260e8c1d086090a6612c415c82ad06820c7c123822d04820c9c11e82368c13000400580150006003c003801300220ecc1da834306aa0ef41df846308ca0edc1dd83d108460f041e1842b0792103c22280170306009c145828f05220a4c14a8299053a0aa40c2818903160af40c882c103360b1c16681ad036a06f40e282db03ae0bac0f481f303fa08141068311007a098c13082490486180c138817907ea160406980f10186033c30282350c0e0abc15985fd06620ccc1208237048e0c9c125822d04aa089410e831906260aac107820703fe0c0417d82a10aa615541ad82750546148c29285ba8c0f002400a80070026119401e82610c0a08d428c852f09660acc1988241048e0cf41a082b709be0ae2302c0010016000c007800700260ecc1da83bd077e118423183b707760f4421183c9081e1114145828f05220a4c14a8299053a0aa40c2818903160af40c882c103360b1c16681ad036a06f40e282db03ae0bac0f481f303fa081410683110436088c1158231064a08b4157831f09120ab2301c17d02f5) (ReplayFast.packedGroup 3 0x4005800f000e004c008846508fe0f4421183c107860f6400b8183007a098c1308603030209c40bc83f50b02034c08480f10242032407c8605046a181c304860b05661774198847704820cf415b85070a1a1662305c0010016002400a8003001e001c00983b3076a0ef41df846108c60edc1dd83d108460f24207844505160a3c1488293052a0a6414e82a9030a06240c582bd03220b040cd82c7059a06b40da81bd038a0b6c0eb82eb03d207cc0fe8205041a0c4410d803d04c2181c15786090a3a12c415b82ad067a0c7c120822d047a08dc19346098002002c00480150006003c00380130766))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x1000000001010002080200000081000000040400010080010260 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000001010002080200000081000000040400010080010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x83b10015)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x820 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x820 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x51418e82190c22084c0f9820d040a07f230ac009002a000c0078007002600140088357077e0f341a3835106ca0d2c2318465002e060c01382b7007a098c130833d0482180c138817907ea18341598331046a181c1548311041a08140fe81f30c2a0c74115822f064a0cac157852f09de0ae414c8591072a0b6405b854303aa03c41ed82e901a60bcc2c2829f04ea126c15883770ae518560048015000e004c23f860d043218441878145041604c410185dd03f613bc0f8829903ce0b6417481d48c1f00040058009002a000c007800700260ecc1aa8357077e0d94231846508fe005c0108033001a0a4415b803d04c6098419e82410c06060430682b3066208d4303828f0516061415d818d057e064c161819d034206940d581b30376070c0e581d30c1e0abc192822b063a0864109820d040a07f40f981e90c2607940f781f90402082430a829d05d6075c3088145024a04ac096861905520c3c186820b062a080c15581fb03e2079c17882e9053e07542288455039a0b6416982990a560ae41ca83af0c2e163421a85a90b5e16c413682810add18660008009002a000c007800700260d541ab836508fe005c0108033001a098c30181810a5a112c15c8299072a0ebc16c82db03aa0b4c17481e705e607c414f81fb0406082c10883150556114422a86170b1a10d42d485af0b6209b4140856e8c2f000c1a4835106ca180c0bf8181080e10342a482968c23000c0078357026e04e409f86110896185c14c82d903aa0ba40f382f303e20a7c0fd845104060aac10583150421184600480150006003c0028011077e0f341a3835106ca0d2c30382a90b220c3c295820b0572080c1ca81fb0a8607c41ed86108c2f0054001800f09d613b422585d905320aac16c831503aa0844174820b03ce080c0fd81f08c2b000400580150006003c00983b506ae0efc00b826308de11c421382930592069c0d681b5037a071430a82a909d6112c14c82db03ae077c0f382f303e20a7c0fd82030416084418a82ab08a211542ea85af027e0514096461580120054001800500220d5c1a3835106ca0d2c00b8263061e0c34105831504060aac0fd81f103ce0bc40ef829f03ae114422a82db0b5e0a64096852b028a0ae409b813f072a18441ed85428c27000400583b503ba0b9c0ea829d039a109c0e28293037a0b240da81ad034d1846000801106860d541ab8017030600c4131860304e205e41fa81e505e207bc17b829f03f20bf4150820104120c3418a82ab08a211542c285d5085a09fc151855506b6154a307c00b00120054001800f000e004c1e6800d0c0e13c42778487090a16442be8139028a048a303c0010016002400a8003001e001c009800500220ec41da834306aa0d5c1df834706a20d941a5846108c6119400b818300620a4415b803d04c6098419e82410c0609c40bc83f50c1a0acc1988235046208b41e283c70866104422383d3084a0ee41dd829905520a4c14e828b051a061415d818d031e0644160819b058e06940d581b30376070c16c81d505d2079c0f881fb0406082c18782190c1208fc19d824b0682093c12a860704560c94157852f09120ae41568395063e150c10d831707b60c44155820d040a07f417f81f305f20bcc150829f08a211542c58125028a04dc09f85850baa10b413f82a30aaa0d6c2a94607800e004c1ab8461002e00ac01882630c060604111831d04360c5c15683110556083410281fd03e60bcc14f845108aa162c08681250242051407f8101027e175413f85c9098209e423c85be8c1b00040058009002a000c00780070026001400883b1076a0d5c1df834906a20d942308463002e060c14882b7007a098c130833d048208f411b860302fe0604138817907ea140c29984fd09f612bc25684b1096613fc1548299053a0a4c15682af064e08b418f821b0622083410281fd03e607a417581d705b607140de81b5035a069c164819d0586064c30683c5078e0ee41dd828b051a061415d818d031e0644160819b058e06940d581b30376070c16982d903aa0ba40f382f303e20a7c0fd820304160c3c10c8317063a0aac115845108aa0c942c58235021a049411d8121028a08fc07d81370676160c125834107be105412982b90b3a0ebc203840d0a920a5a306c0010016000c002801107620ecc1ab834706a20d941a5801703060a4415b803d04c6180c138817907ea182c0c5828f057a0afc0c8818d0582066c16381a5035606cc0dd81c305b2075417481e705e607c417c829f03f60bfc150820304160c3c10c8317063a0aac115845108aa0c9411a823b047e0cec1258341049e095415c83950a860f6c306828d0c0e0aec05b818501e20a2c06983e70b091836000800b0006003c008834306aa0f341a48017030600c41318603030209c40bc83f507820edc2c180d3021204dc0a380f1024205140ad80b5020204940aa85d70baa09fc2e485550aa610d41ad858d0b160a8c206845f0b0d182e000800b076206240c38185051a0edc1454609800e004c230846308ca08841148609055e0c94191822b04660c7419782ad09620aca304c0070026118423284b309120acc156832f063a08cc117822a8c0f002400a8003001e0f3427e84fb0b211816003801308c2118c232847b090a12b415682af05660c6c197822904660c8a301c17d02f5) (ReplayFast.packedGroup 6 0x181c14782bd03220b040cd82750c3e103c22283d108460a641548293053a0b1c0d281ab036606ec0e182d903aa0ba40f381f103f6080c105830f043208843048229047e0cec1258341049e097c31082af09120ab418f831d04361874115832b045d187e000800b000e004c1d8846108c6119415b803d04c20cf4120860d05660cc411a8231045a0a3430881a5035606cc0dd81c30396074c30282210c1208a411f833b04960d04127825304aa097412f860f053a0b9c30f829905b2075417481e703e207ec101820b0c420abc24482ad063e086c30a4621800e004c23282b7007a098419e82410c1a0acc1988235064a0c8c115832b0446086c310461f80120054001800f000e004c002801106ae0efc1a3835106ca0d2c2318465056e00f4130833d048218341598331046a14ac277844b05720abc1548395064a0c8c2a1822b06560f6c111861f0436126c14f82f103e218740fd820b0405186e309861b05d20752307c0010016001c009846108fa108430782ac8c3700040058009002a003c003801300220ecc1da846108c6119400b801d03060a4415b803d04c6098419e82410c0609c40bc83f50c1a0acc19882350c0e0a3c0e682d9038a0b4c14c81bd09ca14ac27784e1036a0ae415781ad075e0c940d3861b045609a418e82ad08f60a4c164819d0586064c15f818d0576061414583e70802100c2c2859f01a603c405d46138002002c0048015000e004c1da846108c6119415b803d04c20cf4120860d05660cc411a81e703e207ec101820b0c2613c415783250456088c18e82ad08fa11ec14e82930c46185a309c00b0006003c003801300220efc1e68461002e060c00682630c0609c40bc83f50c0e0aa4309830f0c4e164405b813901e2051406981230b0a0f9c2be847b0c1e0ab2313c0010016002400a8003001e001c009800500220ec41a1835506ae0efc1a3835106ca0d2c230846308ca008c01882b7007a098419e82410c1a0acc19882350a5613bc15c82af072a0c942a1822b07b6088c18e821b062e0ab418882ab08f60834311820503fa07cc17c82f305420a7c22a85d504fe15542a9835b04de153c022806d00a2017429e83a70ac1189600283650696180c0bf8181069a132420382b5071614fa30bc009002a000c00784eb09da14b422585d905720a6415583af062e084c30b46238016004400b8183001a098c301827102f20fd430380e502aa03c40ad80b1028e15f41f385848c2f0004005800300220ecc1ab834906c6005c0108183005e0a44131860304e205e41fa8607051e0834184820503fa07cc0f482f305d60a7c0eb82db038a0b4c0de86170c3606d40d681a7059206741618193057e063415d818505160f9c20084030b0a034c09b80f1028a02cc092857f0b1e10e4136827d0ad60a9a310c009002a000c007800500220d5c1df834706a20d941a5802704ea1874154852d08960ae414c839505b2150c0ea83db05d2187c24d849f053e0aac179831703e6084c0fe820d0409187e002834b05620ddc2b9461d800a0d2c188830f041a0c5c10282ab03fa127c17c82b105420df41bb837b0ae5186e001834906a20d94301817f052e0d3c2a44619802e00c41318603030211542c685d5086a09fc2e446058002002c00480150006003c003801300220ecc1da8357077e118c2328017030600c414882b7007a098c130833d0482180c0c0827102f20fd430682b3066208d4303828f0432084c106820503fa07cc30282a9061e082c10181fb03e2079c309829d05ce0ba40f282f103aa07bc14f81cd05b207e40e28299040206f42778209036a0abc18681ad064a085c18a81a704560aac111845108aa086c30c847b05260b240ce82c303260afc0c682bb030a0a2c1f38585021204dc0a38121028a056c0808125025a05542ea827f0b9210d423c858b085216ba30cc0070026118423282b70c1a0acc156831b0c2a08a419d8323047e0cbc11946138002002c003801307661184231846505220adc01e8261067a090430682b3066208d4118822d0c0e0a3c23e848708420ab4157828b063e061410d82bb0c2a063419d82bf047e064c19782c30466067419186130452079418d81ef042e07e4186820904011816000800b00120054001800f000e004c1d983b508c2118c2328291056e00f4130833d048218341598331046a181c14784eb09da13c422582af05320c9416c822b03aa088c10d860508fa108421382ad0c2a0a2c149833b030a08fc15d832f031a08cc15f8323032608a4161831b033a085c1648211034e082c0d68203036a07ec0de81f1038a079c16d81df03ad18160058007002600441ab8461002e060c00682b704c6180c138817907ea181c14e82e903ce0bcc0f8829f03f6080c1058211042e0c5415584510bb203940aa80f102b602c40a3858507ce15f423d8605055a185419d823e8c23000400583b3076a0a44305818b0c0e0a3c15e81910582066c0d082c7033a0a4c16183cf03260a2c15f8185031a0aea30ac0010016002400a800700260ecc1da846308ca11fc0c18291056e00f4130833d0482180c13881790c16062c30682b3066208d4303828f057a0644160819b04960d04127825304aa097412f860f07ce0f3c2108293053a0b1c0d281ab036606ec0e181cb03a60b9c30a84f1055e177419281310456)) (q (ReplayFast.packedGroup 4 0x11141e8842305320aa4149829d061e0b1c10581a5040606ac0fd81b303e206ec0f381c305d2075416c46038002002c001800f07660ed4148860b0316181c14782bd03220b040cd86030c3e103c1e8842305320a4c14e82c705d206940ea81ab05b206cc0e181ba8c3f0004005800700260ec423282b7007a098419e82410c1a0acc19882350c3e0a3430881a5035606cc0dd81c30396074c3028609047e0cdc19d824b049a093c129825504b60974312860f0c360a72301c0010016001c00983b108ca0adc01e8261067a090430682b3066208d430f81e703e207ec101820b0c060a3430881a5035606cc0dd81c30396074c3028609047e0cec125824f04a6095412d825d0c25180e0058003001e001c0098011077e119400b8183056e00f41318261067a0904301827102f20fd430682b3066208d431083c1078611142c082a9021204dc0a3830f024205140ad8219020204940aa86090c3208fc19b8625067609341254621800e004c230846308ca0adc01e8261067a090430682b3066208d4118822d04460c7c11582ad064a1224157461986ae187c10d831706220aac1068619040a0a7c0fe81f305e5187e000800b0006003c003801307660ed41df846108c611940138291056e00f4130833d0482182c0c5860d05660cc411a8231045a) (q (ReplayFast.packedGroup 2 0x4c1d88465056e00f4130833d048218341598331046a180c1a0833b047e1824305828d0c2206940d581b30376070c0e5860503a5182e000800b0006003c003801307660ed41df846505220adc01e8261067a0904305818b0c1a0acc19882350c0e0a3c15e81910582066c3018341067608fc3048219081e) (ReplayFast.packedGroup 0 0x800b000e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x11000000000001000000001011202000210000081000000040400820291010260 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x11000000000001000000001011202000210000081000000040400820291010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x183bd001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0xa0000000 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xec41d9846307ba0f2c1e484130892005c0c18031051a0a3c14c82630c06060413883f9083205e41fa861d0c2e14a41d786230b0616041f3842d05160a8c0c282bb031a0afc0c981970336067c0d181a9036206e40e082d703a61894157862d0bfa18a405880f101ae164c13f86268c5b00040058003001e001c00983b5077e1184232841308920a6415482b7007a098419e8241019e050c078814501b603ac091862905660cc411a83250456088c10d8311041a081417f81f10c5611f421382ad05260c741638219034a0c3c0d5820b0366080c0dd82fd038607bc16c81e503ba0752315c00b0006003c0038013000a00441ab83dd07960f240c1800d0c060604138841902f20fd430283e107b60a742be82e708ce11ec1788599053e126c2f346298016000c007800700260f2c1e4800d095e12b42be462780160054001800f000e004c1e583c908261124006861f0bfa0a74256857d016203c406a80e30c41189600580150006003c0038013000a00441df846108ca0f741e583c90892005c0c1800d05520adc01e826304c20cf4120860302fe060413883f9083205e41fa860507c213dc2598487090a122430382b3053a15f4156859306620b9c058823503ca03c411881ef01aa036c11682fd0b320c7c101840904161634187845d062e0aaa311c00b002a000c00780070026001400883cd06a20f741e583c90826005c00f818300620034131860302fe060413883f9083205e41fa860507c2034c0848137028e057c0788121028a056c0b880b1017202f406180cf01ee03e407d8101020a04940a8816b0b2609fc30d82a30c3e0a7431084f709f212142cc857d08120f9c2c483d50802166c2d0826b0b451886000800b002a000c00780070026001400883b107660ed41a1835506ae0efc1a4835106ca118423183cb0792104c2248017051a0a3c14c82a9056e061c0c582bd032206540cc803d04c6098419e8241047a08dc301817f03020fe430283db055e17f419384ad096208b414982ad058a0c7c0d1821b03520c440d8820d037208140e082ff05ae07c40e981e705ce0ba40f282f103aa0bdc14f82d90542186416885550b1a016c203840d00da0a5c02185488c3f0054001800f000e004c2098449090e12bc2fe461b8306180c1388179085a186a30ec0090006003c0038013000a00441df83650696118c232847f030600dc301827102f218141ed83e5050a0ddc2b9806500da012c026856f075e15e230dc009002a000c0078007002600140088365069611fc2098449030600cc301817f030209c41a683f9083205e41fa860507ca185427b848f0c2e14a41d786110bfa127425485ed0a0613fc140859d0ade101c025853f00da014a30bc0090006003c0038013000a0efc1b2834b08c61194301817f069a15e4026806d00a2014c035853d0af60e5c1c5853e8c2b000400580150006003c0038013000a00441d883b3076a0d5c1df846108c60f741e583c90826112400b8183051a0a3c14c82a9056e061c0c582bd032206540cc803d04c6098419e8241047a180c0bf818104e20fe420c817907ea18141f0859908ee102423382ad0b1a162414982c5034606a40d881b903820b5c0e981db0c261854157861705620cb4192822b063a0864187820b040607ec0f88619053e0bc4173829d08e211cc25785b70b7214c42fe46198006003c224843d08aa172a30bc0110306180c138817907ea12a42f7461580160054001800f000e004c1e583c9001a13e424384f50b7210a42be46138006003c003801306ae0efc231844905520adc01e8261067a090411e8453093a10c415582b1053e0cb4177823103de08b40fc831f04020c5c104830f061a082c18a8203063a07ec11581f1064a0bc415782e7090e0a72308c0150006003c0038013000a004420984490c0a0f6c27b85e7096217f2307c0010016000c00780070026001400883b107660ed41ab83bf06920d8c23083dd07960f242098449002e060c017828d051e0a6415482b7030e062c15e8191032a066401e826304c20cf4120823d0c0605fc0c0827107f210640bc83f50c0a0f842cc86090bd6102423382ad056216342c48293065a09f421f82c5046215ac0d1822d054e06a418f81b1043606e418881c106120b5c10181d303f6076c17b82ef053e10f422a85ca8c0b00040058009002a000c00780070026001400883b106860d541df834706a20d941a5846108c60f7401180250062180c0bf8181069a0fe420c860500da0144029805500b60174031806b0a7a0e5c1a9853f0a820dc41bb838b06da122c2b885430af601f40568529010a02bc03980ab0c0e164c13f860b04e618342a8826f0a9d18361ab802704ea1582305c00306ae0d1c1b180270c1609d42b0835b0aad182e000800b0006003c003801307620d0c1aa83bf068e0d8c23180230ab21544137854e8c130054001800f000e004c00883dd082611240c18603030209c420c817907ea122425884770bfa166406780f101b5181e00580150006003c003801300220f741e583c90826112400b8183001a098c301818104e210640bc83f501ae03dc0a780f10242056c05880cf0212052c2c083e707da1664233857d090e12bc2fe46058012000c0078007002600141df834706a20d941a5846308ca00fc0268543075a15e2301c17d02f5) (q (ReplayFast.packedGroup 6 0x74c0f482e705d607940f781f9040208241868217063608a419182330472183430d82b10c221824195859905020e2c11d8409066e17ec15a461b8006003c1ab83bf08920aa424f849b05560a7c18b82f1061e07c4105820303f51836000800b0006003c0038013000a00441d8834306aa0efc1a3836306ca0d2c231802303060094301817f04e20d340bc860507b60f9430e82730c1a186c0368045008e15642ad836d04de15342aa8075010a01e403d853d072e14fa30dc00100160014008834306aa0d5c00b803304c6180c0c083f90c0a0f6c02d861b0aaa0a0415082f905e20a7c30c85b30852162a306c003001e001c1ab834906a20d942098183004a0a64301817f030209c40bc860507ca1874139860d083a1324203840d0c1e0b6416882970a92010c03f80a300da0214054805b00ba186c039809b0abe0db4305460f80020014008834306aa0adc30283db0c3a075417082e90536079c1d482f9056a0a8419a835b0676154c12a824a8c1b0004001800f000a00441a1835506ae0d241a883650826005c14c82630c0605fc0c083f90c0a0f6c30e858d0b121864200829f05e60bc417482f903aa0a8416c835b05a2154c14b805b069e01b402185488c5f002c00480150006003c0038013000a00441df83cd06a20d941a5846308ca11fc1ee83cb0792104c00b8183004a009c01b800d04c6180c0bf818104e20d341fc841902f20fd430283e107ca1874139828506ee186c036804d0af214a41d3862f0a7a09d40478583012a034c0848137028e02240788121028a056c29f80b9017a032c06780f9020a04940a884070c3e18442c485a30b32119c2be83e707aa10042d0859b09f217a230ec00100160024001800f000e004c002801107620d0c1aa8357077e118c23283dd002e008c0c180270062098c301818104e20fe420c817907ea18141ed861d04ea160c0698109026e057c0788121028a05c405880c3019e03dc07c80fb02020414092812d02d6164c13f860d06ee186c0368045009a15e41d3853d00f2028404280a900ea02742ae855304de153a30dc00506ca0d2c301817f069a0144029853d072e14fa304c00100160054001800f000e004c002801107620ecc1da8357077e0d241a88365069611841ee83cb0792104c224801703060a3414782990552061c0c582bd032206540cc82630c0605fc0c08271069a0fe420c817907ea18141f0861f0c2217f414e86090b3212b431482ad08120a4c18f858d0b120b1410d8619087e10040d18311053e06a410681b1040a06e40fe81c103e60b5c17981d305d20b9c0ea82f105b207c416881fb052e080c1a783090a7e0a9c029837f00da010c2a4460d8002002c00480150006003c0038013000a0ec41d983b506ae0efc1b2834b08c2118c1e583c90826112400b8033051a0a3c14c82a9056e061c0c582bd032206540cc803d04c6098419e8241047a08dc301817f03020d341fc860d0c2e01740408093013a14a41d7806d010a0254054861f008a012403a808901420a7429e83970a7e0a041b6861b0546183c15785fd064e12b42588629045a0a4c156831f058a086c0d18311035208340d8820503720bfc0e081f105ae074c17382f1053e18642d984290b15183e000800b002a000c00780070026001400883b106860d541df84630c0a0f6c27b84f50c1e153c2a982a08c3b00040058009002a000c0078007002600441d883b3076a0efc230846507ba0f2c1e484130892005c010818300620a34147829905520adc0c3818b057a06440ca8199007a098c130833d0482180c0c0827107f210640bc83f50c3a0db41c0826d0c4614a4317862709ee12cc24384850912181c159829d05260ab42c98331058a09fc11a81a3046206a411681b1063e06e410d81c10622072416b820d03a2074c10282e505ce185405880f101a6160c2c0861307ce189415146158016000c007800500220d5c1ee83cb0792005c0c1800d04c6180c0bf818104e20fe420c817907ea18141f0857d07ce16040698109026e057c0788121028a05c406180cf01f20404092816b0c2a1664151840905fe16340f8861905e20a7a313c0010016000c0078007002600441d883b308c60f741e583c90826005c0c1828d051e0a64131860304e205e41fa82af0c4e188406780f101a6160c2c083e7085a0a2c15181850576063415f8193032e066c0cf862d0346074c0d482d7036207040dc46218002002c00a8003001e001c009800500220ec41d983b508c20f741e583c90826112400b8023030600c4146828f0532061c0c582bd032206540cc82630c06060413883f9083205e41fa860507b6187c2fe829d095a12c43148293055a0f9c16285810346034c084813702be06a40788121028a05c40d880c1018603dc07c8101020a04940b581b90b26070413f862103920b5c15181d103a6185417285e70c2612a42dc826f0b6918be00280110696060c01b860304e205e430283db07ca0a141d385730a7a027c05480a08c4f00441ee8017030600c41318603030209c41fc841902f20fd4058812301e2051406980d7028616042c983e7085a09fc31382a28c470024001800f000e004c0028011077e0d2c2318465030600dc301827102f218141ed83e50af2185c026828500da01942b9461d8002002c00480150006003c00380130022) (ReplayFast.packedGroup 4 0x10640bc83f50c0a0f8431786170a520ebc30684f709f2121c242857d07ce16040698109026e051c0788121028a056c05c80bd01f204940a88599081216241ea84010b36168413585a28c1b00040058003001e001c009800500220ec41d983b506ae0efc230846308ca0f741e583c90826112400b818300620a34147829905520adc01e826304c20cf4120823d046e180c0bf818104e20fe420c817907ea18141f083db055e0c9c116860d019e03c406980d501ae036c07180eb0b0616042c983e704fe0a2c314818505660aec198818d046a0afc19281930456065c111819b033e068c0d481b10372070416b81d30c220ab418e8219061e082c10181fb03e218ac2138293058e06940d581b30376070c16c81d503ba186c17885e7053e166430c84090b1918460058003001e001c00983cb0792003423e847b0af91836000800b002a000c00780070026001400883b107660ed41df846107ba0f2c1e484130892005c0c1803100660a34147829905520adc0c3818b057a06440ca8199007a098c130833d0c0605fc0c0827107f210640bc83f50c0a0f8430f85fd053a140c28284ad096218a414982ad07ce0b1418f85810346086c084813703520c4409081450362083407b80f902020414092812d026a06e41028593038207f413f82d703e6))) (q (ReplayFast.packedGroup 3 0x9d41f3827f0516061415d818d057e064c0cb819b033e068c0d481b10372070416b81d30c3e0a74173860d055e17f419384b1045a0ab418f861b0bce1664204858d0c3211742de460d802a001c00980050022118423283dd002e060c012802700620adc01e826304c20cf4120860302fe060413883f9083205e41fa860507c21874139862f016203cc078812101a6035406b80db01c604542c1859304ea09fc27b84b30912166415982ad08120cc42c682350c32117411885bd045a0c7c30d462f8016002400a8003001e001c009800500220f341a883dd07960f242098017003e060c00682630c0605fc0c0827107f2) (q (ReplayFast.packedGroup 2 0x2c00a8003001e001c009800500220ec41d9846108c60f741e583c90826112400b8183004a009c018828d051e0a6415b803d04c6098419e8241047a08dc301817f030209c41fc841902f20fd430283e107b61874139862f016203cc09180f10242051406980d501ae036c07180eb022a050c2c185810b26) (ReplayFast.packedGroup 1 0x12005400883dd002e060c01382630c0609c40bc83f50c5e02c407880d30b0609d430285290c2e0ddc31146058002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x11000000000001000000001012202000210000081000000040400820291010260 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x11000000000001000000001012202000210000081000000040400820291010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x183bd001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0xa0000000 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xbe40fe8205041a0c4410d860b04821854123828909920d042c682b9082e0fec25b85330a5e16642fb84930bb9183e001800f077e00bc31386210542185c13e860f0c360aa230bc0010016000c00783b107660ed41de860d032207740ea81cd038a06f40da81ad034e181c1478617051a0f2420783d105220a6414982c105b2066c0e182c7037606940d981aa8c0f00040058003001e0ed41de860d03220f2c20883d305220a6414982c105b2066c0e182c7037606940d981aa8c2f00040058003001e0ed41de860d032218740d181a9036206e40e086170532104c14882c10336181c0e982e7053a1084213828b0526061416482bb033a06341618193057d181e000800b076a072c30381c3032606ec15f81b3031a06ac15d81a5030a0b1c14583cf0525185e30b81d305ad183e000800b00120054001800f000e004c1d883b306ae118c26f803d0c2608dc3138621054214b42788447088a112c15c82af051e0a3414c8341064e1874123822d0346090430781a9043606c40dc81c105ae074c30b81e50c320bdc10981fb041a080c102820b03fa084417c82f1053e133422a8625055608a411083148c4f000400580090006003c0038013000a0ecc1da8345077a0d241a88365069611941d2801d0c0605fc0c08393069a016c03a809100da021404a8041008601e403d808b0a7a0e5c29f854707060ffc2a282690a91186600080090006003c1a2835506ae0efc1d283a104320c5c11082ab045211542688457053e0bc40f881fb0c4a0aa41888619041a0a841838621054a02442b38095011918960048015000e004c00283650696118c23284df007a180c0bf834d0a5a13f427882b905660abc1a08323048e08cc197823f066e091415a833f07160e14126853e8c3f002400a8003001e001c00983bf08c2118c26f802f007600f430181810c2608dc1208615048e0a24264824b0682095412c82b90a5e14b429582af05520a6419382d7045a074c0ed861703ca188415082f703f6080c105830f0c3e0c7c156847d08f61374312827d0c3518960058003001e00441e68017030600341318603030209c40bc83f50c4a16441fc83dd0b1a035409280f1028a02c409b857d07ce1602312c00b002a0014008801703060034131860304e205e41fa860507c202dc07a813901e204840a280d501da0444091858f0bf215f429b853507ce0f542cd461f8012000c0078357079a0e8400b82630c06060410d861f062e0c44155820d040a07f417c82f1053e11443118591016e03c406a80e301ca16342ea84350b91188e00880170306098c301818104e205e41fa83f907ba16342c18125028a04da310c00100160024001800f000e004c1d8834306aa0d5c1de83bf08c60e8c1d08023004e15542a9827506b609bc2a7804500da014402e853d0736158230bc00100160b9c30b829d033610840cb828b0326061415f818d0575187e0008009068a0d541ab83a5074200bc13e84d1099e13341558567053e0c5c15282ef061e07bc105830503f11876000800b076a18340c881950332067c162819b0526065c1e7819305160afc0c2818d0575186e0008009002a001c009834506aa118c26f83a5074200f4309823703ca0bdc0fd820304160c3c30c860b0482185412384d1099e092c1a082ab04b20ae42b3852f054a0abc1838327041a08b418882250631182e30982370c1608b4307461986ae086c18b83110556083422a8205053e07f417c82f08c2f000400583b503ba0b9c0ea829d05b2109c0e1829303760b1c0d981ab0349183e003801308c2118c18f860f055a12241574615800a0d941a5803d04c20924301817f069a090419c8247056a092c1c58385049a14fa309c009002a001c009846509be00f41308249048608f419982410566091c2998341057118460048015000e004c23284df007a14ac27d82b905660d0419882470481183e003801308c21194111831f04560ab419284b1046a0cc4159460d8002002c1d883b3031e0634306818505160edc1dc828d051e061c15e818a8c1b000400583b10766062415d818b051a0af41dd828e8c17001c009846308ca08c41938235055e0cc425982b28c1300040058003001e001c00983b3076a0ef4230846308ca0a3c15f8193032e066c0cf81a3035206c40dc81c10c0e074c0ed81e303da07dc304846f08e211d423e8487095e109c15682af05660a4c19882c7046a069419281ab045606cc18e81bb0432070c109860b054e0c2410181fb05ee07940ee81d5039a0b640e28299037a104c0da8291035a0b0c0d382c90339182e00a8003001e0efc305843f08b2110c2e082ab054a13b418a830305520c34104460b80120054001800f06ae0efc1e68363002e098c2e184ed05520c3c105820303f60bdc0f282ef03ba0a7c0ea85af05b2114421882990a561742304c00b002a000c007800700260efc230846308ca003414e857d05ce11ec24284ad03ca0ab415782b305ee0cc40fd823504060c94105822b04220c7418a82190556084c187830905520a9c27584ed08b2176a303c003001e0ef40e582d703860a640dd841303660a440d582c3034a06840ce460580020024001800f000e00141a183bd068e0d441b2834b0746180c0bf8393069a150402a806f00da021401f807900f6150c29e8371072e14fa301c17d02f5) (q (ReplayFast.packedGroup 5 0x40058003001e001400883b107660d5c1de83bf079a0d2400b818304c6180c0bf818104e205e41fa860507c2189c31082a10c2e079417b81fb0406082c307828f0c1a10641fc83dd0792112414682a90c3a0c3c0d181a9036206e40e0861f0c16086c18b83110556083410281fd05f20bc414f84510c46160c204840d01a6042409b814701e204840a2815b016a03dc07c80fd024a04b40aa85930b32162c2eb845b0c3618242d7844d0852161a304c00100260d5400684910b51186e005801306ae005c131860f08de11c42d7460d8002002c00480150006003c003801300220ec41ab83bd08c2118c232801703060034131860304e205e41fa860d0322189c31082a10c2e079417b81fb0406082c10882170c1e0a44160819b033e068c0d481b10372070416b861b09d613b429684fd09e2111415982af051a187c198860b046a0c9411586090c4a08a4110831b04320c541568213055611f423d820d0bb60814072815503fa03c40ad82f90162051c178857d053e0f9c22885848c130004005800700260ed41ab84610076180c0c086270c420a8430b81e505ee07ec101820b04220a2426486090426083410281fd05f2079c17881df053e075c16d81c5037a06d40d681a70c320aac18a831d055a11f423d829d05260ba416381d5034a0b640d581c3037606ca30cc0010016001c0098011076a118400b818304c6180c0bf818104e205e41fa86270c420a8430b81e505ee07ec101820b0422085c30785db08a204fc0aa8165028a056c0b88125026a051c0b3858d0b0a105c25b83e7083617dc14584d509b2061415682bb0636063411482bf0646064c19582c3056206741cd82c90b4a0a4c14d842705be0ba414e46098016001c009846108fe005c01c800d04c6180c0c0860f04320c5c18e82ab055a176c23e847b09ba039409f80f1028a02c40668125026a15f42c785f9080210dc14385f28c37000400580090006003c00883b106ae0efc1e683490742005c0c1802b005a098c301818104e205e41fa86270c420a8430b81e505ee07ec101820b0c1e0aa4187861b051a164430f80b701ea04e430580f10242051410d831701a6035407080e301ca042c08b811902460c44155820d040a07f417c82f1053e11442c285d70baa0f9c2e4828b04f210d40c2858d0b160aec206818d0b0e09ec26386088c3700040058009002a003c0038013000a00441da847f09be005c0c1803b007a098c301817f030209c40bc83f50c0a0f8431386210542183c1e083c307a2108c2c08293053a034c0848137058e03c40908145034a032407c8125026a06ac0d981bb03860b640ea82e903ce) (ReplayFast.packedGroup 3 0xab418882ab08ee083410281fd05f20bc414f84510512132426e84d50bee047c09a8121028a03ec080813f0b3a175421a85c88c0b181430682988c0b00040058009002a000c00780070026001400883bf0696118c23f84df0746005c0c18027006600ec01e82630c060604138817907ea18141f286130c4e1884150860f078a0f1c1fb844707a61094303858b05520a740ea80d5021a04940b082e901e204840a2817103ce032407d813702da0be40fe8205041a0c4410d82230c1608ac1208615048e0a24264824b0682097c15c85330a5e1774157847709ba0c942ce85f7065a105414084db0b060ac413a85728c1b))) (q (ReplayFast.packedGroup 2 0xaa41a0830f048e08641108229064608cc197823f066e091419f824d0c1e0ad41c583850a7d183e00480150006003c003801300220d5c1df846108c60e8401d86030302189c31082a10c2e079417b81fb0406082c307860509c613bc225841309c2184415782a9046a0c3c19282190456088c18e821b062e) (q (ReplayFast.packedGroup 1 0xc0078007002600141df83650696118c23284df007a180c0bf834d0c4e1884150861703ca0bdc0fd82030416181429584fb09de112c15c82b3055e) (ReplayFast.packedGroup 0 0x9002a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x11000000000001000000001010202000220000081000000040400820281010260 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x11000000000001000000001010202000220000081000000040400820281010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0xf34230846308ca147428c85170a2a005c0c1802705320aa415782b3007a098c130824904860ccc11b8327045a180c138817907ea1824146846f08e211cc23e8421084a0ab4145828f063e0614303821b05760694188818d0356083415f81b3040a064c0dd81fd032e070c0f9819b05b207540ee81e503de185c14885910c2602dc17980f1053e034c2c182750c1e126c18e8611064a08aa30bc00100120054001800f000e004c002801106aa0d5c1df83cd06c6118c23285390a3a146428b80170306009c01882a9055e0acc131860304e205e41fa860507b6183413f85090c160aac18e831704560c3c192820b046a080c19881fb05fa09040f882f7048e0bc4150824b053e09542aa855304ea0d6c2c182a301a604dc21680f1028a030c063812d0b6e16bc22085d28c2b002c00480150006003c0038013000a004423f851d0a32005c0c1800d04c6180c0c082710a0e05e41fa860507c2183428d86090c2a0f2c30b857d07ce1604069810901e2048406480f90bba11dc2cc4617801200540038013000a004423f851d0a32060c301818104e2141c0bc83f50c0a0f84306851b01620574078817101b605a42cc84770bb91856000800b00120054001800f000e004c002801107620d5c1de83bf08c6119423f851d0a32145c00b818300620aa415782b3007a098c130824904860ccc11b8327045a0894301818104e2141c0bc83f50c0a0f84306851b04fe182414682910c2a0a2c0c282bb031a063c0c882c10336184c30b83c5078e186407880c90bba11dc2cc80f9029604840ad8109021a054c2c1858b08ba0aac2e38319087a0c4414f820d05e608140fe81f28c3300540028011002e060c131860302fe0604138850702f20fd430283e10c1a146c06a80db0b1210242cc46178016002400a8003001e0f3428b8515001a18242c8857d0272051409146158002002c00480150006003c00883cd0a2e145400b818304c6180c138817907ea18241f383b90b02164406980f1016d1826000800b00120054007800700260014008847f0a3a146400b818304c6180c0c082710a0e05e41fa860507c2183428d83c307a2108c2c080d3021203c409080c901f2177423b85988c1700040058009002a000c00783b1076a0efc28b851505320aa430683c90a120a341558187062a062c18682bd04120644100819503f206640f781e503ba075416c81c3037606cc0d581a50c0e0a7417381d305ae07040dc81b10352068c0cf82c503360a4c0cb83cf03260a2c15f8185031a0aea303c00100160ed4210842705160a4c0c282c70576066c0c6819703260afa306c0010016002400a8003001e00441d883b3076a145400b8183004e0a64131860304e205e41fa860d0b06160413a83e707860a2c1468185057606340c781910c0e0f2c305828f029e0afc0ad81930296065c304819b0c2a067c0d181a9036206e40e082d703a6183c0ee82e703aa0a7416c842703860a4c0dd82c7036606ac0d2460f80120054001800f077e145c15481e50c1e07bc18681f904120802303c00b00120054001800f077a0efc1e685170a2a005c15482630c0605fc0c082910582066c30981e703e207ec101820b061e086430a86070c1212dc25e80db01f203c409080b7021a16441e385888c2b002400a80070026004423084630a320abc287850d0c220ab4192822b0639184e000800b001200541d983b50a2a0a640ef81d705b607140de81b5035a069c309819d0586064c15f828f07a61094149829d058e0ba40d281d503560b640d981c30375184e000800b001200541da85150532068416481a5052606ac21381b3053a06ec17481c303aa0b62308c009002a001c009800500220d2c232851d03060acc01e82610492090c199860304e205e430283db07ca08d41968331056209041bb82470ae6097c125460f80120054001800f06ae0efc28b82a904320c5418782ab04161144101829f03f607c4178460d8002002c00480150006003c003801300220f3423f851d0a32145c28a80d3021203c409080b7019203dc07c86090a1a182c30685dd07a20f4c2c8460d8002002c00480150006003c1e685170a2a108c21285908c17000c0078011077a180c0c0850707f2164a304c0050022060c301817f030209c4283817907ea18141f085990972181a302c0010016000c00780070026001400883b3076a0d141de8349068e0d441b2834b08c2118c232801d0062180c0bf8181069a1814036805100a6015402b805b00ba018c29e839706a614fc2a0837107060ddc1b6848b0ae2150c03e8097015a021405480af00e201cc05180ab0c1209fc30384b50976151c2a282690a911826000835506ae0094013860904e6182c2a882750ac1182e000800b0006003c003801307620efc231802304de153a304c00306ae0d1c1b180270c1209d42b0835b0aad1826000800b0006003c003801307620d541df834706c6118c01185590aa209bc2a746078002002c00480150006003c003801300220ef41e6847f0a3a146428b8515002e060c131860302fe0604138850702f20fd42ff80ef020e05640b780f10242056c0b880b7019204240a581630b020fb41e1859908ee119c1fd85dd0b2610942c846058012000c0078007002600141df834706a20d941a5846308ca00fc0268543075a15e2301c17d02f5) (q (ReplayFast.packedGroup 2 0x604138850702f20fd430283e10c1a147c28d86090c0e1854233846d08f60f4c2cc82ad051e036c07c813d01e204840a280b70212046c08e81290b22160c2c083f90c1609d424a859d063a132411583250c220a142f8849b05021782303c0010016002400a8003001e001c009801107620ecc1ab83bd077e) (ReplayFast.packedGroup 1 0x10016002400a8003001e001c009800500220ecc1e6846108c611fc28c85170a2a005c0c18027006600dc15782630c06)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x12000000000001000000001010202100210000081000000040400820281011260 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x12000000000001000000001010202100210000081000000040400820281011260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x686)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x2220 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0xa6415482af056600f4130824904860ccc11b8327045a089410e8313041e081c0ff81f503d6184c30383d3084a0ee4149829d05160bb40c282bb031a063c0c882c103360b1c0d281ab036606ec304829703d20b4c0f982db03fa0b8c102829b041a0c4410d822304560c9411a833104820ce412382b506820ea415c46078002002c00480150006003c0038013000a00441d883b3077a0efc1e6846107820f7420a848d0a2e1454018800d051a0a4415481870316184c2c8828f016e04e415e80f1028a064406980d501be038c07380e901de048c09882c10bfe066c13f860703ce07c40fd820304160c3c10c86150c0a0ab423e847b053a182c2be46058002002400a8003001e001c009800500220d541ab83bf08c611941f8851d0a32145c00b818305520abc159803d04c609841248243066608dc193822d0c0609c40bc860507b60c7c18e821b062e08ac18882ab064a083411a8205066207f417f824103e60be412382f30542092c14f825508a2154c2aa858506b610b4151460b8002002c00480150006003c0038013000a00441da83bf08c6119423f83dd07e2147428c85170a2a005c0c1802705320aa415782b3007a098c130824904860ccc11b8327045a0894301818104e205e41f383cf0b0a0a4c2ee8275058e06940d581b30376182c30682ab0b8e0c6421a83110b1a08342068205052e07f416981f305b607a417581d68c1b000400480150006003c0038013000a00441aa8357077e1184231846508fe0f7c246851d0a32145c28a80170066003414c82a9055e0acc01e826304c209241218333046e0c9c1168225043a0c4c107820703fe07d430181810c26142c24f8451053e169c17a85df05d60a040eb85e305b61324169858f08020a5a305c00100120054001800f000e004c002801106aa0d5c1df836506961184231846507be123428e85190a2e0074019800d05520abc159803d04c209241218333046e0c9c1168225043a0c4c107820703fe180c0bf834d0c0a0f6c3098269069e182c2858451053e169c17985df05f60a04150853f0aaa01ec04280748c17002400a8003001e001c0098011077e0d241a8836508c611941ee851d0a32145c00b82a9055e0acc01e826304c209241218333046e0c9c11682250c06060415585c706320c5c21a83110446162c184822b086e0c94153823506fe0cc42a4824104a6092c123461580120054001800f06ae0efc28b82a90c2a182c14f831105e608340f9820503f9181e000800b00120054001800f00220ec41da83bd07820f7428a828d05220a640ef81d705b607140de81b5035a069c303819d0586064c15f818d0576061414583cf08420a4c14e82c705d206940ea81ab05b206cc0e181ba8c17002c0048015001e001c009800500221184231846507820fc428e8519002e060c00682af056600f413182610492090c1998237064e08b4112860304e205e410d8319063e0aac156845d08fa11ec2c283e70af91856004801500220f7428b843d08aa171a309c0010016002400a8003001e001c009801107620ecc1de83bf079a1184231846508fe0f041ee851d0a32145c28a8017051a0a4414c82a9055e0acc01e826304c209241218333046e0c9c116860302fe060425b84bd0a220ab418f821b0622083410281fd03e6184c2c8828f016e04e4078814501aa04c42c6861503be075c16d81c5037a06d40d681a70c0e06741618193057e063415d818505160f3c21085dc8c2b002400a8003001e0d5c1df85170552079c17981f1053e07ec22a82030556082c18b830e8c2700040058009002a003c003801308fe147428c801704c60f1c1e984250b12177406a80f10191181e000800b001200541da85150532068416481a5052606ac21381b3053a06ec17481c303aa0b62304c0010016000c007801107620ef41e083dd051a0a441dc86090516066c0c282c1057606440c7818c8c0b000400480150006003c0038013000a00441a28355077a0efc1a3835106ca0d2c230846308ca1054246851d0a32145c015803105520abc159860302fe0d34302806d00a2014c02b805f00c2019c29e839706a614fc1b8838307160db42a1807d012e093c04280a9049601c403b80a3014a091c1208331046a0c94115822304360c44106820503fa07cc0f486110c0e184c2ff827f0c2a151c2ba82790c16183430785648c2b0004005800700260ecc1da84650c0605fc0c083ff0a89184e000800b000e004c00283b3076a0d14232860302fe06041a684b5097615142a3461180060d241a88365003a09a42a4460f86ae00bc13e856c8c1b00040058003001e001c00983b3077e119401482770ac5182e001834906c600b413d856906c215aa304c0010016002400a800f000a00441da83df082a145400b829904c6180c0c083c5078e0fdc1e9842505260a7416382eb034a075c0d582db036606ec1698297081a16742c480fb02420432303c0010016002400a8003001e00441d883b5077a0f341e083dd0a2e145400b828d05220a641318603030203bc08380f1024202dc0868591078a0f1c1e9842507721624149829d051610341758185052e075c15d82db031a0b4c0c781bb032206cc16081ab0336069416346058012000c0078007002600141df834706a20d941a5846308ca00fc0268543075a15e2301c17d02f5) (q (ReplayFast.packedGroup 4 0x11941e083dd0a3a146428b8515002e0a34148829905520abc15982630c0605fc0c0834d0c0e0f141e383d3084a0ee4149829d0516061415d818d031e0644160819b058e06940d581b30376070c16c81d505d2079c0f881fb0406082c1878219044208a41918233065e184c2c4841d0992101c20686090c0a091c19b82b507160e4429f861100a601b402146138002002c00480150006003c0038013000a00441d883b506ae0ef41df846308ca0f041ee83f107be1054246851d0a32145c28a801703060a34148829905520abc15982630c0605fc0c0827102f2184c30383c507ee0f4c21283b905260a741458185057606340c781910582066c16381a5035606cc0dd81c305b2075417481e703e207ec101820b061e08641108229064608cc197810d024a04840a280fb026e05042ce841d0992101c20686090c2a0cc411a832b064a08ac111821b062e0c44155820d040a07f40f981e905e60bac14f82e108a20a6c2c284950c0a091c19b82b5073217bc158460580120054001834906a20d9429c803d04960d0412982b9075e152230ac00506ca0d2c01e82610492180c0bf834d04820ce412382b504960e2c126853e8c1300040058009002a000c0078007002600441d883b5077a0efc231846507820f7429c851d0a32145c28a828d0522) (ReplayFast.packedGroup 1 0x2002c00480150006003c0038013000a00441d883b5077a0efc1b2834b08c6)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x12000000000001000000001010202200210000081000000040400820281011260 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x12000000000001000000001010202200210000081000000040400820281011260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x686)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x2220 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
set_option maxRecDepth 65536 in
private def pr_13 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x485130029)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_13 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_13).2 = 0x2000000000000000000000000000000020000000000000000000000000000000 := by rfl
theorem last_13 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_13 ok_13
set_option maxRecDepth 65536 in
private def pr_14 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0xa4c0c280d3021204dc0a381730c0a06240788121028a056c0bb84f70916062c05a80b7017e030c06280c7019203340678101020a049c097813302aa05d415785970502124c156860d07f210d41e28291051e0af40c882c103360b1c0d281ab036606ec0e186190c2e179c25384d70942184c120823d046e0c9c116831f0c2a0a6416c81d50c1e163c2c3827b0c2213b427e84e90bba11c42e182870be91846000800b0006003c1df83cd00620aa42c88423053a0ba40f381f103f6080c105830f062e0aac2ea827f0b91183e017827d0876183a30ac0010016002400a8003001e001c00983b1077e0d241a884650c0605fc27d840f08960acc14682a906620aec11a818d064a0afc1158193063a0b0c10c819d061e0b2410581a7040606b40fd81b503e206f40f381c503be07340eb81d5039e077416a81e505e20a5c0f7829f03f208041828209054a0c3410b831b04520c8c119832f066e0ad41c7838707220e242bb854900d201b402146138012005401e8261048e0cf41a082b709be0ae2307c00b001200540078007002611fc01680390c1e116413d86130c2a13b427e84e90bba11c42e082870be91856000800b002a000c007800700260f341b1847f004216442fe85d10846141428085c104da16aa309c00b0006003c1e6802504e6184c2c8842b0b76113c2dc460f8c2a183a30bc009002a145430b460f80120054001800f079a0d8c018860f0c22145422585e70b9e135c25085c50bb209fc2e446198002002c0048015000e004c23f85330c0e108c2ee4615804a09cc30a46178002002c00480150006003c0038013079a11fc28e85170bba108c2c846158002002c001800f000e004c1e6847f0042184c2c8842b084616e4240826d0b59184e00a800f09da139c2dd461180120054007860f0c2213ac27685170bb2179c26b84a10b891846000800b00120054001800f000e004c1e6836308fe00c42c885cf0846177428e85e709ae12842e285d904fe1722307c007002611fc0138275094e120c2de84d10bc918360058003001e0f341a483d70c060604205860b0b1a162421f83c70b0d182e00883d707e6060c301818104e2102c1fe8179024a05340a2815b026e05242c083e90b29182600480150006003c0098011077a0f341b180310c06060420583fd082611242c9851b04fe11742e585cd097e167426284ff0bfa14a4300460780120054001800f079a14b429585908c0b002c001800f00220f341a483d707e6060c301817f030209c420583fd02f2034c084813701e204840a280b501f204940938595080a0fac1f78599082e16342c4843f078e161a301c17d02f5) (ReplayFast.packedGroup 4 0x7940ee82e703aa0a740e68427038a0a4c0de82c9036a06b40d346198c1a186414c460d802a004c00883d707e6060c301818104e2102c1fe81790c1618142ca80d9021e049c0788121028a02d406380cf01a203dc07c80fb020204dc2c1858107ce10b41f6841b092a10641fc85990b1a162430684f7087e182230cc00b00120054001800f000e004c0028011077a0f341a3836308c611941eb83f30306009c301818104e2102c1fe81790c0a165406c812701e2051405b81370b06160413a842d07860a4430385910586145c27e84f1033a184c15982af0342090419881a5046a06ac19281b3045606ec18e81c304320b6410981d5041a186410281e703fa07c40f982f903f60bfc17982a104060a8c105836f0422085c18a831b055608a424f845106460a7c1958369056215641b9837b06f2011c2b9806d00c9185e005800f000e004c00883d707e6060c0068603030209c420583fd02f218142ca80d9024e03c40a280b1026e16041f383c308fa11ec2be46198002002c1da81df05d2075c14e82db084e071414981bd059206d40d681a68c0b00040058009002a000c00780070026001400883b3076a0ef41e6834908c2118c23f83d707e600640c1802d006600e4301818104e2102c1fe81790c1610141f5849704ca0fa4234828b0b02)) (q (ReplayFast.packedGroup 2 0x43c09380f10242051405b80f9020a04dc2c1858107ce0fb41e1828b051a061415d818d0c1a0a4414786170c0e0afc1568193058606740d081a5035606cc0dd81c30396074c30c84e30a2a13ec277844b0b32184c15982af0552122c12083310bce08d424f8325055608ac18e8315061a082410081f903de) (q (ReplayFast.packedGroup 1 0x1622302c0010016002400a8003001e001c009800500220ec41d983b5077a0efc230846308ca0f5c1f981830c060604138840b07fa05e4302859501b2) (ReplayFast.packedGroup 0 0xb001e0f5c30181810816182c30283c5078e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_14 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_14).2 = 0x10000000000001000000002010202100000000081000000040400810281010060 := by rfl
theorem last_14 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000000001000000002010202100000000081000000040400810281010060 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_14 ok_14
set_option maxRecDepth 65536 in
private def pr_15 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x686)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_15 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_15).2 = 0x2220 := by rfl
theorem last_15 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_15 ok_15
set_option maxRecDepth 65536 in
private def pr_16 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x6d40d681a7059206741618193057e063415d818505160f9c1f585850b2a04dc0a281268c2b000c0078005077a0f5c01e831d06360864114830f0646082c1198203065e07ec11f82f7048a0a841bd861104aa097c30982b706760d0415c83a70a7a023c04a80870a760dd41bc85728c2700040048003001e0d541de83d707420e6c2aa853d06ea023c29d8095010d1846004801504960cfc19d82b909be0ada305c02704ea1144229860a8c1300040058003001e00441d883bd07820f74146829103ba0b9c0ea829d039a10840e2828b037a06140da82bb035a06340d382bf0592064c0ce82c28c17000c002834706c6079417881ef05ee0a7c17e82a106f20a8c1bd83690ae61564032806d008d1836000800b00120054001800f000e004c0028011076a0efc231847f07ae0f8c1f883df0306009c01a8603030209c420581790c1a0f9c1f583cf08421654149829d01b2049c16380f1028a069405b80b90192032c09b813f028206ac2c281b304ea06ec0e181cb03a60b9c0f281ef03f20804104860b09ca145429584ef0896166c30782af05520a0c120830d066208d4192822b04461824191822904420c54155849f08a617a2304c009002a000c1a3836304660cac19782b1047e127c255849b048a0aac18b830f0416080c0fd82fd03e20a8c178829f06d2156412b824b067e0cec15c84df056d182e0058009002a000c00780070026001400883cd068e0d8c23183c107ba0fc424680350532164416c84eb09da145c29684f103aa183c15782e90482079c19881f1046a07ec19282030456082c1118211042e087c11383210c16088411483230c1208cc195832f056208fc24f85f10956126c12282ab05060c5c109820d040a07f417f81f305460bcc14f83690ab2095c125833f06760ae426f82b68c1700040018355068e0d8c0178219062a084c155820d0612176c24f845108a6081413e84d108b20ac40fe82ff054e0ca40f982a3065e0bcc1b5836f066e0a7c2ac82b5008e0e3403680590a951836000800b00120054001800f000e004c002801107620ef41e6846108c60f5c1e083dd07e20f7c14682910c060604205828b030a0aec0c682bf03260b0c0ce81a1034a06ac0d981bb0386072c0e9860d08d211ec24284270b2a0ab4157829d01b2049c17380f1028a079405b8137027e05040f781f90402082430582990b220b6427584ed0a2e14b40ea860f05d209040f3833103e208d40fd8325040608ac105831d04220c5410b82ab06361764114842f0c220c8a305c009002a000c007800500220efc1eb83f1091a060c301827102f21454295844b0c1e0aa4120830d0662085c11a831b064a08a41158323063a0cac18a82b10556127c2c284950bdd1836000800b00120054001800f000e004c0028011076a0efc230846307ae0fc41ef81830c060604138840b02f20a4c16481a7035a06d40de81c5039a07540ee81e503de07e410082090c1a145429584ef08960abc154830d042e183c1208331046a182c19285970b2a08ac24b83e90c260ab423e84a3053a0ac4174832b03ce0c8c0f8822903f608841018219061e082a309c00500220f5c1f8848d06360c74114831506460aac19582b1093e16142f7815f02e205aa307c009002a00f41308247067a0d0415b84df0571182e11a860b064a08aa306c00b002a000c00780070026001400883cd08c2118c1e083dd07e212340c1800d0c0609c40bc829905b6075c0ef81e703e207ec101820b0422085c30680d9024e03c40a280b1016e04fc0a0857d0b2211f4243860f09d613b415682af085e12542f785d905620aac1968315064a08ac18e460d8016002400a8003001e001400883cd07ae0f041ee83f107be060c006803d0c060604138840b02f2165c2ca83e90c1e0a742be860d05d6048c0ae84df03d205140b881f3027205a40fe8591040a14b4278820d0572084c1a08219048e0884120822906621822307c009002a003c003801308c2118c01e826108fa121c15682af06360c9c114822d06460c7c30784eb09da145c296861106620904123833d06820adc26f82b88c23001400883d707e208d41958325056208ac18e83150556127c2c285d9028e056c0aa460f8016000c007800500220efc1e683d707820f741f882a90b220c3c05b8219062e03c418e82ab01a608ac2c28325093e0cb415846078016003c0038013000a00441eb83c107e20f7c0c1800d0c060604138840b02f212bc2568607016e04e4078814501b2048c2ca83eb0af91836005800f000a00441eb83c107e20f7c00686030302102c2be860d0162165c07880d88c1b002c00480150006003c003801300220f3423283c107ba003401e8261053a15f4175812302ba07a40a2817103e604e40b481fd0c0e164410282b30a2e13c410682b704260cf410c824104420cc430482288c17002c007800700260014008846107ae0f041f8848d03060034301827102f2036409380f1028a02c409b81410afa11f4156831b063a08a418a832305560cac158849f0b0a12542f746058016003c1eb86030302102c1e283c70c0a162407d812102191826003801308c611fc15785dd0646128c19582b08c0f002c00480150006003c00883cd07820f7427e84fb0b211816005800f000a00441ef84150c06060420583c507ee1672301c17d02f5) (q (ReplayFast.packedGroup 6 0x5140ad82bb019204dc0a4818d0b2e16540c784c307d2064415685dd0b0a0b0428c852f04ea066c30782c70482069419881ab046a06cc11881bb045a070c18f82d90436075418882e9041a079c10281f103fa0bfc0fd81f304060bcc105830f04320c5c18e82ab04561144229822f053e0a8c119836906de0cbc2ac823f04ae184412246078002002c00480150006003c0038013000a00441d883b3077a0f34230846308ca0f5c1e083dd07e20f7c0138037051a0a440c3818b007a098412482430c060604205828f0c0e0af4159819106660b0411b819b0c1a0a141be83730c3607940f781f904020824310846908f6121421383cf0b2a0ab4157829d05160364093818501e2051415d80b7027e063415f8193058606740d081a5035606cc0dd81c30c12085c30a82990b220b6427584ed0a2e14b430c81d50c1e09d4174824103ce0cc40f8823503f60c94101822b063a187230ac009002a14ac30a46218002002c001800f00220ec41da83bd077e0f041ee828d05220a4c16381a5035606cc0dd81c30c420a2c0c282bb031a0afc0c982c3033a0b240d381ad036a06f40e2860b04220c3410582a90406112c0fd829903e20b6c0f381df03ad182e0058009002a000c0078007002600441e6846108c60f041ee82170c16185c23e8487055a0abc30980f1016e187c30c85910a56185230cc009002a003c27584ed0a2e14b42ec860f0556090418a8331063a08d4192822a8c3f001400883d707e20f7c0c18603030209c42058179027e05540a2815b024e051c2ca83e90b09184e002801107ae0fc41ef81830c060604138840b02f2034c06c858507d2165230ac009002a000c00783bf0a2a112c30782a904821854198822b046a0c92305c009002a000c007800700260efc2308463004e09d4305847d090e0ab4157831b064e08a41168323063e08cc10d832f047e0914309861f0a2a112c30782a904821854198822b046a0c9230fc009002a003c14c82db03ae077c0f381f103f6080c105861f09d613b428b86110c1e093c12f82410c320cc40938235028a0c9409f822b063a187230fc00b0006003c0028011077e0f341a3836307ae0f041ee83f107be00cc301818108160aa42c88311061e02dc106831701e2081415580d903fa0bfc22884530b2e07cc17c82a305020bcc150829f06f60da42b9855900ca01b402346138016002400a8003001e001c009800500220efc1e6846308ca0f5c1e083dd07e20f7c01986030302102c294852d0a560aa414c859106220b6c05b820d03ae03c410281df01b207f40f3859705f20a04150837b0ae60194041806d010a013403a86130af1182e0058009002a000c0078007002600441e6846307820f74006829d0afa02c4091815d01e205140b880df01ca039c076813902d2182c157861f0a5a14ac2c846218002002c00480150006003c0038013000a00441e6846307ae0f041ee83f107be060c0138603030209c4205817907d610842ca829d0c2e03640878127029209d40788121028a056c05b80c901fa040c09f81570c12182c157861f0a5a14ac2c8460b8016002400a8003001e00441e683c107ba13c427785908c3f002c00480150006003c00883bf079a0f041ee861f05521644272851509de183c1208331046a0c9411582230c15187e0008009002a000c007800700260014008835508c211fc1ef848d001a180c0c0840b09d613b428b84f10896183c2ee829905b2075417481e703e207ec101861d044208a41918233065e08fc19b861f056a134c26e85f70bbe133426785a68c3f00f41cf83ab056e0ae41a0833a8c3b000c002834706c6086418a821305560834184845108a6176c102845903fa0bfc15381f305f20a8c17982a106d60a7c1bd855906f2011c2b9806d00c91826001800f077e0844186820b0552080c22581fb053207c416c81e705d2075230dc0010016000c007801107620ed41de83c107ba0a3414881dd03aa07340e281bd036a06b40d3861b033a0b0c0c982bf031a0aec0c2828b079e0a4c1638609034a074c0d581cb0366070c0dd461b8002002c1da81a10592069414981ab084e06cc14e81bb05ce070c0e981ca8c1700040058003001e001c009801107620ef423083c107ba0a3414882170c1611ec21383cf055a0a741458615030a079415d82e7031a074c15f81cb0326070c16181bb033a06cc0d081ab0349182e000800b001e001c009800500220ed4230847f07820f8c1f88183004e0034301827102f20a4c16381a5035606cc0dd81c30396074c30481e50c2a0ab423e829d0c160884114832304660cbc11f82450c22093c12f861704ea10bc30c80d901e202c405c80cb0afa0fac2cd85e908a610c41558317061e082c10181fb03e20bdc17882a1053e0dec1bc85728c33000c0028011068e0d441eb83f107be006401986030302102c2cb8595050209942b983db0a85185e005800f000a00441eb83c107e20f7c0c1800d0c060604138840b02f2185c2ca83eb07d215f42c280b101e2034a30bc00b001e001400883d707820fc40c1800d0c0609c40bc80d9024e03c40a280b1026e15f41f385848c1700040058003001e001400883b1077a0f5c1e083dd07e20f7c0c1828d0522180c0c08271081605e410c8315061e0aac105820303f607c40f3860b05d207540e681c5037a) (ReplayFast.packedGroup 2 0x800b00120054001800f000e004c002801107620ed41de83bf068e0d8c230846508fe0f5c1e083dd07e20f7c0c18027051a0a44301818104e2102c0bc8607078a0f1c208844707a610941dc86050b120a641548293053a0a2c28180d5024a05340c282b301e2)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_16 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_16).2 = 0x10000000000001000000002010202200200000081000000040400810281011260 := by rfl
theorem last_16 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000000001000000002010202200200000081000000040400810281011260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_16 ok_16
set_option maxRecDepth 65536 in
private def pr_17 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x686)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_17 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_17).2 = 0x2220 := by rfl
theorem last_17 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_17 ok_17
set_option maxRecDepth 65536 in
private def pr_18 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1b04cd)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_18 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_18).2 = 0x2000000000000000000000000000000020000000000 := by rfl
theorem last_18 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_18 ok_18
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have b64 : plus l z d 64 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j16.mpr trivial)
  have b128 : plus l z d 128 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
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
      exact peel_all [41,169] _ (Reuse27.last_18 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b20,b84]) rfl
    ·
      have b20 : plus l z d 20 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 19 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_20) (eq.mp a))
      by_cases h_70 : (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1)
      ·
        have b70 : plus l z d 70 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 70 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 5 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_70)
        by_cases h_6 : (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1)
        ·
          have b6 : plus l z d 6 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 5 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_6)
          exact peel_all [5,9,13] _ (Reuse27.last_17 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b2,b4,b6]) rfl
        ·
          have b6 : plus l z d 6 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 5 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_6) (eq.mp a))
          exact peel_all [5,6,9,12,16,24,31,33,40,47,58,66,96,103,129,141,145,153,160,169,204,256] _ (Reuse27.last_16 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b6,b8,b12,b15,b16,b20,b23,b29,b33,b48,b51,b64,b70,b72,b76,b80,b84,b102,b128]) rfl
      ·
        have b70 : plus l z d 70 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 70 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 5 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_70) (eq.mp a))
        by_cases h_6 : (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1)
        ·
          have b6 : plus l z d 6 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 5 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_6)
          exact peel_all [5,9,13] _ (Reuse27.last_15 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b2,b4,b6]) rfl
        ·
          have b6 : plus l z d 6 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 5 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_6) (eq.mp a))
          exact peel_all [5,6,16,24,31,33,40,47,58,66,96,103,140,145,153,160,169,204,256] _ (Reuse27.last_14 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b8,b12,b15,b16,b20,b23,b29,b33,b48,b51,b70,b72,b76,b80,b84,b102,b128]) rfl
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
      by_cases h_126 : (∃ i,(z i).2.val=61 ∧ (z i).1≠(z 0).1)
      ·
        have b126 : plus l z d 126 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 126 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 61 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_126)
        by_cases h_62 : (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1)
        ·
          have b62 : plus l z d 62 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 61 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_62)
          exact peel_all [125,253] _ (Reuse27.last_13 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b62,b126]) rfl
        ·
          have b62 : plus l z d 62 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 61 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_62) (eq.mp a))
          by_cases h_70 : (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1)
          ·
            have b70 : plus l z d 70 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 70 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 5 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_70)
            by_cases h_6 : (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1)
            ·
              have b6 : plus l z d 6 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 5 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_6)
              exact peel_all [5,9,13] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b2,b4,b6]) rfl
            ·
              have b6 : plus l z d 6 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 5 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_6) (eq.mp a))
              exact peel_all [5,6,9,12,16,24,31,33,41,47,58,66,96,103,124,129,141,145,153,160,168,204,253,256] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b6,b8,b12,b15,b16,b20,b23,b29,b33,b48,b51,b62,b64,b70,b72,b76,b80,b84,b102,b126,b128]) rfl
          ·
            have b70 : plus l z d 70 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 70 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 5 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_70) (eq.mp a))
            by_cases h_6 : (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1)
            ·
              have b6 : plus l z d 6 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 5 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_6)
              exact peel_all [5,9,13] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b2,b4,b6]) rfl
            ·
              have b6 : plus l z d 6 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 5 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_6) (eq.mp a))
              exact peel_all [5,6,9,12,16,24,31,33,41,47,58,66,96,103,124,129,140,145,153,160,168,204,253,256] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b6,b8,b12,b15,b16,b20,b23,b29,b33,b48,b51,b62,b64,b70,b72,b76,b80,b84,b102,b126,b128]) rfl
      ·
        have b126 : plus l z d 126 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 126 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 61 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_126) (eq.mp a))
        by_cases h_62 : (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1)
        ·
          have b62 : plus l z d 62 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 61 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_62)
          exact peel_all [5,6,9,16,24,31,33,41,47,58,66,96,103,125,129,145,153,160,168,204,252,256] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b16,b20,b23,b29,b33,b48,b51,b62,b64,b72,b76,b80,b84,b102,b126,b128]) rfl
        ·
          have b62 : plus l z d 62 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 61 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_62) (eq.mp a))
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
              exact peel_all [5,6,9,16,24,28,31,33,41,47,58,66,96,103,124,129,145,153,157,160,168,204,252,256] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b14,b15,b16,b20,b23,b29,b33,b48,b51,b62,b64,b72,b76,b78,b80,b84,b102,b126,b128]) rfl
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
              exact peel_all [5,6,9,16,24,28,31,33,41,47,58,66,96,103,124,129,145,153,156,160,168,204,252,256] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b14,b15,b16,b20,b23,b29,b33,b48,b51,b62,b64,b72,b76,b78,b80,b84,b102,b126,b128]) rfl
    ·
      have b20 : plus l z d 20 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 19 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_20) (eq.mp a))
      by_cases h_69 : (∃ i,(z i).2.val=4 ∧ (z i).1≠(z 0).1)
      ·
        have b69 : plus l z d 69 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 69 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 4 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_69)
        by_cases h_5 : (∃ i,(z i).2.val=4 ∧ (z i).1=(z 0).1)
        ·
          have b5 : plus l z d 5 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 5 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 4 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_5)
          exact peel_all [5,11] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b2,b5]) rfl
        ·
          have b5 : plus l z d 5 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 5 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 4 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_5) (eq.mp a))
          exact peel_all [5,6,9,16,31,40,58,66,96,103,129,139,145,160,168,204] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b15,b20,b29,b33,b48,b51,b64,b69,b72,b80,b84,b102]) rfl
      ·
        have b69 : plus l z d 69 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 69 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 4 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_69) (eq.mp a))
        by_cases h_5 : (∃ i,(z i).2.val=4 ∧ (z i).1=(z 0).1)
        ·
          have b5 : plus l z d 5 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 5 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 4 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_5)
          exact peel_all [5,11] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b2,b5]) rfl
        ·
          have b5 : plus l z d 5 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 5 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 4 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_5) (eq.mp a))
          exact peel_all [5,6,9,10,16,24,31,33,40,47,58,66,96,103,129,138,145,153,160,168,204,256] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b5,b8,b12,b15,b16,b20,b23,b29,b33,b48,b51,b64,b69,b72,b76,b80,b84,b102,b128]) rfl
