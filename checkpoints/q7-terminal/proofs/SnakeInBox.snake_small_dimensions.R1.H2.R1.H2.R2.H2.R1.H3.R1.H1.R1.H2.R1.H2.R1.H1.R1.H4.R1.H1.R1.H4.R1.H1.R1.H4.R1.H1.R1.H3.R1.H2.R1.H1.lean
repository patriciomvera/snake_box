import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4211067) (leaf 46734412128261))) (.fork (leaf 4440547) (.fork (leaf 4489617) (leaf 101716973625397)))) (.fork (.fork (leaf 39729766433) (.fork (leaf 4243765) (leaf 138003676356763))) (.fork (.fork (leaf 83022725570691) (leaf 85214231748627)) (.fork (leaf 16084282273381965851) (leaf 119307817394327))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56007327) (.fork (leaf 871577492225609516479488327712) (leaf 44562194537))) (.fork (leaf 68723570810925) (.fork (leaf 4522485) (leaf 57842559)))) (.fork (.fork (leaf 130303738880045) (.fork (leaf 62129454243881) (leaf 52615184480))) (.fork (.fork (leaf 131407143526599) (leaf 55597677)) (.fork (leaf 42548682827) (leaf 130306960629837))))) :=
  ⟨⟨⟨(monoC true 18 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 51 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(monoC true 16 5 (by decide))⟩,⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68727329300533) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939))) (.fork (leaf 4210995) (.fork (leaf 136903762043033) (leaf 107211444477955)))) (.fork (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 16404059292234702979) (leaf 139104396091565))) (.fork (.fork (leaf 86322065858587) (leaf 462973264647)) (.fork (leaf 792339658304644127970357018656) (leaf 54516201))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 26 52 7 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(incC true 21 42 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72018749857795) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (leaf 125908377247941) (.fork (leaf 65427854876711) (leaf 51004375112)))) (.fork (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 41206341687) (leaf 4538759))) (.fork (.fork (leaf 434381398715) (leaf 57236277)) (.fork (leaf 87421576536091) (leaf 1010224360840220446634527490072))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (missingC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 2 4 2 (by decide +kernel)),(monoC true 25 6 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56318661) (.fork (leaf 103915996946589) (leaf 4391265))) (.fork (leaf 113811198713999) (.fork (leaf 124806583574659) (leaf 475457037097)))) (.fork (.fork (leaf 96211495673895) (.fork (leaf 66528037642281) (leaf 54225993848))) (.fork (.fork (leaf 55794309) (leaf 43433863667727)) (.fork (leaf 4407735) (leaf 43219853397))))) :=
  ⟨⟨⟨(monoC true 20 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 440421933773) (.fork (leaf 4489677) (leaf 138005018599635))) (.fork (leaf 472101184289) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065)))) (.fork (.fork (leaf 4473219) (.fork (leaf 34636831121435) (leaf 120409073868827))) (.fork (.fork (leaf 56728311) (leaf 4399639)) (.fork (leaf 125909316427875) (leaf 54860307))))) :=
  ⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 27 55 8 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 22 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 95119231787051) (.fork (leaf 1247920940039696207939779362936) (leaf 139105066770555))) (.fork (leaf 4391291) (.fork (leaf 124807926014083) (leaf 85222285795459)))) (.fork (.fork (leaf 452503003883) (.fork (leaf 99516876496949) (leaf 601))) (.fork (.fork (leaf 109412615250051) (leaf 911196409186092210184163819568)) (.fork (leaf 4506095) (leaf 4489629))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 14 28 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 467537224469) (.fork (leaf 119310502125765) (leaf 460020114175))) (.fork (leaf 673) (.fork (leaf 69823350956079) (leaf 54139323)))) (.fork (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 140204444672183) (leaf 89618989211651))) (.fork (.fork (leaf 96211495673899) (leaf 113812943986823)) (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579))))) :=
  ⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 8 4 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 42817151055) (leaf 88520954880137))) (.fork (leaf 53598585) (.fork (leaf 1138971334737397541162416439372) (leaf 4506097)))) (.fork (.fork (leaf 470893077275) (.fork (leaf 67626072629275) (leaf 136903762026649))) (.fork (.fork (leaf 107213323526147) (leaf 69826438094895)) (.fork (leaf 4243787) (leaf 28039358603267))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 5 4 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4227393) (.fork (leaf 4563499) (leaf 54696447))) (.fork (leaf 4260137) (.fork (leaf 132505178579145) (leaf 58384681)))) (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 51809779796) (leaf 55450203))) (.fork (.fork (leaf 42145980485) (leaf 767577832769376733023948816406)) (.fork (leaf 110511187370119) (leaf 435992208065))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(endC h 19 true (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(incC true 3 7 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57285435) (.fork (leaf 4407727) (leaf 4456857))) (.fork (leaf 56367819) (.fork (leaf 54352341) (leaf 4587983)))) (.fork (.fork (leaf 1242968575382764907675556429942) (.fork (leaf 476933612333) (leaf 15976165094388424707))) (.fork (.fork (leaf 43756789853) (leaf 94018647187587)) (.fork (leaf 53926305) (leaf 139104664330421))))) :=
  ⟨⟨⟨(monoC true 25 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 20 8 (by decide)),⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),⟨(incC true 30 61 11 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (.fork (leaf 52228882915343) (leaf 4440523))) (.fork (leaf 48453926946) (.fork (leaf 990414902064831194602836918288) (leaf 450892194535)))) (.fork (.fork (leaf 4342099) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234))) (.fork (.fork (leaf 47832447049751) (leaf 49796268086)) (.fork (leaf 55531042021381) (leaf 4538769))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 13 26 4 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55220799) (.fork (leaf 134702591025205) (leaf 40132468775))) (.fork (leaf 138003407790235) (.fork (leaf 109411004637315) (leaf 112706183635021)))) (.fork (.fork (leaf 4407791) (.fork (leaf 1020129090227928585098253926428) (leaf 57056031))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 44964896879)) (.fork (leaf 35738356211743) (leaf 96210421899303))))) :=
  ⟨⟨⟨(monoC true 14 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 18 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(monoC true 24 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440533) (.fork (leaf 66527500754985) (leaf 55614063))) (.fork (leaf 42682916941) (.fork (leaf 53565813) (leaf 1138976170883397857448144502860)))) (.fork (.fork (leaf 88521357598865) (.fork (leaf 132503030849709) (leaf 67626206978075))) (.fork (.fork (leaf 107211712913411) (leaf 1129066605497276867736515969096)) (.fork (leaf 817101480593356629586108497930) (leaf 130307497500845))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩,⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 120407060602907) (.fork (leaf 56548065) (leaf 1104319288916514748262704726078))) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 54663675) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 4276601) (.fork (leaf 72022507954179) (leaf 130303739125805))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)) (.fork (leaf 51407077454) (leaf 4473317))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42334217707533) (.fork (leaf 623) (leaf 53205321))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4473321)) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413)))) (.fork (.fork (leaf 42686259806) (.fork (leaf 113811198697607) (leaf 58203051))) (.fork (.fork (leaf 4391295) (leaf 457201197817)) (.fork (leaf 4522423) (leaf 55528894341157))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 3 2 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4587981) (.fork (leaf 136905641205941) (leaf 57662313))) (.fork (leaf 4473267) (.fork (leaf 575) (leaf 4530727)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 464852542219) (leaf 48051224604))) (.fork (.fork (leaf 54430859288579) (leaf 990414902064898750246514917392)) (.fork (leaf 137997233119323) (leaf 58384725))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),⟨(incC true 22 44 9 (by decide +kernel)),(carry (missingC h 13 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578660475) (.fork (leaf 4522451) (leaf 117111747322053))) (.fork (leaf 50601672770) (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 4972718) (leaf 53008689))) (.fork (.fork (leaf 53330676293663) (leaf 4571549)) (.fork (leaf 57105189) (leaf 131403384741935))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(monoC true 2 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68727060930605) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (leaf 45636067449) (.fork (leaf 113809185431687) (leaf 443643552467)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 58022805) (leaf 4235779))) (.fork (.fork (leaf 127007083520135) (leaf 53823291506)) (.fork (leaf 641) (leaf 69827109511271))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),⟨(monoC true 29 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588017) (.fork (leaf 88521223381137) (leaf 57613155))) (.fork (leaf 22541129293829) (.fork (leaf 132503030833297) (leaf 4432411)))) (.fork (.fork (leaf 4456905) (.fork (leaf 120406926319643) (leaf 464449839883))) (.fork (.fork (leaf 4325697) (leaf 448207512287)) (.fork (leaf 137997098901619) (leaf 4309329))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(incC true 11 22 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 130303739076653) (.fork (leaf 52212482138) (leaf 631))) (.fork (leaf 4276535) (.fork (leaf 110511187435657) (leaf 437334549187)))) (.fork (.fork (leaf 121509793800269) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 4506031) (leaf 76425118900227)) (.fork (leaf 16516663028424859803) (leaf 4538777))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124801482776611) (.fork (leaf 132505178595533) (leaf 100617059360903))) (.fork (leaf 58399683) (.fork (leaf 11545476112387) (leaf 119307280507029)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 53959077) (leaf 4211023))) (.fork (.fork (leaf 473577759523) (leaf 583)) (.fork (leaf 4210975) (leaf 56908557))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 31 11 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133605897822307) (.fork (leaf 55073325) (leaf 935920755438411884356153589818))) (.fork (leaf 4497955) (.fork (leaf 140204713140347) (leaf 4243835)))) (.fork (.fork (leaf 4506001) (.fork (leaf 101716973494325) (leaf 593))) (.fork (.fork (leaf 138003407855771) (leaf 91818818592899)) (.fork (leaf 1223161534459014884902752075886) (leaf 4432411))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (.fork (leaf 85214231748619) (leaf 16079778123998781467))) (.fork (.fork (leaf 101716973658265) (leaf 871577492225609516479488393248)) (.fork (leaf 665) (leaf 35738356211759)))) (.fork (.fork (leaf 473846227747) (.fork (leaf 1059748007188411278803332268172) (leaf 4424149))) (.fork (.fork (leaf 52883652708) (leaf 455456154355)) (.fork (leaf 635) (leaf 437603017411))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 28 56 10 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68727329169461) (.fork (leaf 80823433846787) (leaf 69826572574767))) (.fork (leaf 132507057627309) (.fork (leaf 86322065793051) (leaf 56531679)))) (.fork (.fork (leaf 4309265) (.fork (leaf 792339658304644129070137081888) (leaf 54532587))) (.fork (.fork (leaf 114912858284177) (leaf 72019286728707)) (.fork (leaf 940910596906454227163330347068) (leaf 55401045))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 10 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 24740152582149) (.fork (leaf 4522421) (leaf 615))) (.fork (leaf 139103053652125) (.fork (leaf 4309361) (leaf 68726792233005)))) (.fork (.fork (leaf 16516627844052246619) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (.fork (leaf 5014110) (leaf 54303183)) (.fork (leaf 4407759) (leaf 53331750395977))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58186665) (.fork (leaf 54494462076) (leaf 4407703))) (.fork (leaf 457066963705) (.fork (leaf 645) (leaf 53778831)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 4506061) (leaf 138005018599603))) (.fork (.fork (leaf 57645927) (leaf 40134925950981)) (.fork (leaf 68725718556749) (leaf 569))))) :=
  ⟨⟨⟨(monoC true 30 9 (by decide)),⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 17 35 6 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4587977) (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410))) (.fork (leaf 464718308107) (.fork (leaf 46732801122309) (leaf 54876693)))) (.fork (.fork (leaf 4210987) (.fork (leaf 132505178546321) (leaf 137997233119347))) (.fork (.fork (leaf 48934106603603) (leaf 1247920940039705215139034103928)) (.fork (leaf 140204578857083) (leaf 124808194449539))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 22 44 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55253571) (.fork (leaf 53332690001951) (leaf 40669405231))) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 52822711) (leaf 4522397)))) (.fork (.fork (leaf 57088803) (.fork (leaf 16408510665058967587) (leaf 56171187))) (.fork (.fork (leaf 138001394393243) (leaf 45501833335)) (.fork (leaf 69823350956063) (leaf 443509318355))))) :=
  ⟨⟨⟨(monoC true 14 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (bothC h 22 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),⟨(incC true 1 2 1 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 24 8 (by decide)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel)),(monoC true 19 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 53331750412361) (leaf 58006419))) (.fork (leaf 107211175518211) (.fork (leaf 4555181) (leaf 4440573)))) (.fork (.fork (leaf 4587989) (.fork (leaf 62129454227497) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 639) (leaf 1138976170883411369896697167948)) (.fork (leaf 4530727) (leaf 106114751766673))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53332555767885) (.fork (leaf 955748349207967563039883952259) (leaf 136904835801289))) (.fork (leaf 120407194820635) (.fork (leaf 45631544647683) (leaf 4407743)))) (.fork (.fork (leaf 46843117578) (.fork (leaf 4260161) (leaf 448073278175))) (.fork (.fork (leaf 4276521) (leaf 114912724066449)) (.fork (leaf 58384685) (leaf 130304007577645))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(incC true 11 22 5 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522491) (.fork (leaf 1158785629363639204299945443412) (leaf 4358525))) (.fork (.fork (leaf 121510330736837) (leaf 51944013910)) (.fork (leaf 131407277777123) (leaf 629)))) (.fork (.fork (leaf 4210999) (.fork (leaf 130306960629957) (leaf 67627683438675))) (.fork (.fork (leaf 822024830477183337389646970892) (leaf 4473241)) (.fork (leaf 124802288115811) (leaf 114912858317001))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (.fork (leaf 62128917192777) (leaf 4407799))) (.fork (leaf 58383297) (.fork (leaf 85214231765019) (leaf 15971660945005240323)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 55958169) (leaf 653))) (.fork (.fork (leaf 111610833232003) (leaf 53942691)) (.fork (leaf 56628003282983) (leaf 134705544077493))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 31 10 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),⟨(monoC true 18 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4596271) (.fork (leaf 52231030431771) (leaf 131407143362735))) (.fork (leaf 56892171) (.fork (leaf 990414901474535384244131266576) (leaf 55056939)))) (.fork (.fork (leaf 4456953) (.fork (leaf 1054795642494563965795006758954) (leaf 4596271))) (.fork (.fork (leaf 61029942616163) (leaf 4571537)) (.fork (leaf 452368769771) (leaf 103915996749877))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 23 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 599) (.fork (leaf 91819355463811) (leaf 911196409186092209084383756336))) (.fork (leaf 112707257376845) (.fork (leaf 53332287332425) (leaf 4210991)))) (.fork (.fork (leaf 85218258313243) (.fork (leaf 119309428007063) (leaf 56138415))) (.fork (.fork (leaf 136901614280857) (leaf 671)) (.fork (leaf 54122937) (leaf 53331750412365))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 8 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 473980461859) (.fork (leaf 4440493) (leaf 455590388467))) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 5218380) (leaf 53582199)))) (.fork (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 4456945) (leaf 470758843163))) (.fork (.fork (leaf 89620063739907) (leaf 1129071441495734758279361364040)) (.fork (leaf 69826438291503) (leaf 139104127393965))))) :=
  ⟨⟨⟨(incC true 28 56 11 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125909315919971) (.fork (leaf 792339655980340863884071403552) (leaf 54680061))) (.fork (leaf 4301323) (.fork (leaf 97318390243373) (leaf 4407803)))) (.fork (.fork (leaf 4309293) (.fork (leaf 4268551) (leaf 55433817))) (.fork (.fork (leaf 41877512257) (leaf 1178595087991454503742496538716)) (.fork (leaf 435857973953) (leaf 121510062301261))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4391281) (.fork (leaf 57269049) (leaf 1064700371882249584611865968782))) (.fork (leaf 119311441764553) (.fork (leaf 56351433) (leaf 5218911)))) (.fork (.fork (leaf 54335955) (.fork (leaf 62128917192781) (leaf 476799378221))) (.fork (.fork (leaf 136904835915977) (leaf 55827081)) (.fork (leaf 4555191) (leaf 43488321625))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel)),⟨(monoC true 20 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 9 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 440690401997) (.fork (leaf 136905641074869) (leaf 472369652513))) (.fork (leaf 38655893521) (.fork (leaf 114912858317003) (leaf 132507191861423)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 127008828055651) (leaf 55024167))) (.fork (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)) (.fork (leaf 125907840344261) (leaf 61029808365607))))) :=
  ⟨⟨⟨(incC true 6 13 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 117110136316053) (.fork (leaf 452771472107) (leaf 69825498701855))) (.fork (leaf 65424633258007) (.fork (leaf 139103053717709) (leaf 4473223)))) (.fork (.fork (leaf 53002939) (.fork (leaf 467805692693) (leaf 66526963769417))) (.fork (.fork (leaf 62129722466349) (leaf 1208304440598833875863278518376)) (.fork (leaf 1010224360840251973481186525208) (leaf 138001260044443))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4342113) (.fork (leaf 681) (leaf 66528440295513))) (.fork (leaf 62128917192783) (.fork (leaf 124805778268291) (leaf 475322802985)))) (.fork (.fork (leaf 4235779) (.fork (leaf 55777923) (leaf 43085619283))) (.fork (.fork (leaf 53746059) (leaf 4424141)) (.fork (leaf 138005152948451) (leaf 40133315338245))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68725987057741) (.fork (leaf 99513654485043) (leaf 136903761928345))) (.fork (leaf 18144022454295) (.fork (leaf 4473289) (leaf 102814740209691)))) (.fork (.fork (leaf 56711925) (.fork (leaf 4555199) (leaf 47245819920))) (.fork (.fork (leaf 4358465) (leaf 133606032564323)) (.fork (leaf 132505178579089) (leaf 1158778375661147563935220793428))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 22 7 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 100615582834823) (.fork (leaf 42414448713) (leaf 53401953))) (.fork (leaf 66528306044981) (.fork (leaf 4243789) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 757673105447744466510940487698) (.fork (leaf 80823165411331) (leaf 16512158879041675419))) (.fork (.fork (leaf 56498907) (leaf 140200551833775)) (.fork (leaf 133) (leaf 54483429))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel)),⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 114912858316945) (.fork (leaf 931005867666333557036501631032) (leaf 62128917192721))) (.fork (leaf 478410187567) (.fork (leaf 37933755179011) (leaf 131403384971311)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 747768376060085868192602603534) (leaf 4407751))) (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 871577492225609515379708264480) (leaf 35738221977645))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 31 62 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 112711552966797) (.fork (leaf 57826173) (leaf 134702322065461))) (.fork (leaf 121506840682651) (.fork (leaf 466194883345) (leaf 4243813)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4424081) (leaf 95110776053773))) (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 58384765) (leaf 1138976170883411369896294056012))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel)),⟨(monoC true 28 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel)),⟨(incC true 23 47 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 61 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 64328208916533) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051))) (.fork (leaf 97318524526737) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800)))) (.fork (.fork (leaf 62129856700463) (.fork (leaf 817101480593356630685620125706) (leaf 102814874558491))) (.fork (.fork (leaf 463107498759) (leaf 4342033)) (.fork (leaf 1104319288916514748262167855166) (leaf 831958574674831012416107118608))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 21 42 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384657) (.fork (leaf 72020360470531) (leaf 4440549))) (.fork (leaf 55417431) (.fork (leaf 41743278143) (leaf 767577834835439091427274178582)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 53188935) (leaf 4334095))) (.fork (.fork (leaf 57252663) (leaf 1064700371882249584611865968686)) (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504))))) :=
  ⟨⟨⟨(endC h 7 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 15 5 (by decide)),⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel)),⟨(monoC true 3 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56335047) (.fork (leaf 5014111) (leaf 54319569))) (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117)) (.fork (leaf 476665144109) (leaf 1124119076801887445271303995462)))) (.fork (.fork (leaf 54628696190) (.fork (leaf 132506789404873) (leaf 55810695))) (.fork (.fork (leaf 440556167885) (leaf 29140078338053)) (.fork (leaf 4538829) (leaf 827006209981051255601953849358))))) :=
  ⟨⟨⟨(monoC true 20 6 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(incC true 6 13 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139104933028021) (.fork (leaf 472235418401) (leaf 4440499))) (.fork (leaf 38521659407) (.fork (leaf 1134023806189564056888371396682) (leaf 140203907735759)))) (.fork (.fork (leaf 4407707) (.fork (leaf 54893079) (leaf 4211027))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 4243797)) (.fork (leaf 124808731320451) (leaf 128108474425541))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),⟨(incC true 27 55 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),⟨(monoC true 12 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 452637237995) (leaf 134702322327605))) (.fork (leaf 69825498701903) (.fork (leaf 4972590) (leaf 4407687)))) (.fork (.fork (leaf 53328528793617) (.fork (leaf 911196409186092210184164016176) (leaf 4538781))) (.fork (.fork (leaf 467671458581) (leaf 16404006515675783203)) (.fork (leaf 460154348287) (leaf 138001528610971))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel)),⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel)),⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 24 49 8 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩,⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 679) (.fork (leaf 96216999387271) (leaf 54155709))) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 4465183) (leaf 945862961526514563876414799934)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 53689057392) (leaf 455858856691))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 102814740275227) (leaf 56695539))) (.fork (leaf 4292929) (.fork (leaf 54712833) (leaf 4309289)))) (.fork (.fork (leaf 137997233135739) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293))) (.fork (.fork (leaf 135805324288227) (leaf 42280214599)) (.fork (leaf 4440541) (leaf 53385567))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),⟨(monoC true 11 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 67627683438643) (.fork (leaf 53332555735117) (leaf 4522393))) (.fork (leaf 124801482776643) (.fork (leaf 931005867666333557035696324664) (leaf 478275953455)))) (.fork (.fork (leaf 7147429601283) (.fork (leaf 132506789388489) (leaf 55974555))) (.fork (.fork (leaf 101717107974297) (leaf 95118293082253)) (.fork (leaf 1238016210762704572061983604852) (leaf 57809787))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 39058595863) (.fork (leaf 762606125262424593148619816980) (leaf 708149458509379421723259224078))) (.fork (leaf 4506059) (.fork (leaf 140203773255855) (leaf 466060649233)))) (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 451026428647) (leaf 4473337)) (.fork (leaf 58384753) (leaf 4407723))))) :=
  ⟨⟨⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105067032699) (.fork (leaf 124807791796355) (leaf 65427989127267))) (.fork (leaf 50064736314) (.fork (leaf 4588003) (leaf 55237185)))) (.fork (.fork (leaf 40266702889) (.fork (leaf 109411541508227) (leaf 130306960629963))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 4440477)) (.fork (leaf 57072417) (leaf 131403384938543))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66526963769429) (.fork (leaf 56154801) (leaf 45099130993))) (.fork (.fork (leaf 35738356146207) (leaf 443375084243)) (.fork (leaf 62127843434573) (leaf 57990033)))) (.fork (.fork (leaf 4489645) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453))) (.fork (.fork (leaf 53286355050) (leaf 55630449)) (.fork (leaf 1138976170440675999679115264076) (leaf 4489713))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 119311307448473) (.fork (leaf 107212249784323) (leaf 4211019))) (.fork (leaf 46574649350) (.fork (leaf 447939044063) (leaf 4227369)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4555237) (leaf 42334217674757))) (.fork (.fork (leaf 625) (leaf 67627817787491)) (.fork (leaf 53332287299657) (leaf 461630923525))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),⟨(incC true 11 22 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 53331750395921) (leaf 58219437))) (.fork (leaf 140204578889967) (.fork (leaf 649) (leaf 30239724216359)))) (.fork (.fork (leaf 69826975031351) (.fork (leaf 139104664461493) (leaf 577))) (.fork (.fork (leaf 4563499) (leaf 34636696870927)) (.fork (leaf 4407755) (leaf 112706183602251))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522395) (.fork (leaf 56875785) (leaf 990414902064898750246649167888))) (.fork (leaf 55040553) (.fork (leaf 4358443) (leaf 137996964618331)))) (.fork (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 58384737) (leaf 138005018534011))) (.fork (.fork (leaf 68727732084829) (leaf 117110136348821)) (.fork (leaf 4440501) (leaf 121510330736797))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 23 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 13 4 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel)),⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 112707257475149) (.fork (leaf 1064700371882249584611597336622) (leaf 86322064891931))) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 4366867) (leaf 69823216607263)))) (.fork (.fork (leaf 443777786579) (.fork (leaf 53331750412305) (leaf 124806046703747))) (.fork (.fork (leaf 58039191) (leaf 4555261)) (.fork (leaf 119311441272983) (leaf 643))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 8 16 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53762445) (.fork (leaf 54429248413699) (leaf 4440525))) (.fork (leaf 69827109511223) (.fork (leaf 138005287166179) (leaf 57629541)))) (.fork (.fork (leaf 4506057) (.fork (leaf 120406926254107) (leaf 464584073995))) (.fork (.fork (leaf 47380054034) (leaf 4374849)) (.fork (leaf 125909316690019) (leaf 54843921))))) :=
  ⟨⟨⟨(monoC true 6 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 737863646672391243276268879882) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))) (.fork (leaf 58384705) (.fork (leaf 130304812884013) (leaf 34637770743847)))) (.fork (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 62129454243913) (leaf 633))) (.fork (.fork (leaf 437468783299) (leaf 66528305913909)) (.fork (leaf 1228113899115955198962762645616) (leaf 99517815234611))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 31 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 119311441666201) (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792))) (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 132507057823917)))) (.fork (.fork (leaf 87421711769627) (.fork (leaf 56515293) (leaf 54499815))) (.fork (.fork (leaf 4555255) (leaf 127005338427527)) (.fork (leaf 7129) (leaf 106115288703129))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),⟨(monoC true 21 6 (by decide)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 53975463) (leaf 4473333))) (.fork (.fork (leaf 473711993635) (leaf 103916265447477)) (.fork (leaf 4243805) (leaf 138003542139035)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 56924943) (leaf 49259331630))) (.fork (.fork (leaf 4407779) (leaf 4456849)) (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(monoC true 7 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel)),⟨(monoC true 23 9 (by decide)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4211067) (leaf 46734412128261))) (.fork (leaf 4440547) (.fork (leaf 4489617) (leaf 101716973625397)))) (.fork (.fork (leaf 39729766433) (.fork (leaf 4243765) (leaf 138003676356763))) (.fork (.fork (leaf 83022725570691) (leaf 85214231748627)) (.fork (leaf 16084282273381965851) (leaf 119307817394327))))) (.fork (.fork (.fork (leaf 56007327) (.fork (leaf 871577492225609516479488327712) (leaf 44562194537))) (.fork (leaf 68723570810925) (.fork (leaf 4522485) (leaf 57842559)))) (.fork (.fork (leaf 130303738880045) (.fork (leaf 62129454243881) (leaf 52615184480))) (.fork (.fork (leaf 131407143526599) (leaf 55597677)) (.fork (leaf 42548682827) (leaf 130306960629837)))))) (.fork (.fork (.fork (.fork (leaf 68727329300533) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939))) (.fork (leaf 4210995) (.fork (leaf 136903762043033) (leaf 107211444477955)))) (.fork (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 16404059292234702979) (leaf 139104396091565))) (.fork (.fork (leaf 86322065858587) (leaf 462973264647)) (.fork (leaf 792339658304644127970357018656) (leaf 54516201))))) (.fork (.fork (.fork (leaf 72018749857795) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (leaf 125908377247941) (.fork (leaf 65427854876711) (leaf 51004375112)))) (.fork (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 41206341687) (leaf 4538759))) (.fork (.fork (leaf 434381398715) (leaf 57236277)) (.fork (leaf 87421576536091) (leaf 1010224360840220446634527490072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56318661) (.fork (leaf 103915996946589) (leaf 4391265))) (.fork (leaf 113811198713999) (.fork (leaf 124806583574659) (leaf 475457037097)))) (.fork (.fork (leaf 96211495673895) (.fork (leaf 66528037642281) (leaf 54225993848))) (.fork (.fork (leaf 55794309) (leaf 43433863667727)) (.fork (leaf 4407735) (leaf 43219853397))))) (.fork (.fork (.fork (leaf 440421933773) (.fork (leaf 4489677) (leaf 138005018599635))) (.fork (leaf 472101184289) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065)))) (.fork (.fork (leaf 4473219) (.fork (leaf 34636831121435) (leaf 120409073868827))) (.fork (.fork (leaf 56728311) (leaf 4399639)) (.fork (leaf 125909316427875) (leaf 54860307)))))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (.fork (leaf 1247920940039696207939779362936) (leaf 139105066770555))) (.fork (leaf 4391291) (.fork (leaf 124807926014083) (leaf 85222285795459)))) (.fork (.fork (leaf 452503003883) (.fork (leaf 99516876496949) (leaf 601))) (.fork (.fork (leaf 109412615250051) (leaf 911196409186092210184163819568)) (.fork (leaf 4506095) (leaf 4489629))))) (.fork (.fork (.fork (leaf 467537224469) (.fork (leaf 119310502125765) (leaf 460020114175))) (.fork (leaf 673) (.fork (leaf 69823350956079) (leaf 54139323)))) (.fork (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 140204444672183) (leaf 89618989211651))) (.fork (.fork (leaf 96211495673899) (leaf 113812943986823)) (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 42817151055) (leaf 88520954880137))) (.fork (leaf 53598585) (.fork (leaf 1138971334737397541162416439372) (leaf 4506097)))) (.fork (.fork (leaf 470893077275) (.fork (leaf 67626072629275) (leaf 136903762026649))) (.fork (.fork (leaf 107213323526147) (leaf 69826438094895)) (.fork (leaf 4243787) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 4227393) (.fork (leaf 4563499) (leaf 54696447))) (.fork (leaf 4260137) (.fork (leaf 132505178579145) (leaf 58384681)))) (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 51809779796) (leaf 55450203))) (.fork (.fork (leaf 42145980485) (leaf 767577832769376733023948816406)) (.fork (leaf 110511187370119) (leaf 435992208065)))))) (.fork (.fork (.fork (.fork (leaf 57285435) (.fork (leaf 4407727) (leaf 4456857))) (.fork (leaf 56367819) (.fork (leaf 54352341) (leaf 4587983)))) (.fork (.fork (leaf 1242968575382764907675556429942) (.fork (leaf 476933612333) (leaf 15976165094388424707))) (.fork (.fork (leaf 43756789853) (leaf 94018647187587)) (.fork (leaf 53926305) (leaf 139104664330421))))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (.fork (leaf 52228882915343) (leaf 4440523))) (.fork (leaf 48453926946) (.fork (leaf 990414902064831194602836918288) (leaf 450892194535)))) (.fork (.fork (leaf 4342099) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234))) (.fork (.fork (leaf 47832447049751) (leaf 49796268086)) (.fork (leaf 55531042021381) (leaf 4538769))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55220799) (.fork (leaf 134702591025205) (leaf 40132468775))) (.fork (leaf 138003407790235) (.fork (leaf 109411004637315) (leaf 112706183635021)))) (.fork (.fork (leaf 4407791) (.fork (leaf 1020129090227928585098253926428) (leaf 57056031))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 44964896879)) (.fork (leaf 35738356211743) (leaf 96210421899303))))) (.fork (.fork (.fork (leaf 4440533) (.fork (leaf 66527500754985) (leaf 55614063))) (.fork (leaf 42682916941) (.fork (leaf 53565813) (leaf 1138976170883397857448144502860)))) (.fork (.fork (leaf 88521357598865) (.fork (leaf 132503030849709) (leaf 67626206978075))) (.fork (.fork (leaf 107211712913411) (leaf 1129066605497276867736515969096)) (.fork (leaf 817101480593356629586108497930) (leaf 130307497500845)))))) (.fork (.fork (.fork (.fork (leaf 120407060602907) (.fork (leaf 56548065) (leaf 1104319288916514748262704726078))) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 54663675) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 4276601) (.fork (leaf 72022507954179) (leaf 130303739125805))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)) (.fork (leaf 51407077454) (leaf 4473317))))) (.fork (.fork (.fork (leaf 42334217707533) (.fork (leaf 623) (leaf 53205321))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4473321)) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413)))) (.fork (.fork (leaf 42686259806) (.fork (leaf 113811198697607) (leaf 58203051))) (.fork (.fork (leaf 4391295) (leaf 457201197817)) (.fork (leaf 4522423) (leaf 55528894341157))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587981) (.fork (leaf 136905641205941) (leaf 57662313))) (.fork (leaf 4473267) (.fork (leaf 575) (leaf 4530727)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 464852542219) (leaf 48051224604))) (.fork (.fork (leaf 54430859288579) (leaf 990414902064898750246514917392)) (.fork (leaf 137997233119323) (leaf 58384725))))) (.fork (.fork (.fork (leaf 140204578660475) (.fork (leaf 4522451) (leaf 117111747322053))) (.fork (leaf 50601672770) (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 4972718) (leaf 53008689))) (.fork (.fork (leaf 53330676293663) (leaf 4571549)) (.fork (leaf 57105189) (leaf 131403384741935)))))) (.fork (.fork (.fork (.fork (leaf 68727060930605) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (leaf 45636067449) (.fork (leaf 113809185431687) (leaf 443643552467)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 58022805) (leaf 4235779))) (.fork (.fork (leaf 127007083520135) (leaf 53823291506)) (.fork (leaf 641) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 4588017) (.fork (leaf 88521223381137) (leaf 57613155))) (.fork (leaf 22541129293829) (.fork (leaf 132503030833297) (leaf 4432411)))) (.fork (.fork (leaf 4456905) (.fork (leaf 120406926319643) (leaf 464449839883))) (.fork (.fork (leaf 4325697) (leaf 448207512287)) (.fork (leaf 137997098901619) (leaf 4309329))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303739076653) (.fork (leaf 52212482138) (leaf 631))) (.fork (leaf 4276535) (.fork (leaf 110511187435657) (leaf 437334549187)))) (.fork (.fork (leaf 121509793800269) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 4506031) (leaf 76425118900227)) (.fork (leaf 16516663028424859803) (leaf 4538777))))) (.fork (.fork (.fork (leaf 124801482776611) (.fork (leaf 132505178595533) (leaf 100617059360903))) (.fork (leaf 58399683) (.fork (leaf 11545476112387) (leaf 119307280507029)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 53959077) (leaf 4211023))) (.fork (.fork (leaf 473577759523) (leaf 583)) (.fork (leaf 4210975) (leaf 56908557)))))) (.fork (.fork (.fork (.fork (leaf 133605897822307) (.fork (leaf 55073325) (leaf 935920755438411884356153589818))) (.fork (leaf 4497955) (.fork (leaf 140204713140347) (leaf 4243835)))) (.fork (.fork (leaf 4506001) (.fork (leaf 101716973494325) (leaf 593))) (.fork (.fork (leaf 138003407855771) (leaf 91818818592899)) (.fork (leaf 1223161534459014884902752075886) (leaf 4432411))))) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (.fork (leaf 85214231748619) (leaf 16079778123998781467))) (.fork (.fork (leaf 101716973658265) (leaf 871577492225609516479488393248)) (.fork (leaf 665) (leaf 35738356211759)))) (.fork (.fork (leaf 473846227747) (.fork (leaf 1059748007188411278803332268172) (leaf 4424149))) (.fork (.fork (leaf 52883652708) (leaf 455456154355)) (.fork (leaf 635) (leaf 437603017411)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329169461) (.fork (leaf 80823433846787) (leaf 69826572574767))) (.fork (leaf 132507057627309) (.fork (leaf 86322065793051) (leaf 56531679)))) (.fork (.fork (leaf 4309265) (.fork (leaf 792339658304644129070137081888) (leaf 54532587))) (.fork (.fork (leaf 114912858284177) (leaf 72019286728707)) (.fork (leaf 940910596906454227163330347068) (leaf 55401045))))) (.fork (.fork (.fork (leaf 24740152582149) (.fork (leaf 4522421) (leaf 615))) (.fork (leaf 139103053652125) (.fork (leaf 4309361) (leaf 68726792233005)))) (.fork (.fork (leaf 16516627844052246619) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (.fork (leaf 5014110) (leaf 54303183)) (.fork (leaf 4407759) (leaf 53331750395977)))))) (.fork (.fork (.fork (.fork (leaf 58186665) (.fork (leaf 54494462076) (leaf 4407703))) (.fork (leaf 457066963705) (.fork (leaf 645) (leaf 53778831)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 4506061) (leaf 138005018599603))) (.fork (.fork (leaf 57645927) (leaf 40134925950981)) (.fork (leaf 68725718556749) (leaf 569))))) (.fork (.fork (.fork (leaf 4587977) (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410))) (.fork (leaf 464718308107) (.fork (leaf 46732801122309) (leaf 54876693)))) (.fork (.fork (leaf 4210987) (.fork (leaf 132505178546321) (leaf 137997233119347))) (.fork (.fork (leaf 48934106603603) (leaf 1247920940039705215139034103928)) (.fork (leaf 140204578857083) (leaf 124808194449539))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55253571) (.fork (leaf 53332690001951) (leaf 40669405231))) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 52822711) (leaf 4522397)))) (.fork (.fork (leaf 57088803) (.fork (leaf 16408510665058967587) (leaf 56171187))) (.fork (.fork (leaf 138001394393243) (leaf 45501833335)) (.fork (leaf 69823350956063) (leaf 443509318355))))) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 53331750412361) (leaf 58006419))) (.fork (leaf 107211175518211) (.fork (leaf 4555181) (leaf 4440573)))) (.fork (.fork (leaf 4587989) (.fork (leaf 62129454227497) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 639) (leaf 1138976170883411369896697167948)) (.fork (leaf 4530727) (leaf 106114751766673)))))) (.fork (.fork (.fork (.fork (leaf 53332555767885) (.fork (leaf 955748349207967563039883952259) (leaf 136904835801289))) (.fork (leaf 120407194820635) (.fork (leaf 45631544647683) (leaf 4407743)))) (.fork (.fork (leaf 46843117578) (.fork (leaf 4260161) (leaf 448073278175))) (.fork (.fork (leaf 4276521) (leaf 114912724066449)) (.fork (leaf 58384685) (leaf 130304007577645))))) (.fork (.fork (.fork (leaf 4522491) (.fork (leaf 1158785629363639204299945443412) (leaf 4358525))) (.fork (.fork (leaf 121510330736837) (leaf 51944013910)) (.fork (leaf 131407277777123) (leaf 629)))) (.fork (.fork (leaf 4210999) (.fork (leaf 130306960629957) (leaf 67627683438675))) (.fork (.fork (leaf 822024830477183337389646970892) (leaf 4473241)) (.fork (leaf 124802288115811) (leaf 114912858317001)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333555936184696888) (.fork (leaf 62128917192777) (leaf 4407799))) (.fork (leaf 58383297) (.fork (leaf 85214231765019) (leaf 15971660945005240323)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 55958169) (leaf 653))) (.fork (.fork (leaf 111610833232003) (leaf 53942691)) (.fork (leaf 56628003282983) (leaf 134705544077493))))) (.fork (.fork (.fork (leaf 4596271) (.fork (leaf 52231030431771) (leaf 131407143362735))) (.fork (leaf 56892171) (.fork (leaf 990414901474535384244131266576) (leaf 55056939)))) (.fork (.fork (leaf 4456953) (.fork (leaf 1054795642494563965795006758954) (leaf 4596271))) (.fork (.fork (leaf 61029942616163) (leaf 4571537)) (.fork (leaf 452368769771) (leaf 103915996749877)))))) (.fork (.fork (.fork (.fork (leaf 599) (.fork (leaf 91819355463811) (leaf 911196409186092209084383756336))) (.fork (leaf 112707257376845) (.fork (leaf 53332287332425) (leaf 4210991)))) (.fork (.fork (leaf 85218258313243) (.fork (leaf 119309428007063) (leaf 56138415))) (.fork (.fork (leaf 136901614280857) (leaf 671)) (.fork (leaf 54122937) (leaf 53331750412365))))) (.fork (.fork (.fork (leaf 473980461859) (.fork (leaf 4440493) (leaf 455590388467))) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 5218380) (leaf 53582199)))) (.fork (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 4456945) (leaf 470758843163))) (.fork (.fork (leaf 89620063739907) (leaf 1129071441495734758279361364040)) (.fork (leaf 69826438291503) (leaf 139104127393965))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125909315919971) (.fork (leaf 792339655980340863884071403552) (leaf 54680061))) (.fork (leaf 4301323) (.fork (leaf 97318390243373) (leaf 4407803)))) (.fork (.fork (leaf 4309293) (.fork (leaf 4268551) (leaf 55433817))) (.fork (.fork (leaf 41877512257) (leaf 1178595087991454503742496538716)) (.fork (leaf 435857973953) (leaf 121510062301261))))) (.fork (.fork (.fork (leaf 4391281) (.fork (leaf 57269049) (leaf 1064700371882249584611865968782))) (.fork (leaf 119311441764553) (.fork (leaf 56351433) (leaf 5218911)))) (.fork (.fork (leaf 54335955) (.fork (leaf 62128917192781) (leaf 476799378221))) (.fork (.fork (leaf 136904835915977) (leaf 55827081)) (.fork (leaf 4555191) (leaf 43488321625)))))) (.fork (.fork (.fork (.fork (leaf 440690401997) (.fork (leaf 136905641074869) (leaf 472369652513))) (.fork (leaf 38655893521) (.fork (leaf 114912858317003) (leaf 132507191861423)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 127008828055651) (leaf 55024167))) (.fork (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)) (.fork (leaf 125907840344261) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 117110136316053) (.fork (leaf 452771472107) (leaf 69825498701855))) (.fork (leaf 65424633258007) (.fork (leaf 139103053717709) (leaf 4473223)))) (.fork (.fork (leaf 53002939) (.fork (leaf 467805692693) (leaf 66526963769417))) (.fork (.fork (leaf 62129722466349) (leaf 1208304440598833875863278518376)) (.fork (leaf 1010224360840251973481186525208) (leaf 138001260044443)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342113) (.fork (leaf 681) (leaf 66528440295513))) (.fork (leaf 62128917192783) (.fork (leaf 124805778268291) (leaf 475322802985)))) (.fork (.fork (leaf 4235779) (.fork (leaf 55777923) (leaf 43085619283))) (.fork (.fork (leaf 53746059) (leaf 4424141)) (.fork (leaf 138005152948451) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 68725987057741) (.fork (leaf 99513654485043) (leaf 136903761928345))) (.fork (leaf 18144022454295) (.fork (leaf 4473289) (leaf 102814740209691)))) (.fork (.fork (leaf 56711925) (.fork (leaf 4555199) (leaf 47245819920))) (.fork (.fork (leaf 4358465) (leaf 133606032564323)) (.fork (leaf 132505178579089) (leaf 1158778375661147563935220793428)))))) (.fork (.fork (.fork (.fork (leaf 100615582834823) (.fork (leaf 42414448713) (leaf 53401953))) (.fork (leaf 66528306044981) (.fork (leaf 4243789) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 757673105447744466510940487698) (.fork (leaf 80823165411331) (leaf 16512158879041675419))) (.fork (.fork (leaf 56498907) (leaf 140200551833775)) (.fork (leaf 133) (leaf 54483429))))) (.fork (.fork (.fork (leaf 114912858316945) (.fork (leaf 931005867666333557036501631032) (leaf 62128917192721))) (.fork (leaf 478410187567) (.fork (leaf 37933755179011) (leaf 131403384971311)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 747768376060085868192602603534) (leaf 4407751))) (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 871577492225609515379708264480) (leaf 35738221977645))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112711552966797) (.fork (leaf 57826173) (leaf 134702322065461))) (.fork (leaf 121506840682651) (.fork (leaf 466194883345) (leaf 4243813)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4424081) (leaf 95110776053773))) (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 58384765) (leaf 1138976170883411369896294056012))))) (.fork (.fork (.fork (leaf 64328208916533) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051))) (.fork (leaf 97318524526737) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800)))) (.fork (.fork (leaf 62129856700463) (.fork (leaf 817101480593356630685620125706) (leaf 102814874558491))) (.fork (.fork (leaf 463107498759) (leaf 4342033)) (.fork (leaf 1104319288916514748262167855166) (leaf 831958574674831012416107118608)))))) (.fork (.fork (.fork (.fork (leaf 58384657) (.fork (leaf 72020360470531) (leaf 4440549))) (.fork (leaf 55417431) (.fork (leaf 41743278143) (leaf 767577834835439091427274178582)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 53188935) (leaf 4334095))) (.fork (.fork (leaf 57252663) (leaf 1064700371882249584611865968686)) (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (leaf 56335047) (.fork (leaf 5014111) (leaf 54319569))) (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117)) (.fork (leaf 476665144109) (leaf 1124119076801887445271303995462)))) (.fork (.fork (leaf 54628696190) (.fork (leaf 132506789404873) (leaf 55810695))) (.fork (.fork (leaf 440556167885) (leaf 29140078338053)) (.fork (leaf 4538829) (leaf 827006209981051255601953849358))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104933028021) (.fork (leaf 472235418401) (leaf 4440499))) (.fork (leaf 38521659407) (.fork (leaf 1134023806189564056888371396682) (leaf 140203907735759)))) (.fork (.fork (leaf 4407707) (.fork (leaf 54893079) (leaf 4211027))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 4243797)) (.fork (leaf 124808731320451) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 452637237995) (leaf 134702322327605))) (.fork (leaf 69825498701903) (.fork (leaf 4972590) (leaf 4407687)))) (.fork (.fork (leaf 53328528793617) (.fork (leaf 911196409186092210184164016176) (leaf 4538781))) (.fork (.fork (leaf 467671458581) (leaf 16404006515675783203)) (.fork (leaf 460154348287) (leaf 138001528610971)))))) (.fork (.fork (.fork (.fork (leaf 679) (.fork (leaf 96216999387271) (leaf 54155709))) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 4465183) (leaf 945862961526514563876414799934)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 53689057392) (leaf 455858856691))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249))))) (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 102814740275227) (leaf 56695539))) (.fork (leaf 4292929) (.fork (leaf 54712833) (leaf 4309289)))) (.fork (.fork (leaf 137997233135739) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293))) (.fork (.fork (leaf 135805324288227) (leaf 42280214599)) (.fork (leaf 4440541) (leaf 53385567))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627683438643) (.fork (leaf 53332555735117) (leaf 4522393))) (.fork (leaf 124801482776643) (.fork (leaf 931005867666333557035696324664) (leaf 478275953455)))) (.fork (.fork (leaf 7147429601283) (.fork (leaf 132506789388489) (leaf 55974555))) (.fork (.fork (leaf 101717107974297) (leaf 95118293082253)) (.fork (leaf 1238016210762704572061983604852) (leaf 57809787))))) (.fork (.fork (.fork (leaf 39058595863) (.fork (leaf 762606125262424593148619816980) (leaf 708149458509379421723259224078))) (.fork (leaf 4506059) (.fork (leaf 140203773255855) (leaf 466060649233)))) (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 451026428647) (leaf 4473337)) (.fork (leaf 58384753) (leaf 4407723)))))) (.fork (.fork (.fork (.fork (leaf 139105067032699) (.fork (leaf 124807791796355) (leaf 65427989127267))) (.fork (leaf 50064736314) (.fork (leaf 4588003) (leaf 55237185)))) (.fork (.fork (leaf 40266702889) (.fork (leaf 109411541508227) (leaf 130306960629963))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 4440477)) (.fork (leaf 57072417) (leaf 131403384938543))))) (.fork (.fork (.fork (leaf 66526963769429) (.fork (leaf 56154801) (leaf 45099130993))) (.fork (.fork (leaf 35738356146207) (leaf 443375084243)) (.fork (leaf 62127843434573) (leaf 57990033)))) (.fork (.fork (leaf 4489645) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453))) (.fork (.fork (leaf 53286355050) (leaf 55630449)) (.fork (leaf 1138976170440675999679115264076) (leaf 4489713)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311307448473) (.fork (leaf 107212249784323) (leaf 4211019))) (.fork (leaf 46574649350) (.fork (leaf 447939044063) (leaf 4227369)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4555237) (leaf 42334217674757))) (.fork (.fork (leaf 625) (leaf 67627817787491)) (.fork (leaf 53332287299657) (leaf 461630923525))))) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 53331750395921) (leaf 58219437))) (.fork (leaf 140204578889967) (.fork (leaf 649) (leaf 30239724216359)))) (.fork (.fork (leaf 69826975031351) (.fork (leaf 139104664461493) (leaf 577))) (.fork (.fork (leaf 4563499) (leaf 34636696870927)) (.fork (leaf 4407755) (leaf 112706183602251)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (.fork (leaf 56875785) (leaf 990414902064898750246649167888))) (.fork (leaf 55040553) (.fork (leaf 4358443) (leaf 137996964618331)))) (.fork (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 58384737) (leaf 138005018534011))) (.fork (.fork (leaf 68727732084829) (leaf 117110136348821)) (.fork (leaf 4440501) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 112707257475149) (.fork (leaf 1064700371882249584611597336622) (leaf 86322064891931))) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 4366867) (leaf 69823216607263)))) (.fork (.fork (leaf 443777786579) (.fork (leaf 53331750412305) (leaf 124806046703747))) (.fork (.fork (leaf 58039191) (leaf 4555261)) (.fork (leaf 119311441272983) (leaf 643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53762445) (.fork (leaf 54429248413699) (leaf 4440525))) (.fork (leaf 69827109511223) (.fork (leaf 138005287166179) (leaf 57629541)))) (.fork (.fork (leaf 4506057) (.fork (leaf 120406926254107) (leaf 464584073995))) (.fork (.fork (leaf 47380054034) (leaf 4374849)) (.fork (leaf 125909316690019) (leaf 54843921))))) (.fork (.fork (.fork (leaf 737863646672391243276268879882) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))) (.fork (leaf 58384705) (.fork (leaf 130304812884013) (leaf 34637770743847)))) (.fork (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 62129454243913) (leaf 633))) (.fork (.fork (leaf 437468783299) (leaf 66528305913909)) (.fork (leaf 1228113899115955198962762645616) (leaf 99517815234611)))))) (.fork (.fork (.fork (.fork (leaf 119311441666201) (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792))) (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 132507057823917)))) (.fork (.fork (leaf 87421711769627) (.fork (leaf 56515293) (leaf 54499815))) (.fork (.fork (leaf 4555255) (leaf 127005338427527)) (.fork (leaf 7129) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 53975463) (leaf 4473333))) (.fork (.fork (leaf 473711993635) (leaf 103916265447477)) (.fork (leaf 4243805) (leaf 138003542139035)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 56924943) (leaf 49259331630))) (.fork (.fork (leaf 4407779) (leaf 4456849)) (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281864,105665760641232717844496,4376341768697282874661108975269075587125,64095750325580225478420028559422,3961659608259595000986059673664,14383355602767937,127596536630518583368,8451416384296620163979120716,8448998237527640862274719822,8448998237509485726276882511,8451416384296690532723298385,37572784663042396140417933662114315802611823,4376345500660649946568466981563312214133,147384471680,8212023098997335974059544706,8313575523995877288760840332,3822993396831870252159535779981,36775956622,38386765967,38923702416,40534511761,43219194002,44830003347,45366939796,49125494933,51273240726,51810177175,52884050072,53420986521,53957922970,54494859419,55568732316,56105668765,56642605214,57179541663,58253414560,59327287457,62548906146,64159715491,64696651940,66307461285,66844397734,170744811687,7933077041195102842633949352,1901354979498,1907260625067,127989809984170758317,15624128417435827,15575371702440116,1038482444534174224814263,8451416384314775299976958136,7824191961460051536177631418,2414432684983263628590879497600139828944789905182926,1761687081167,146312696016,305741993610885359085577106872766697682,150605435091,145238757590,146312433879,86238722273439383881367815941645631050595296612576,7824196683826534405822845154,1742373334908354721985746282562897027502309,37971087502987729356439623719227625,4375833734901530607620329944518863458540,118260847290719539438,103009051139467647226095,121467608145554378997,117432083801528930563,252573684006177816238196290913606439172,300707184746433506198922790395136668961347834132,8153984033592630577723019543,106551312390378294972696,265865153430275555696232120871325012252,148461097245,91719977986751634469926901208583196203020626432292,1840079802662,15324652449206577,1797660381492,1803565961525,15320253865824566,1031704150026294503215421,145237709120,1798198038850,311057201673539447808240220712296157513,148997968210,126769088193474859348,567164715057864448183450861143331159,1846523040088,1852427899226,121503641340619854171,1834710438236,15223485031092584,3070233959825051595825392324969,1786386157930,14682447462109548,337644682622688423273093138116352282989,121467801659600867694,15421421283807600,148459786614,123125328636371276151,126764729727234609530,576414187111357934777133483536224640,576414187111357934777133483536224644,3268289863133344097525284802949,70581075010332554258768285503882,1051739546661867618931086,147386044821,3693336544184603031,4615343940339763719919879950744,15219074636550555,15025548778312096,126332331384838099361,127197027064102097314,14928779943711142,122296565148254540199,4691408882522178938150808003766163444144,127161046494980149682,1051739115552189626388915,8398524109233550761716421044,8345329897430981181265220021,126372767029025149366,4435693453753703026362570554606297911735,4464937118698078492419907876244506644920,4479558951170266225448576537063611011513,27585295333006009325259093646643642,305740289611161949215212099532488085948,1051738754028333201691078,128386126751916298697,8451413137669663191098036682,1041729071504341245628881,121503834854666342867,126764681347112178132,123918058929422537174,4971874301383395579727426818519,8451413137669733559842214360,127161042247548441049,3367337155829698736964179202522,4617093809215845554568534138615925674460,90989004122520579011160741663113041916900956967389,567179788223030437131866354415374815,20402606563,1870148243940,41945271053836209382297112546185702,15122317612913127,567179788223030437167895151434338793,572681748354758171160969712155857387,3268289863133308068728265839084,70581075010332608579074835452400,70581073804653415921418541830641,225985960004830868458990729612585734642,20589403074207529472151292857833917951619998830137348595,15623750214062582,271179793743935201531046476141237637630,570978501337580469676931282294346239]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 12231795328473886528640873152331223339315242072144673687144026363220926920155651512992371625992262589002011928809541575289087879909179439629382933673715460143045784129537287536356234847544286833281922431915642314762497165388636631970307661109106014021639572110195699346799814872041047432674287464134558450286302790215046860238776813814956990920834705075123775809450328738547051071204288525244931755767992520742560151605048199708209524157528767858733466717638399755628930400978660870231943022796905661464427551428408252367970501254121044020149703411297833274150581591487502582563535924247676885482123715255464012410453361489273543746521727205970690180855808107154107186845801481388012537074487712197595419624286956593809175145586156955866401218199245167524958894565913985463107865015385954672885230317248667392733267566175119268868175428765418556735988947120349067308206138790735291426399091592115808796443521146197217632840543499591072701288725387514874871589620060034332761158331134515464816412697300077290079632885257697216972446600110331512432788514235046498334970583482839273029885733798956319061047692961151651063365966382204118786208900061495579228627954273327423061657163143851492527593124787943093381039619340126341087236376476074010526841009308647933918959082789586122756612260568447736566995666397307833634224821468811786222533388953572468860459138294434676807429251029470282224325487406521285433339745140622992745691383974788915584260212095954540093037592459884424533049771733492945759227775736678364235397478384657878733424528889422678577199219424980072522807138570954947550800662114713718522075135479852054594224530149924698238492006468939499716238608645511062263313172581418645610513625410945121511088912009090929331762097126101199805645920426131517714563114365365602893128720594830738663818373254665784580643720782838926505545939233110441718046393757469164499621719673557037487121018775667146729188078821401607773433930840331319108881572008376628128350126236493008481369930454295618933992384294237301903410614646065161148353403521170433390764086877106340615557092382834560499749973554086115776722494003640553663147438867926108092400908259072203457407780493042805250226062491981133028271730559851671917580737474754627055774891283306488175151879341582168688839379739455952241227644615921224999049031153169630982715912817541901976383475007844735622205956121316962677318538383377032268496381400345230196853220700775925305504294940806030265416970785578992760192471357430612079351038622319051036993443637918383102558399375106830802936880212295475206015335483114813770520133366375624900544040491658773357246562447962638166340598211812547841091581989832502513525469237158735755003761898393000886334355382745843380315025849995912701586004631655576452567662274586094081649074194493897486758579421812075651992012454579080569119474443990591706839469902676744015672134648158199839171736549196613915911396452566994656619962137730304771835740401973536953506567611223665580260706376237083587006307547720946105635808543203110798825370423386545157541187952951061703123145102766814990113056918102628662891549954535112255639309313920400511156986878388141063571154959127703521230354263131055756225590790616124184496070428619095385994082572250241322021633545778088745152047523785651248975947818323276400828710965299428196904119838506087184998855839426507721871693999882741995306738768988783108113986396400141182456744958240821251843739457098990091764409104669289108320682666)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [145237971456,8451637450203823439483310596,14730843690865158,86176731658,567179827857670369173255561948762638,147387617818,43893531317140859200334999466349085,15623756119839264,46710264355,148457951786,1038482426519775446143571,36997412994932236559293698757726811,1798197318236,1785849221725,142011306590,1845984662163,1038482372476579113144980,1845986103958,1857798705815,140938351266,117432079554097222307,271180036934751020713509114522490376870,305742804907268296669350351100885471912,69235813992069145159897552589482,36707436011432756142875011244777478044095147,2472506591202812736598844633292374482522629315072698,99063206587,4391787066999378865508989894490392203968,30506011840789485154589468643824323,64987088914085874998857036829382,8451637450203612328686883529,14836409692426954,233962301564917945434110957298710516454,2504638410930206115896554092240310257160936,568964071289020536602426634460353345208292660951908744126013988683576744595121659769029463006282413871876,4391785119888056914948629195554268746505,7879807271528807347859329806,779403795308765182658609002671296370255437951417652560665049771428760621850,779403673989005382328854440926159830301278270973784784040879525730854212414,36957490332997275141724112059820146973315913,128386078372599272270,36957490333646312249040965513386459014468441,547384156449872309738145639358894962,4510083166089605104242175311648628249461,4539326181996873253446059066974795830135,4553947689950507328048000944637879620472,4568569197904141402649942822300963410809,4583190705857775477251884699964047201146,15276268031677310,14735224557114241,954805833154606615597957,4575714142308998702820921643910,9833197860365142662722582444608522269206364668666198791055,305741993333568655955527711118776996752,36957532869591214473665751888778700026647455,4338039321449963725856814863264,3961699507091521129016755229603,4337971620718603565688125330340,274454940333379726998606763,37971137029051781328765050830295980,123918058931033346991,4912455596463784758257938600880,303467979844908465599124405,69235813992069145155497090159542,196735561082546016637584682889254310839,3644650234838908657026756776888,3723878398533908730527935632313,2069083619378608670623304015164262036444090,40891873363221060489675868710015931,37970849813664483375029323816407996,36997363477330665144080504037938109,24015403004543931401038843736167358,212686865177129277677183714539995567039,25962752021862809743218582783792064,3961659608259324778411347678145,4912437462133768681051288769474,4516285764802221305012859179971,321692972949234104031969997296585806788,3307908780684086572792720856005,190092179422203101527254319251832902599,2693854246634682870958395888584,236621000826574076888484617188686304201,3644650234838908665829292250058,3644650234838872628229737812939,3644650234838908665822849799116,332327446071478709594743429250420478925,4991683760158784831759117456334,3070166259093691435659924542415,288462110706147077643479683010251002832,4516285765982939033117443494865,4516266421989107470946063881170,4516285765982939033116906623955,4635142517454610866992379990996,4635142516864261006841076126677,4991675297235325671585865274326,273838817444890227954842297307277169623,4635142517454556817199781778392,3723878398533872701730916668377,4338039321449963725853593113562,4833217762395335503453114078171,3961620920271913868842934473692,3961659608259595000986596676573,3961659605898141536976525071326,4575694797429831507103957062623,4575714140242945341170752361440,4912455596463820787054957564897,4912455596463820795857494086626,4912455596463820795851050587107,3367337155829644687171580990436,27585315112239720600590357585597413,11107018054345552226680508951688139331301643240,10527187777519456040206032219439163946605876201,14735242274247658,1762224018411,1774036620268,1810011362285,1810548298734,1834173502447,1869611308016,1894310384625,44947780779418154409083135273931762,44785719597174923942692205560665075,44461379309302662587322272380752884,44785977091124784314196519618745333,45434994447018386152554990564086774,44786076203709068153779755927016439,578212002633638396551788109022761976,43486734183713736334517103643923449,38803245693227757678421519636638503999542266,2918428407213271075427887035313955492238331,356253467677403672176368504069425140732,146312369149,146312958974,43974601478815022497147538349888511]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3105893633928207957715402246973794864942417143388086876315692008394727721847455614482898785445057971647434672620607386113154791420446985408329288083219937466170071650976402879461915397242865236308942812861403424030139267838053007194271812982894274904443292326222676105579823647340646565132230313742484144185077548027227584132764132960708685627270060486090412121113138968180441631233710397690281901938541383746801205360814288610441587417400367068724646547760894561967632057841405957497886195743495481021987793651035884240833759068148068140326905093671413421330974616208424859469310815451091895986996716739583974802542547910560457198161374277268846779889415845857047292878900705192208124126760493229821827051560544494630920840625810875500669835906224227612539205318118913139162321968444624112195562710468941807019789682525034986566126078143338887412741406539799076508286158415984727455927087467847153416472524067173494918101876008465011319041127090230255491535733323553766004253517747542485473667436698775231236977834235513264207857189992474924733830725317879906636474064811131400308548857049359678230640473928212811081904657081562401099582724384899760045212755247230075206751359446204840306008213923648021453238201442926085817485968716885874443606093876756159368053176595038072681560111551683003038203404169362181793242065372677209967590702917002331271381811522648982630512458339440253917555500414446233658651473224931018948379326186992533864023731771900647890754647846248862662467880318306075077613380975923469579087050423957727832225956788766090435261084372812083495545555019806018581561730031760108302288512773007182292066325886978566740332686358665274346294289696167985521024142474914464894471072972573065213519690550275888164955932934227218746556487436730878472863006200621644458838904171427934530159074687627157650136053701770246481867382340706196922316379208172914065789153714299569496547492357958775489970696139150397122256929149784615648252993636880081706620183431478455708538176729741535902329969774476243436606335430566878495673495609855821598386240825053821507716951400633527288243170055320679657601053526404353986248968826932496935238129376294256386139968189849806191036462086610087036498195043773481952708378124309904978592135032166136156916609316863250077916819691116549475279397440582158381352412137691508062980025867956266946712447868174522089324539471832048762417321956815243415487631660773525139218193433936169431583513804613228547803408821590306866313285636469238578506549519902516436317215887402073379705271434912479285455891339976950955508982017477871203210129807686350855525968016485694722754527458075663835228656855210390617884687418445011341481259344389618528541581148755023734445228104840862656969038124094506016265449230068955435715841066909220700864227848192738958448056486258606831070719402153878186095946163224585349702037086514440949947341028839308560806109171214881232182392995958899356447761005559743043486249714131459003029551322645968502821940558610420903367599755729993767979042373984669787193383325218403624108954101801203832233904595616196951320846437472085524562453777176428690551634385502885948229633360611912797467869901848514047111718663065075299626395338416499905816644360148145279626357841132061747789869439343815841921095936053134492242113326827332524857082200180802941177236733526913160143400620725087552628633623371417247648184751113544182053938308216649315912196753532384713179509625759041836501888320931618)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [44217990394058842542234905365320704,44218069622222537542325996582736898,44218049870799285927118155486925828,44218168734806821381909232891008006,7883151592712914041070687244,139865723917,139865789454,139866051599,139866313744,2836760639152245844196677129530331121488914,42269690494910352269497032258491412,42269789607494636109080268566762518,138791064599,138791326744,138792244249,138791982106,138792113179,343618012935360884847644034714212701213,145238234143,145238496288,145238627361,145239807010,145240069155,43893095480028267547037878207058981,43893650181148394655126076870431785,142549750826,2891205817859595998350817066719414035321900,144160363565,147387094062,5437267208060006130627993769008,44542132587345121000604190248211506,148459918387,148458935348,148459852853,148461032502,148996068407,148996330552,148998165561,45029286778204909359192795416761403,140938810428,140940973117,142012093502,142014452799,142013404224,42918648374063510722972253082227778,125503519517135868996,125539552712201344070,126296249811261002824,126332283006326477897,69235813992955435547764557419596,124314472455802131535,127989809983096886352,8615846824533484254498002001,123125280256248845395,306680969643900299284082773380407430334061319253,306681002311007523753596387750067996978967581783,124710789224084608090,125539504332078912604,20718701016606833946124345307835436659950225722768987232,125503519518209741921,125539552713275216994,8424816474508384708024341608,127125013299914675306,127989761602974454891,8533633080181671171888518253,118296880485785015407,121467801658526995569,119053577583770801267,119089610778836276341,120710959421247788150,36456607317853687880333414295604730815157368,120674974607915553914,120711007802981028988,36483881088895393018638883059826694427579518,2463369306589456000296122675194262613427158792639616,2967424424514961720574726897470906058249347,2989202495997901782236382872346539223782534,3021869603222311874728866834659988972082313,304413576891686011279253352534727824527,3961699507091521096030601090193,4892646137836059539611008308370,36186334530543126292360011998663828,36186334530543126292342419812619414,25962128096456232452716146101064856,25962752021863695240988312292725914,25962752021863695186934120842269852,25962752021862809743218582783792286,38620203875945421084130078857467040,28234342353514140914921465812194466,26773998937976215624573411356120227,26773998937976510772478590708946084,212686864880023669134136164101726901413,36835133924361464179372770690438311,40729594281769365617581106337092777,3005520094411442905564027346306787143685294,2983742022928502843902371371431153978152112,3016409130152912936394855333744603726451890,3005541367739193020033206469144709516924084,2967408469316297797656129390274429104002231,362234994638955640049776236956856423610,2967432401262328468139465179081774431311037,2836744687442572381413774947629590805648576,343619473387689757902320179812118107331,343620122504025238450773837215376676038,3054520755248058044302753289776961766134985,352924069358184169012646829234080519372,2989207814126987973786964487987984642774223,3021877579969678622293605116270857345144018,1366734175297402195261932015607700364072148,212681753306747125441132805437084669143,164259753419671069405230984811251678990958349322576612922590,1323520501905384282896129816605029396532633093859616625988310244,528804409451703547040136027015582954,2381541227160701566647584386968103480880569019110637,271180036964486970131713954655714940142,1051738321682768973370614,568949567121120715546695577478731000,2899401805367812419418118308357232214305084668,1200322533848503397653905543565075848527577961305216261,568949567110239348999574283369944327,567164715056655078543100153860986122,7879802549162324478214116619,121467608145554380044,8151546701669182551683339534,8337787474496935696628675268062575897940900974667487089937,8615847119681389467405227285,291121621600943313329662244648699139352,32453915548341664379848678221157657,37676166691284854024909020172419562482013469,36711272118320581805234073728503995969934627,64551319513147369593760334845220,7965365632176601307259180326,30600755633355940208287539752824830126945647043871465400009338703879653777072024458548,294727666776302586936353454073241758413459920183,1051739150345117590459705,69917401535974198637174082311485,536331471165347983835383557687186751,233962301564954213651421278132505646400,20586999988186794760445453190219685738371541200657290561,1017796322570415821774348220733730021187127873902843202,33102714905885143372003351259256131,20581008925592790098432349174292162950700311183783728454,8533626586927744031986619719,20581015502350256088817641098981875265951014718755935560,300739710484288531277291737538220368965737846093,578198801471991740116335167114909007,2529137504543194253900765099581183598892506882872662,14273173908431348527363648321006372805963388249,40242836246231324307301269732037978,40242687687381390667784776989447516,2989207147565264664949718650439538203858272,317876188718921790901629088863432749535462856033,8424816769656296485252339042,568949567110239349576035035673367907,658560318515705160008296009703722559315198462221194597,4599141441807194467726730384687411336550,1404067682865635232410713504597366716720362813429361222193616233,22068053988433535958433386604139882,8369199393371902084001928555,2529138307680374873697477509778759247929756597982572,308777484748378656659952406049735256156385842541,529029348126754341461529853155186030,528967173823801500350312576574395760,124710547331526497650,1431544322677115259008456961412801578981584942654163607534540153,11503772783651721568368984636213019549090351500670175076025033430400,5709426375457708534737918261311408079726876037,6447102478173005367281075656265844211406556295871535797152287333998366434629000,1916619180667096994185319697409893800613257,508483306337283484641688057253082170585844537673288492989361626456375014420578738550580871730209742755228,24096770338326856064215435665479070,68632802117592830454775827593519167043575131938409781226828782373282994285030090184898500870858184098,2532103471449571842152537291445150277216094035685932717641170847739948521727962817209253198080215451110151198228965594546,21332300052440252241552830420122078134414242550391870902,212686864563096509901100008930368525751,69909257002875335211928843457979,35992595757355259388912373816960181220775356,35988392737945799721885320467704800186832325,21312110075286623830084768502434789685994844219047363056543309076080397617574895513317122743805941777408992857089095773303687384151229453301814774,69691379555961108270352457864695,8507248038050211569595913721,11728928908213854724060640320303375169982601715369454648804185576959]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 71632285720224083746421510787794962793961639575784548214955882559326881631394862156842035350241976709594682136823619680542425579253636757548629527079461527410410244894332070482109593986952604330302082763134648720474181719169437616640345945583301747212486616153952285415888189621928747715896544018623827926324992725887418462062906406258509181678567693514214884209518350428320867169024844802387406030568695783828884079259292115133809496913458797102793357032732095738980315906825052580604200486680177072897438852811965554135879084166113636487205948020804829947139486255606264221341536675339189239781459858509150758173913499921554400486426447098727472099568147924078950162799876105624854302062480755805577068100596979108840536687800601931481037000645993323240326023200281348159190875819158180840055290787380024686985994001950129472462993270657584382470838967567942759557958169964865703113613780673779418370227902453475801568358634654080898097817885560518774507580440647065062293553762314415774887883974816138977675698418193561736026544874697379469770734597348323488312673205244997175004598261566403682215105432084972301423728987308508003317343533142604657733950031613922793998146774222353578679809620721376556504978910489145677573106665703713302307673554981983240747028634716595516913885797078863734582724573838098692292625758533599157623666320983074828189258774889868150026139508299273639860374956327577103993461132206648910507215250133895541040474520107781274893228175492202140535617882854220544822479714177209631887161830884427399994874213376094329792090783843200881755986171443200553664569944384581124206333528082111103883752181312896930619670187227036641508862026452401057437198495674120635392295029713903360738998969901710650392708113052049865088504654289061511179314974792907976746410541934400490693287374903571996266898151522534664177397234243981202719322225923483946086851477165230576722424249209528807383430858229005308894413266011086988997329991908964926736798446455045999746696858777763098575098547798596801212980883303293696833137721609509062558387013153079344311427272273492228587580998548835097200555795279280262360449076501579988288291681585227594524351690496340576426093844511605566594504319717167382907314110088144428160408749590366490012034337705187777086092970791475536986693296624002554882201120731251989723170204418254587443198072094323569093356154096091139332994179419835450731098901387527307344966995139020908148732144644312059084555325620704042943908795456536600537987683727223318422995898896018006390097117897626857507036767361867106869121981698080396517119258797974514540717740836324169855541900815521760236665869991584683033111268012112533613153955406699134483263713464515425462787243883929349002980846418871008954742676921209398108356913359692202454788694885426804902703692698018478530694681346506418152130411562765821730962314743718883673292424713531205047440762930668260233236048389811628780174812095101332316133884757884875882629609799722133369424117234761596035514285263859190891157665765329521727363825143946753784309210756612920441721166022129920393102669765060318890865122667965736391952768526808484796972223850733612657075964196846510837491707218528392856306282817174352924580563148127282415734164776696601627824943792508551183331829301087241989516623780551859670490707464899935670817343999611249854737591908600808848658147934652220328734808764076365119718263747146128242603725140185206045877652042656071694915177747390146380186434019558702509124350542339848884242225462324686520321612)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [8507248038050141200851736097,1051739150345126180394556,6447142319150858910806483979152227451935440191783940480180316655767407848166985,29856974723800044138110248872810058,69243879716546714565540570273371,4571769440899307491801961232876536534787,764470114718925417639049411465877932136361441909352952699122066127201605390,62070716105625425371299811676401632151592350790196349241865432917037965617592816548141139512996763412,68560266232704719419555097450262,568964640277831013816945857177065243,329669314529093158654852810641228863260,7871567611459873001557228242113806001822019005800850102100,1222575028165264390092549942570717030241172423253667069881773468968684452412708289982813217960038839815226316614116979783036602107713767098914652,2529138307647707766473007996164389587363111691720541,4677450348870318467740678905837886707552,20721069747036223332440295699380724461462942212783183747,30506011845625926320801134388352900,37212347225488673046169250783704547504428934,20742991638114892530913587679169909719489148029179144658010135234368016873014303375451692534398815372739874407608155174442887,2510068968174556502761353917886132627806088,10750195229504924530900638385899874640948467597,29856974733472189069195587941078926,38803245693227757678422257308210083428472725,2553625111140436626084665867637398958872470,2967432401262328474184832146917868686907291,28559851377683448706738260313905052,11419293821338537216039977538843305991567021988,364890610667323539171432352405479233445,8315993670584956700441745319,43893660031469478900555529853540265,233962301564954213651349202958898173866,11391878473754190878179737733440393883357531764506799964237545346990,233962301564917945138746883735559313327,2571167273477693163697528082227698627611178368047024,309094662042184060027429178211518903443124117210913718199099225774716567650077726696885267614929405623400442334648246,212681753306744706851605794430307506103,175763269124606265225476406847616083291306840649128305166350010415729878175825986062697273854683418377475303413780743766344531579955815723665803286484,4605869383247481242424224089890371334749886261668392710833907819368901534285374691016724137196492375839578072,1439684375919863738066673307503406387821410919867017456157524895649421601612314912414102817493760546552055045990591435136259930383525868792875760973092844,11793894407910154909475193253572813106159972212004907699404568561111680839879858909693941134351485299998728297088116139611467505186236947952736449160491931646,38803245693227757678418715317175149080778751]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 5799109386919510483037761621316470232714091001007939529295344786461772253349319835573534636401568794538362728918073907670866061809867726958661196096131425461778255690131422067411026620909533485437948955749310634017576772150181193522826763666945293714455381919073517235158800838248914729193590596138216599766466836886079244261947266384503294061053056411880290281098016673387807803535726287307117762644256874690328085059006419233383796487678720356862622530533640883868198939460893745554366342148191824210636005351759597789790936543528841915095451307695120582704417987348820391246932726468347832605129862123293573353588313396496159389972333689402670703509653362313780716491396490797045505298148229581222046853304657432378749829280313559899245031737788385369411107457835075987613886722936485254896421690953173307782878133205413195086534588686313209749755987259246793637111996891340077812783121397687257668540784538626207576808689792627390303316559495293224344652657612313539817161645680506700351772747607408043797061809514477467615600449503555916361126538837458759071683132023906107632179397514921934224842259964825131909070970241576510461905819140158808188283175976031842712567659436875093663815829585198463790082289385946738849217345400728564746579182439183024599414658834660593192551352216210785192613781739892924791767760220976479608089848407788598469379636476677624813788087212089241081713122627091105892720683328064171915466386200960874970813832803022056976896271730751330573849050787798856634542494602225048173589929285276168027308733396625731496122907348816725674910390056331937323751138856458254263046581497668154859722346712099550505969936903259935674130783539861547166140997020032437497190682164697668302523298629699885693979253950034144762361208457598814355763995935559794022820469290356445768344083857697156044485664501287377532287282060327773488179490782249485001157775051296535777136661542535669554099045723699219685402744267892783725479185158036291779483149359125439672815698547767070942421995020031822222225960539967476311382834154391145547937891217096269283009611864034838961572660951310720379108786937118185013644244052415072308174553730338263047450607187953207761626810058062749275126950006540471759736871599557242688988783324385464259346588976402866571538668630218288416735624129582403880027107240620331127736559705831120907150717439352648495571121059122181691290074864705315666773631071473361724363117779432258885406424870311897878566914952701153170296739628185898678667137002122103807260861689263965596219417245816154992138616111008295119336085641619716041135136817477228940819245475233466984614399361000152089042225596981226430169414725595803224375743048995565060244604039433800808162506347963302174200034339994480897732897980151253465646806166377176241308403149163455221309970777571777407556668157286256654915892482218828149524915496374152250347109656636112455362394591760838475373457875254002600148315615204457235932458859953410710)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [27098418445551757512288463173425387,2918428407213271075427886747050593991694633,21156323104759404738303442394607165692144943684194819637814846514415065419083730145734725261806197464264521755239939473250611,2814918764644071367138012425930860350871860,64551319513147369593760334846261,7880733741073656191928867126,536106195751264281188677644730865978,359574915797101804759550279690024589627,21452402568541915057472907455529852988889504224861071461727787961315154392929688862904293681853015035071474918970734518879467364840679489690343760,313862054662939795986257278021062068255519807833,568949567121120715546695578284038490,40242836246230733993472114470328669,8151539913789796376506341727,36707063115356602951859854686460380541196640,36707063115356602951859854686460380541196641,2967429076082324603288062675563905038326114,302790669853554606822481183407379180788742461798,35536663516926800410136914683992423,757343214718162339792506092133307110483648857649289580,2603973855186771133314031906075828287262720789584238,11182308752472019236116221587476097565368596702496025221492,889033276969251199371915828103569751561429202558916986,297854806820655436610843467186213298317370802732861694327151794560,172542933827089199153941675035122707057816779292404940937605,52147901892213733762286232827527981344481267042234518534099815966401008343500593545,2482854356379633701165256825573220401912203,3021869602897763608088399082635996689439117,127005267681934993146106559814957214343329526738855391636783709159888039713027439125612537192960660415428270479,11182308758318382635477957915395671665306306704912591624592,49197885596603704851722121560138296196898985488972472169583258575538549001033408854682164737690726172900590225372263185971349795666942730801206906274288252528983016447515061,403029078807377550145307619820652922444996489125662492343754038645936092892423339353941813445364770290542355223493573924765522070215321769623609921513666768589515818083117275577,303082807224774321541270775560430262715,8025778064220671035633683398656850853044245859353588967210131974750440071588625593059468758627679768915300297488832965,13384320562916364603549338481125187725960501995806009579792550345580199213015143551247218309700065,32453885830527166342785341260569058,529029348126754341461529853155187171,50423419481451997271990577464382411759105924045978702478252526,778517124996782164443675897584080397159286237779823045350743804561646120813783514175831300948732147199937306580381334482303151750769709349866678480833074717480032767]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 865724468330258952200295677669690502115241964617023685286796088967944183633022781425978745262489671315000950749843709576825105763621866062659879896567611988528185304014011062029332677417532810460193992305908609063812403270595233011037905107200530269466966545497835090083735735381288028690656937584123820220005275380915271076747380843398727095658549096298092774176112980065791754449224218690326447903333822149883086885230269954659392966349000218870455231126023012967225224329927326737303473881112739173335043061754561195870037874962468543645712148510098276538990506256397073795979054058745904249395085726405103863613111216850170788154315609031558407157004414290906985182083377338143876483229825485567268225327563895928423796975479970973248117000032534108416006537988329580199626900971446254051162237696820479365155169030285914475247532607780626534280878314517871508316946698080448225262222249007142135783128764334441002032440109432928402622517947031567798079700160791372582854158992921349503636783928379841268804195310805992138240955389583065519474566833283674160454519315579322019043682934748791740635251044740080757518202264149805670450810124609794236339904155169545398893421732368298095493273346746673697666037919279090119216124742771372353293808754314019068706418733043730502331468887354584659328170831020729509918374351997290563381133519325823388045353064544855481972197355589511015752746552437158705187993258246067113823977041140401292193007128599111230474156964139788103389823057640734506246277472431558720322246667236494073653291074085165309629641101504064432988818770644306342037311383191894936787289721697450296633513382839721557052515072134536282949254810946579144083993758071947942216723567426218674745553072970370025584676712861243899032144162486997482746457747186036528189306359473581125485512318366983027600394635281563949236233610197645494505993023370646508155549552540777497874092672166024321831844342760930263475713225507761201745772027843111720832569307086678222534682750908701212237138501889278609100298413496620329565427413690146349880516686509576111336848521579876947567628503943926392170890067221274706835704372981863725733354666852050515922764654288194813581931006094321210026049731970881109232846086362843481402843508425188140109103956644050396852765106745968677487661278309962589988089271021767992064304040946868810863070878647733844767926065872602333716459612924154560465437700318413133514372506683230248244529103752608910400740488339522574661216097218899822552806168704750980874530560785248122196383764775298235433725081860984576890617825942135308019108614471920392589269910070822263061798106007292331938995009340172422563058845172026807629227321578093120502416759886600839277922355768943386755675147030312909572125042348138338870616184086185915068550340187801307417444962132232589388002401106210332997747068074762049609958087401259302332408069409955051748394967691309883222784711021796483769339659617141035099696588215018193573297)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [362231911494812392124038972763471190882,86177979235,8615837084598530557101808484,359574915797112685091926811352596945765,346273872986520110167428100701165329255,302790409756201349773060059964313515115591867241,314486245035466914080623892554693686035979105909333446018585893755845440643378474142392520557113182229301726220113629952624507344088308591,2529435344557651205417638598729455035971168517593970,305741019896759596738906630199072660344,20721134342739961807856332660203071829789325905876851577,123125231877737225082,658573107011887293368511523666604914882548658544057212,212686864563100137711684613937781185405,314450022875196908380546518103025291077337904403972375444516910159783124174735093401302120559929645542171107741658082370550475912269372289,2579126364886568313009732847462069710540891000675206,2603971892721193662619195489618246521875041853905801,8369199392813455730207988619,94768241548,196734181413226304626873256484921449357,575683870976151049188000574289317289903752181911661611360112659091891845029595111989385185009738091557611361837639855270632366,8369186406864074192477592497,2652194257680088484360275051481228035648885180430356083972339828951423786514115135852100733000016220880879029704052868704295720220244874206166,440732531599091720622580359339789276341898129852396726781355643762063407312534140596800311456063918015714679930294761278687255362758457323824501890122588706544486553427900472319]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 10367190496829786099140417343734344089511594158531149851202431989260325299157097368577659107509969100852863542304078207198272048080972119185845954720461980463797501993044446596396189903473208812160938035654402700784782859448875832984762885500322221596629417870808173284323964814119445136490659026627405882073046525977580285381651076019173576764957172401097714848988230543766860675871361502495309197619641929911737790341306936146076904074330939712761875775997556857300168775243010802880616300614872155281193157541941804154031093547295445124444333650701609051887239474723668782875404873293274764417879440318396172649767763079681367396318969122436684247544065798930072263177464082614685331087954638911691841748419408474595106163257486455800515787098539886898457925759973558922711997998156285253780679821386109112662056679082509913194047109528578670302022750402900356233452943052299339960619484579081063658380321829208259189256078229202700869244603714093417649101817714207401813692267594405514749589306083499134662847465833936779413522683520373132838219804915573943657205223880722701501889735574118591911826420464874269560356704773236070415125571340341702855587467819650071689693923677602367019736598919766146833356660045892340860856982508392383170079201536187965769392144601955356115654905817067457283159358393551089243706720274662835786031555692492634027313434216677952332195547770489595906305301269315424814312543794254537091980674280765783441739309686682095323415112438177268729905945467271400738467418845365163037784996986367508424101773740515897674237302764486385003399932031771939008616128257327557087763889884563231349999153358509210896896439960885003603120474085420121802885896113132935589046725960312792657932813001499315116681158985877002539745536774746757056136356826961348971950271658348712333079552089892574326383882041596543756667337305838747571859556061508276207513290631041082368001987926771342074896442677986228731294161574188979219159417116382155749759599006898991937881083438292888254391618956289942344737446378900919354789149440831216338185460287925312507027334605988251257244716754220942928694288519256247408497080768476029515636463580415325142168171157131663125481076364572825243863706090646635578168263900488825930974137932071582901013860615706494299644483659660097154921385190084140408573041533467637744075692008431813432647502207833432803757340017243195537233852014539815519624423839854514196916281042484195586859130390875672240943568903068911530598767055810467128236465718204834173951582316354038461759948292449531886252562272909402297138945791590353727784467346444665153535141594894866158295776587221463370786243138151538020849779538301063979131857439239952507036368768111468179900190276717567951975160875141010616353241365260538224056927893983882569273444081)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [38385012558007435105047182147074707667533207118670908148342023848973341830189471066091955212055587983770411047262380286350479583190181,127160998114320784550,8451637450203753070739135655,5496745160676468170803675405568,271177359656683338692977124710313368833,317621480109469743174500218491212055936811705270953205523154690720710204946254525046640985257639797247048386723361629109743328367667682614,302790409756199321462746027604720534849541217594,171016477228976841759180617838366397257465014099261,302790409756199321462746027604720534849541217601,50956115426719414766926802960424870823369547724704499546839402837329014948444085572,2463369306545899857330242542199544106758859063926085,960866083157786908860118726081225886270143510274710856,10883923475451589069374471280060589854799273292,306806014093868873568729236397474122205207633234,169727526873315184383614642499293652343704188973460224056670,37484091780545179706202213289532767,32453915545923812704590622852652384,567164715075998335477670298763926881,2814918762210033680031198650955681013374307,29035313444306339000112717354456417250977735434763038732199878847573255256374933490737956167024,1021435159162819506314306932672093030210531748199727642352165820784974984222297301340330419541876272668026,171722366824482680437020011688613551831261302560819136469671583317213251090557074277657170185215791768320745321509281715921100117291452578631142972809,53792953686140306779031189589268516499308674599189783284721675236158846347632510123816514193115427920063235196788315351118925138967120287912020326863310305424335467888876969,4660951427606772607620817892222388969810819668914178281908096967184413040635273330485035771780719852561112520,235587887043222293724234884737218616961903220548708493007035154601896307821831024518909296092749265,233962301564917945138728864939003321810,4866774341701915790569623827051602467614280817943215486530816159689292217186127313897206740006849603620898960488761988275566893449527744564901271636068826528344653058933670930206482231662429496524604935804064875025636858,467730360573202297649191113248589205948676425370203223210058248310715597659647]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 17492845359479187715183679481931789824727730408542152423452159898504289714227186661518712879934933497032040470444931468819198099169101878657496282172908920896108373942386464708962260935186885548581501138045699361785305069320906830610664471582843599997244820431548997756617661951008363496994321840052882298570041619524507707597628173219823300438498452785221928966060539911838043199018355464866154517331420860888260446873997163218506786725193393504909806477604457117775797099317459393127154933797958251895347624782746232183210498655887968053633882936349734124910428572846364002296916181036456730173157878959546808383552338561048860755264582621341566129026700743842263517429598138366241348395248907231960929174704975693226482424593930972753425148411805041551833227399174978954057122449824453315001238236300068662177271467426434490980975145480817851916534170813497297309543203790338553106660729089828615484612436034946522919277224562474512040422143234539547873101371982172438870365959466837430476442888632628037473284816550814191233520532847212768038954655254513280196968328511579447797818113386236460971477868461758128895966597074043414311186500986749665127136161589058977611454226741459436376125736512986527740833428516798842809977540891599274398826460986301264346655256314060737521076418893180891806393741255518570860451479308505339848016374429404309477177601107743242507558433188173431783967687439498843798434561509398710616516492272000885932365277501108031373465777370010577221809384787544929356526829168246455957057879051967609798789587171757588698992053995545683773587963845645502424452418261303551253442674062861203196406789415430373189292482620292670996815968367321977545805081816099544746248767320889261749036568358779885554003445592258903762696078309064066915734223655578577907678785015310480025371372823274815749076188322859093631889197366179147652178476509267401822375496268585003131769394411282894375075945912059657940715751030779112974788400313160483859937257048605604166063211111448496039161410445386703008707455628994116658187390970783058667317806863621229775460467303156582135094222759890241811668382957348496145662740746729527529584397602040230639282348000155805111123922995011125070689158813639954092180935480400760176798137577300960955047186335214496270987585355264146885374786759578034761675985149654582170265174961319056970664411751430770978865991625871144310788771198463445768755189519694006579624476011656856459084062516566457151338576118855956123295807513574181161468224223177642171937440497283991067575872552463814932261797852264312414061358878491603223842609287766709122092349038155882612013819953406367895599145421045168215631447302125194162215739960338106830993067920172643155315386017497806504327682026725266962610406113675075213682394136908688781999191155043850404174855933584)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [29856974723800339592255804840255006,362233209569035489492563294073741778662,528804429267223776993679060678844287,308768962809821606156657475602095009107030417283,278528698444983048936386164960526919634233674670891431992698334159713117064290500365524953,506645168873467288395621843258902614656257819259738896032554023442891927298016,21726775358915301511405778705580853970222386171586498755862876638490776375058400416900816453714820593618985238342737717695789198619065047993917425,168599610155237890183862899087311024784560796979533092855797,174589280682623754459182043554693425085466642309403683207234388691697660784784634775202660500493335710211635907904097759594195865039278082342887989247]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 574889113260728547907478761435654909011915143804586946536373944682282405680516916810818157734199001446704206637835859872656600416822604423520021573611108510743009256316713635484452109850769335380780890139650230543852781596975327421909885006588018259308672765695660852925393279922278568816696300399233128660898211917996306748538762446759146158610224206781823652815148014706800506839073260185085556751136098098071677313106043735111521912796652701118808757579286512032532537644372233959743494162207501048544998430979903103374114204824534929483283156979834372480451448542148571188644617225746058663554421820862762540247721694683047427790670059558529255595712244792127029812932499663182021111237690244834719932025918540788752640357940994672663911715353719906406518952254711397135191092887714712137207722762890013420648292234611316528960457441293751677011124898349237642271779913395337760110388482195597534478884945925529925333527878565347176524444459229973098172359048876346886081553988892278398561466664942320958409559859397013602048080712469321441083147763768908454105172786826578218665033588737355980833093796736685808400330461233117151709443750159666636810051980770262016370171739840675770863796337256818852757128331149152233353319166312536296318388251737102757655168102024468264064348929173956893584470456931986322600400927464344112582453741547570911215650510620494036608492124757521624599956553654341398934413950008870522581119480318947678676548655270579182158659617474338132509440778255835661619824758559620315848405258715252312860916648498005945816142922224430322865985948572113117877382162565498914260390984742770971025491610484630693185491980983038884752497133127625406347184240837996804269029754250782376512668773717376060940216721088243864407391277609782334374681223341467126878097009011615063847006074430230240633765555388660087241357632163669721446574840064285131633017359572028801121641054565175752630364222166007879201901192311739316957136637514357541943948720991801810063620284499871949779846185693270215561866592599785850099702623818428638058193631938944728194269436611409211110333473626978476549320731255604717351411467930695116320832074576079772415309070696981555855710913997134500859186836858052269538594941618696127040340272646905417582889763208535897601828707742935242832104548862005274902123162508150164071769315504931629025283085490600670553553748551122107590292120698021523517433609230333363996285931985568830319168240655104476817851028394638119810632911272883995780501150671684449930048776054801069498203001715471196961071068954565743545134312523871630747394499280976456645739346207785700390899141044232180426749740940331236656677628220733558026234096531173327423788573484471114940999474851502803163023406913399474759786383179826228886675440636789128)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [80390663881311664796666471794736194827880965710042,109484816913102359272953600990906628200285717767306095311561014,38385012558007435105047182147074707667533235638170558911066816219625996206719923303383036394729319842712439023700988909553368564867386,2652194257680088484360275051481228035648885180230107299354754508726890501560719627920238761482313005896777540567754323826215907775479640334666,2814918764644101077698955275057457929855316,308768962958695141654769240839640405331096478037,38385012558007435105047182147074707667533207118671697379816096690774397880470732787932119593103632087624868036336234161984201281347944,2814898161285816289026058168223756855517545,2918428407213271075424344846087652191412589,20718694437217847327953931712471406205826003347183870408,1416321254583473404954099873476241668390412120961202416460423760281896550639486228311193842900376203904586917158115579567235818286847867016648731633230335]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 13488394267555383444607520168630807713129442784193778649707252289137995062996522506939875949239352477844954700889243192502551503478129717695685609380660977930009722398796262069119177251643515828948698961610281723614651591906210597500927010497801469469767290020375358450690826093792009787475527346010910872067589198615156326158212090768757938389784919469948080457595990199297364762706970199025525290088092851388918365982981741913687105307823927898510545062088018254125381154900535251554145626342400304049008872064845701920676968768917632722184160369660919905899897653433769096406426406148819497921093673023260558665827189059218712520596059428965229917489393248192840934849758761192155783577715907044225847104575215885363603271373315680309802688134697751444168061048435138088056340233561332356442814234156299383358676485678249158379340745560229303886311346687712923766875931270923362758465926114568386180725883230737211086735942152504247269509095569380752224291764842336852122655999045720226898965566048395286793113555195724196295501940128988827843054459363518305942286309399384292885645067454039840491429373397073039263161271280366266362847603588065127007156989998534273993249819109524986150448308061751157058876042773490442955738377605479651253190087667116029242910717043133063767712541469471592308503962411017331680726963046428392567902887572115691760770365975807858926244803485739833264420550384550597032033498304763191090722867190279910114358155092593113373720704226925814578659470594395714339876623174106087629515188051962918329894220610820666568210892672648572952997425464804301731432144809217510772756720823389378814976539092136417504173757489576400655111150958207190693724602449048267636253054375387106660499031020588468458752737412542305378189269836323029408618066605985853636066480719965260634225301926230287368331534448598899214943080894800385734702690988178140961560921605143208580997191970342964148110116953559708845137300220433180613070121485765204007545083930837671207072549180050692172539152182514107637329992965120219404668839823907771292020011295620927644962797625032932946401123702977793893183186069795012345868859915285347552160498728690448119468963743757186210682935989096145089076908451145333281988180091784328374576921678194924544592905743571456980645407953095491246672121440505661041079468212030478446930373563374791848869329312556999142036001747447588522229696604865645180944757666834149770595441687373267070543707615338401720563458478491523381155733846097038084180750863743350356448539265563119252713864324936809470707895590776419541432283860934530617032765063559194727343908829356744429421019946131902901136300912804274045128877418321027444351888535551191390975370871148292050664983064603258004265071120262337963168366280443513214572873585556116602606924426836471782370239197591317582627985151849263664988762497456690581)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2510084923373220425679951425082609582055957,4762839507845090441043830637332789536460440742156345337519171650210880886672276407838941703256649427722559061855953139806268138008,2480176932252463298390207553230790958544143329108545,24309140885626566414948164072607541318466511442,1682912857513565686499331443030495988740290562598795535918391001112702660102471536694857842477075551376015216595355701720622703930995750763340377,4823762425928799751923239152121089715458432946134901797723537339152177850627107619208443235836565505127307595878642758942806090330,39017181248267041423132218367253012538842929005789305953534330275488576565558025280113728648218390768190051575283495772659566537450075,2582558972748950773718681932935445030779412070824562944069195131154182790415494402555508454810325629383038062566798631526,571981259554735349193918438956820797890922671079393958513165447316226850066005590162172081036973563043776932911180123169989224,575617067383081716488153973151001038609978896835697505219231015690236081917805302564210621694391997110438684577317751640662633,2744207168724452118981776836178777470575210,356253467677401254324134727081488982635,3307912407904249249048401257068,32453885830527166577005508574847597,9813313462074177831624325170201833363219522158,20652850136976803530162027312281346662580093836519907952,126764632968600560241,37159860460410890048736981510365810,219332599299928963838092604476573721203,219332599299928964133240509655926547060,1017796328190263517451947214265233930009062609401258618,64483881953896301445110060851645995054836376600613647536726651,528804409451706941114944800006709884,24621389435347596529836554104179475899935203966,323717216611321143673678595006383785658340167219040495307608781843864689865784602402439351185465714502227001508276181456186265935022236289,39143768241717267648249938454001102347245173603175579688747044907526152962415176144421765699872716407262836775429906684171042989122181,24544285400310728186863574492182280533025042999598573793065663729609554198435256900687266141584342779365460452957654574277259,323717216609967135856220983959539172921309746057515376864210696575398994253584767859452841096435766837721884719045655259720333796388741776,39516261793291531050004563042121218796742506063751978626984957100603629609012778153916524753567260604542300529399208586660841183617684,4762839507845090441194192449158810745353395406057321015942670784270279241454628195013133565537209689924838916779531378502322463381,300276667751432574014834701894781375013867213532950732588023176384779388185192019339166133351172754305318727797718722004949000942365287066,4824311515593331653465122518343796298906736226411537812589657633932654275925217572231584854079012556010130468341663660543609774748,39520683443632312247940401746248256192641422542400824745271281773361298756981557644188629293413691508926863594694905798282751605056291,212686864880023667805880516603068523460,323717216609965896235050394699169521246772147415116740032101235308355005226849102366435794736691629294653319119520806243305491844888110044,323717216609965896235050394699169521246498674247510158528168521687301797434217515817477140942199045563808326733603824920955307165225165791,177965863933303729868975026788397726769562296094249838952591403837073223184554530962843907768224349023506330794295219248000164029094637230173659964398,32453885830527019003052918898435055,319628970602764648576181159713914998226230308119477840307305551354552322333402332237402208000404007093429392263266590182004266107668636658,73219146825715292358620388533013807809862175409226736701594272395411489035425583989506228718677446932674537267381374435713591979890230567254788443498980112344573730354651524668747071904352264121320623441423999999]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 6617945310294123025458598309936260837791558208566325605579888357314869072398896904204429304232761731930026098740892626634612666672097683538502132741319166177082485814639500672294482375380293317512834241002145455992014625676299005606324816740687328965173105114576254882529193876880962047549261633609077484028441444699564264682196529910254202907739470133052017594995779295279424853973443907471794495038867667556970305912643923777742482813750029222491982730340143250040176226382076886656086109370497308802914758862992345292330247544061662158661705466684305607667484271156268987857283876529316320038969015456725221761804248377356417559133559257612672191421325278610077020772864433446241439425070171764501760866827890218754860167088745416146916025801162797400889101626051138125515206475550435846440514019478033503870769160156175396246370043459317210040256527538965662456999050485277373800349526409000440932849714856450499389423760331465317639906982191124142009469593532384248078644437925578440662522067137583496719315736887784826859107431015680054187647226567594854079979523627838097650391267930375579240906430744174966575920211180087883843107767558679200646548222182893219777163567288549497641799233116078622352482457695303138439714500559890074234345058374681040022604767772754462993699213704302578253825283384408458552377705615032326567096929119532990949106317121499252835836131593727866027936493588218339667247472405408133519135225223226059144756858656295653033834513617640748636205625991192032235610960385685242814218251090159816935998253028530000534764393452994303770431607837040120017039605359947483269859785161169564092486468193661447582399247175664577136587125789425847013261368473042591201748698682327821404236377637367349362113980608796707851481357985991532525559692105548247205594522790022056457011555209433869082828556319685652558318804234218830854402773005573264340907623395670215127635076124551428343604627938333650522818100949125663186298573482777086107851584166553131726203523671103065403695350219435963303168341083944090089938645293931968284123001484561136517148756584527521378008809991979901088677559065693345403719161291373020705327060071227136672014525425086703522735349456946939034160044755558535001220422272364371978418185953790491448714164210323880823905519675849537414368153427760994634542814507237138017091435048949118273000082498237162827407701191791781553596035535354731240658186344789985933907650328041019981804984104423573242371452419668728139549957618785090887430731557892820095083730621216753904948725338443943011572203493583260064492098261310261513771894577643678440698493470109697418590621486628377063782787001101174341693117940359491568863348970369299872862481904838811790452823439885917796005148160378453476506163224707259204201923507870852612381744992972501977463631497556804683834612871770701501747772768805889046425739328610044086041316626258128484368053916355173380929543859913112799342807559248638531984319386271096369746718656048763721737369983576984152)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [4823762425928799751923239152121089715458432946134901797723537339152174837618274633601676594657642365447427866748029416206239901021,4716808858626287850601610870603851623382515695668744810693035441267142193187679995813616436827410802987872694879561294001565967712,4823762425928799751923239152121089715458432946134901797723537339152172627906818289506012424050597201395745567124433205216531293692,212686864563100137416446630164515628542,4777731776709997161481019385392151802413101471250732967863192138218523244629821211485733169214908745999488033558363959459655558655]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 498674556077358979816803424887672760694384734441356280805460177548867053912570174706625991169369418780823184251033925817926615373390652801017009822795343636126950729748262096176209964273504436793743716682465229181199700995709563181557023779393487455665312069080033514881601039188708936770618593628855544246462252557662196936785801699608147538237579745794367789272489744955359761857119551744248994010167921349368631596758486746134784466424632493547820460875791670961924934744046925003380712432657274792917918279841524103171234525129497281794105315675618092868086083701810694013367148791946889740697891023756432341814871734138069028770284046490900351789169082735241391668794827082059255983224262816431007313970348317533417863201431313261492212200415845745784339894736587906245669834612319645006284326310199979264369271941670274720665733304671468936418985901231686080272600742486042722054144534662942293100946096202549585357651627732182801001106350479652084082103140004574798886061067302011918368403245098512717541924328949704875063419567709407624410685916319879710076198408195916629508597460994468507161953393455492694636866133651079200252911406750159503156373518351152097378115590673965890237804298633668588400111829163785867870561242773800798422749665102432780251391780811120649178964863884164463486555330682471916221191413370126879374531331470017091617631135085760737795622496097019003675424123349438609732885467724804628260110559686083417798332106444745641830509596745718806122398593703093307054180783446067673924651292775876938602282600719275492912576718252937901896244230066913874525746939372067169512541317350563442251098963507075611586841377204964153393827937117216322856076237682540526182550475929334069336348689668283472429088344392477291301587021678672718111344404903932619400273108660592253867575379523586397574344971351692881882417227167342198280126341891267777851788804635504868557947819565068211045340923805815954723680142334645421232726470942595256116978165996897668750185989122528502141498753192374491506526124544383062632164502204785826643328649694454679876712830878600682216875506318243370839309371009381591475841044557478351416734080673764114936152406786881358464710763712360412760864921615913389912352531242108717058639865227077860398981497632492785299590575422378350650142791696066757748019950959831817865480199560687494199756077335840527813430391051672728982243145770393321445310570252411658743229875646501233190067326530571322260480735584580058449682943536345863257059104958512950720870352141430420241725584139603250269595169389318934943932475425175512574265500247150783290262965448133973302725105135960263992334294697597928214216244223249922891564175290092312574774929079934422355728567738688450837382115956263653372845008693381898656265602232811926454223439888295717140825956)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2582558972748950773718681465655679395519144549633527123077205047239198787198186927116704009912829398636706528662397232679]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 40 s11 9728 (Replay.Compact.unpack 40 9728 56252558412111028132836536731544576722462880474689164373356151007986332166041477419265329219784271261633818703505628485503978460191162480180721447579609152589608038667221460863721205487688540322104057065377403055714453290223608)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 119410619875607285119188979432685041911004948702857476544271018476716274221672 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))) 9767
  rw [show get s12 9767 = 119410619875607285119188979432685041911004948702857476544271018476716274221672 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 119410619875607285119188979432685041911004948702857476544271018476716274221672)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b15 : f 15 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b24 : f 24 = false)
    (b26 : f 26 = true)
    (b28 : f 28 = false)
    (b29 : f 29 = false)
    (b32 : f 32 = true)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b53 : f 53 = false)
    (b61 : f 61 = true)
    (b64 : f 64 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b117 : f 117 = false)
    (b125 : f 125 = true)
    (b128 : f 128 = false)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 119410619875607285119188979432685041911004948702857476544271018476716274221672 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (119410619875607285119188979432685041911004948702857476544271018476716274221672 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=31 ∨ z.val=41 ∨ z.val=45 ∨ z.val=48 ∨ z.val=53 ∨ z.val=56 ∨ z.val=58 ∨ z.val=65 ∨ z.val=99 ∨ z.val=103 ∨ z.val=106 ∨ z.val=123 ∨ z.val=128 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=224 ∨ z.val=227 ∨ z.val=234 ∨ z.val=251 ∨ z.val=256 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b15,b20,b22,b24,b26,b28,b29,b32,b49,b51,b53,b61,b64,b65,b76,b77,b86,b90,b102,b112,b113,b117,b125,b128] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have b20 : plus l z d 20 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j15.mpr trivial)
  have b22 : plus l z d 22 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 0) (portPin (p:=z) (d:=d) (t:=l) hp 21 0 ins (by decide))
  have b24 : plus l z d 24 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ (∃ i,(z i).2.val=23 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j14.mp (eq.mp a))
  have b26 : plus l z d 26 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 25 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 25 0) (portPin (p:=z) (d:=d) (t:=l) hp 25 0 ins (by decide))
  have b28 : plus l z d 28 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 28 = true ↔ (∃ i,(z i).2.val=27 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 27 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
  have b32 : plus l z d 32 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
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
  have b53 : plus l z d 53 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 53 = true ↔ (∃ i,(z i).2.val=52 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j17.mp (eq.mp a))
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
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ (∃ i,(z i).2.val=52 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j16.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b15 b20 b22 b24 b26 b28 b29 b32 b49 b51 b53 b61 b64 b65 b76 b77 b86 b90 b102 b112 b113 b117 b125 b128
