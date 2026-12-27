import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130303738617901)) (leaf 58203051)) (.fork (.fork (leaf 4522493) (leaf 1188499817268455153417691201632)) (leaf 14844950634499))) (.fork (.fork (.fork (leaf 4260143) (leaf 653673445696395303623195672580)) (leaf 437468783299)) (.fork (leaf 55401045) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 138004481400955)) (leaf 45099130993)) (.fork (leaf 54139323) (leaf 65427854778423))) (.fork (.fork (.fork (leaf 4424089) (leaf 931005867408065628105368862776)) (leaf 464315605771)) (.fork (leaf 56515293) (leaf 118209782161559))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,(monoC true 30 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 20, 68] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 134702322327605)) (leaf 40132468775)) (.fork (.fork (leaf 53025075) (leaf 2163392811492445440261135065858036871672676356)) (leaf 44535120011273))) (.fork (.fork (.fork (leaf 4358523) (leaf 792339658304644129070137081888)) (leaf 452368769771)) (.fork (leaf 55958169) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 140203907735727)) (leaf 51809779796)) (.fork (leaf 54712833) (leaf 70926621089857))) (.fork (.fork (.fork (leaf 4465183) (leaf 1079557465668652625655670014100)) (leaf 473577759523)) (.fork (leaf 57252663) (leaf 124801482793059))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bothC h 18 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 2 (by decide)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(incC true 28 56 8 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 132506789388457)) (leaf 58384753)) (.fork (.fork (leaf 5014110) (leaf 1242968575345848894931856703606)) (leaf 35737953558581))) (.fork (.fork (.fork (leaf 4292977) (leaf 742796666782183246296282071052)) (leaf 443509318355)) (.fork (leaf 55630449) (leaf 96210421899303)))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 139105066262651)) (leaf 47380054034)) (.fork (leaf 54483429) (leaf 68725718556701))) (.fork (.fork (.fork (leaf 4440493) (leaf 1005271996146404660473263865878)) (leaf 467805692693)) (.fork (leaf 56875785) (leaf 122609976533143))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,(endC h 55 true (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 137997233135739)) (leaf 42817151055)) (.fork (leaf 53582199) (leaf 56630687948871))) (.fork (.fork (.fork (leaf 4407743) (leaf 851768033450251791294456725528)) (leaf 455858856691)) (.fork (leaf 56187573) (leaf 105015105675311)))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 141303956300021)) (leaf 54494462076)) (.fork (leaf 55040553) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4497955) (leaf 1138971334737397541162416439372)) (leaf 476799378221)) (.fork (leaf 57809787) (leaf 124808194449539))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 131404458745903)) (leaf 58384685)) (.fork (.fork (leaf 4555177) (leaf 1228113899115946189564484649072)) (leaf 29140078338053))) (.fork (.fork (.fork (leaf 4276489) (leaf 688339998553290462583100424198)) (leaf 440690401997)) (.fork (leaf 55466589) (leaf 87421577519247)))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 139100905971885)) (leaf 46440415236)) (.fork (leaf 54319569) (leaf 66528305913909))) (.fork (.fork (.fork (leaf 4424177) (leaf 945862961526514563876414799934)) (leaf 464852542219)) (.fork (leaf 56695539) (leaf 120409073868827))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(monoC true 15 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 136904835899561)) (leaf 41877512257)) (.fork (leaf 53385567) (leaf 52232641372183))) (.fork (.fork (.fork (leaf 4407703) (leaf 836910939368709852820780105746)) (leaf 452905706219)) (.fork (leaf 56122029) (leaf 101716973658265)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 140204578791547)) (leaf 53286355050)) (.fork (leaf 54876693) (leaf 70926889607277))) (.fork (.fork (.fork (leaf 4489627) (leaf 1124119076801887445271303995462)) (leaf 475188568873)) (.fork (leaf 57613155) (leaf 124806046703747))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(monoC true 4 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 14 28 8 (by decide +kernel))⟩,⟨(monoC true 19 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(incC true 29 59 9 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 133605898084451)) (leaf 38118957065)) (.fork (.fork (leaf 5218380) (leaf 1252872095844639916863203786938)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4309361) (leaf 767577834835439091427274178582)) (leaf 450892194535)) (.fork (leaf 55794309) (leaf 96214716899371)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 139105067229307)) (leaf 49796268086)) (.fork (leaf 54548973) (leaf 69823350956079))) (.fork (.fork (.fork (leaf 4440573) (leaf 1049828770395719859609753681960)) (leaf 470893077275)) (.fork (leaf 57072417) (leaf 123709622509721))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 13 26 4 (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 138003407790235)) (leaf 43891023967)) (.fork (leaf 53942691) (leaf 62129454243913))) (.fork (.fork (.fork (leaf 4407791) (leaf 901291679798411096616602468428)) (leaf 461496689413)) (.fork (leaf 56351433) (leaf 110512261243017)))) (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 141304358985967)) (leaf 434515632827)) (.fork (leaf 55220799) (leaf 85214097530899))) (.fork (.fork (.fork (leaf 4506097) (leaf 1183547452574598831010953281630)) (leaf 7147429601283)) (.fork (leaf 58006419) (leaf 128108474212521))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 130304812884013)) (leaf 58383297)) (.fork (.fork (leaf 4538755) (leaf 1223161534459014884902752075886)) (leaf 23641312026627))) (.fork (.fork (.fork (leaf 4260209) (leaf 653673446877058986333161201670)) (leaf 440421933773)) (.fork (leaf 55433817) (leaf 85218258296859)))) (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 138005018271867)) (leaf 45636067449)) (.fork (leaf 54172095) (leaf 66524816023605))) (.fork (.fork (.fork (leaf 4424137) (leaf 935920755438411884356153589818)) (leaf 464584073995)) (.fork (leaf 56548065) (leaf 120406925860891))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 136904298930329)) (leaf 41206341687)) (.fork (leaf 53205321) (leaf 48934106488855))) (.fork (.fork (.fork (leaf 4407683) (leaf 792339658304644129070137147440)) (leaf 452637237995)) (.fork (leaf 55990941) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 140204578398331)) (leaf 52212482138)) (.fork (leaf 54843921) (leaf 70926889590849))) (.fork (.fork (.fork (leaf 4473257) (leaf 1084509830362490931464203714614)) (leaf 473846227747)) (.fork (leaf 57285435) (leaf 124802288115811))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 35, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 132507191861423)) (leaf 58384765)) (.fork (.fork (leaf 5021748) (leaf 1247920940039696207939779362936)) (leaf 35738356146207))) (.fork (.fork (.fork (leaf 4309265) (leaf 747768374289135386171611070478)) (leaf 443777786579)) (.fork (leaf 55761537) (leaf 96211495673899)))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 139105067032699)) (leaf 48185458718)) (.fork (leaf 54516201) (leaf 68727597867061))) (.fork (.fork (.fork (leaf 4440525) (leaf 1010224360840251973481320742936)) (leaf 470624609051)) (.fork (leaf 56908557) (leaf 123709085556937))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,(endC h 61 true (by decide))⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel))⟩,(incC true 8 16 6 (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 657) (leaf 138001394393243)) (leaf 43354087511)) (.fork (leaf 53762445) (leaf 57731273482279))) (.fork (.fork (.fork (leaf 4407759) (leaf 866625127531766708720460480542)) (leaf 457201197817)) (.fork (leaf 56318661) (leaf 105015642808479)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 141304358904033)) (leaf 432904823479)) (.fork (leaf 55073325) (leaf 72019286777859))) (.fork (.fork (.fork (leaf 4506057) (leaf 1138976170883411369896697167948)) (leaf 478275953455)) (.fork (leaf 57842559) (leaf 125909316690019))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 1 2 2 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 132506252353741)) (leaf 58384695)) (.fork (.fork (leaf 4563499) (leaf 1238016210762704572061983604852)) (leaf 35736342749201))) (.fork (.fork (.fork (leaf 4276601) (leaf 698225385127853240133640929290)) (leaf 442166977231)) (.fork (leaf 55597677) (leaf 95115071037483)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 139104127393965)) (leaf 46843117578)) (.fork (leaf 54352341) (leaf 67626072694811))) (.fork (.fork (.fork (leaf 4424193) (leaf 955748349207967563039883952259)) (leaf 467537224469)) (.fork (leaf 56728311) (leaf 122606218076311))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,(incC true 7 14 5 (by decide +kernel))⟩,⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 137997098901595)) (leaf 42414448713)) (.fork (leaf 53418339) (leaf 52232775720983))) (.fork (.fork (.fork (leaf 4407727) (leaf 841863304062557165278745624596)) (leaf 455590388467)) (.fork (leaf 56154801) (leaf 103915459813421)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 140204713140347)) (leaf 53823291506)) (.fork (leaf 54909465) (leaf 70927023743087))) (.fork (.fork (.fork (leaf 4489713) (leaf 1129071441495734758279226654792)) (leaf 475457037097)) (.fork (leaf 57645927) (leaf 124807791796355))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 133606435217507)) (leaf 39058595863)) (.fork (.fork (leaf 52822711) (leaf 1262776220732490710621275799678)) (leaf 44531361898505))) (.fork (.fork (.fork (leaf 4334095) (leaf 792339655980340863884071403552)) (leaf 451160662759)) (.fork (leaf 55827081) (leaf 99509359501349)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 140200551833775)) (leaf 50601672770)) (.fork (leaf 54680061) (leaf 70926084153425))) (.fork (.fork (.fork (leaf 4456905) (leaf 1059748007188411278803332268172)) (leaf 472235418401)) (.fork (leaf 57105189) (leaf 124801482776611))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 18, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 138003542139035)) (leaf 44562194537)) (.fork (leaf 53975463) (leaf 62129856946257))) (.fork (.fork (.fork (leaf 4407803) (leaf 911196409186092210184163819568)) (leaf 461765157637)) (.fork (leaf 56482521) (leaf 117111747322053)))) (.fork (.fork (.fork (.fork (leaf 4260105) (leaf 7194383321030331514884)) (leaf 436126442177)) (.fork (leaf 55253571) (leaf 85214231748627))) (.fork (.fork (.fork (leaf 4522465) (leaf 1188499817268446144018875940960)) (leaf 14844279480323)) (.fork (leaf 58039191) (leaf 129207851573347))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 130303738880045)) (leaf 58219437)) (.fork (.fork (leaf 4530727) (leaf 1193447346517305449837751713954)) (leaf 17044242358287))) (.fork (.fork (.fork (leaf 4260161) (leaf 653673446877058986332691415044)) (leaf 437603017411)) (.fork (leaf 55417431) (leaf 85218258280467)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 138004481663099)) (leaf 45501833335)) (.fork (leaf 54155709) (leaf 65428391780451))) (.fork (.fork (.fork (leaf 4424105) (leaf 931005867666333555936184696888)) (leaf 464449839883)) (.fork (leaf 56531679) (leaf 118211393167559))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩,(monoC true 30 11 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 135804116066455)) (leaf 40669405231)) (.fork (leaf 53188935) (leaf 48933703852041))) (.fork (.fork (.fork (leaf 4366867) (leaf 792339658304644129070137147424)) (leaf 452503003883)) (.fork (leaf 55974555) (leaf 99517413531813)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 140204577906811)) (leaf 51944013910)) (.fork (leaf 54729219) (leaf 70926889525313))) (.fork (.fork (.fork (leaf 4473219) (leaf 1084492905179650891422031331382)) (leaf 473711993635)) (.fork (leaf 57269049) (leaf 124801751244899))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 132507057627309)) (leaf 58384761)) (.fork (.fork (leaf 5014111) (leaf 1247918824308831417896466317432)) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4301323) (leaf 747749031476021552104815771662)) (leaf 443643552467)) (.fork (leaf 55646835) (leaf 96211495673871)))) (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 139105066770555)) (leaf 48051224604)) (.fork (leaf 54499815) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 4440501) (leaf 1010224360840220446634527490072)) (leaf 470490374939)) (.fork (leaf 56892171) (leaf 123705863954585))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,(endC h 59 true (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨(monoC true 16 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 138001260109979)) (leaf 42951385169)) (.fork (leaf 53598585) (leaf 57729796874249))) (.fork (.fork (.fork (leaf 4407751) (leaf 861672762837928402911926845516)) (leaf 457066963705)) (.fork (leaf 56302275) (leaf 105015105871919)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 141304224751841)) (leaf 54628696190)) (.fork (leaf 55056939) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4506025) (leaf 1138976170883411369896696709196)) (leaf 476933612333)) (.fork (leaf 57826173) (leaf 125909316427875))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 20 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 131406606491847)) (leaf 58384687)) (.fork (.fork (leaf 4555235) (leaf 1228113899115955198962762645616)) (leaf 35736342732817))) (.fork (.fork (.fork (leaf 4276569) (leaf 688339999733882083300511727622)) (leaf 442032743119)) (.fork (leaf 55581291) (leaf 88520954929301)))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 139103322218701)) (leaf 46574649350)) (.fork (leaf 54335955) (leaf 66528440279095))) (.fork (.fork (.fork (leaf 4424189) (leaf 950815326183454880137596502112)) (leaf 467402990357)) (.fork (leaf 56711925) (leaf 121509793800333))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel))⟩,(endC h 22 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(incC true 7 14 4 (by decide +kernel))⟩,⟨(monoC true 16 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 136905372803241)) (leaf 42280214599)) (.fork (leaf 53401953) (leaf 52232641470487))) (.fork (.fork (.fork (leaf 4407707) (leaf 841863304062539150880236142612)) (leaf 455456154355)) (.fork (leaf 56138415) (leaf 102815008776219)))) (.fork (.fork (.fork (.fork (leaf 4227457) (leaf 140204578857083)) (leaf 53689057392)) (.fork (leaf 54893079) (leaf 70927023743041))) (.fork (.fork (.fork (leaf 4489697) (leaf 1129066605497276867736515969096)) (leaf 475322802985)) (.fork (leaf 57629541) (leaf 124806583574659))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨(monoC true 4 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 133606032564323)) (leaf 38521659407)) (.fork (.fork (leaf 52642485) (leaf 1257824460501553204927940493436)) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4325697) (leaf 767577834835439091427274276902)) (leaf 451026428647)) (.fork (leaf 55810695) (leaf 97318524526761)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 140200551768223)) (leaf 50064736314)) (.fork (leaf 54663675) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4456873) (leaf 1049843277800734667185862017064)) (leaf 472101184289)) (.fork (leaf 57088803) (leaf 123709890928845))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 0 1 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 27 55 8 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 138003407855771)) (leaf 44025258081)) (.fork (leaf 53959077) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4407799) (leaf 911196409186092210183895384112)) (leaf 461630923525)) (.fork (leaf 56367819) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 734096635537178628)) (leaf 435992208065)) (.fork (leaf 55237185) (leaf 85214231748619))) (.fork (.fork (.fork (leaf 4522393) (leaf 1188490447982663666200514658400)) (leaf 11545476112387)) (.fork (leaf 58022805) (leaf 129207851311203))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,(incC true 3 7 3 (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 130306960629957)) (leaf 58384669)) (.fork (.fork (leaf 4538825) (leaf 1228109365533442170262822191216)) (leaf 28039358603267))) (.fork (.fork (.fork (leaf 4268551) (leaf 673482905652448238364382052364)) (leaf 440556167885)) (.fork (leaf 55450203) (leaf 85218258313243)))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 138005018534011)) (leaf 46173003905)) (.fork (leaf 54303183) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 4424161) (leaf 940910596906454227163330347068)) (leaf 464718308107)) (.fork (leaf 56679153) (leaf 120407194820635))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 136904835670185)) (leaf 41743278143)) (.fork (leaf 53221707) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 4407695) (leaf 831958574674898568059919368264)) (leaf 452771472107)) (.fork (leaf 56007327) (leaf 100617059377319)))) (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 140204578660475)) (leaf 52883652708)) (.fork (leaf 54860307) (leaf 70926889607261))) (.fork (.fork (.fork (leaf 4473289) (leaf 1104319288916514748262704726078)) (leaf 473980461859)) (.fork (leaf 57465681) (leaf 124805778268291))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 133605897822307)) (leaf 58399683)) (.fork (.fork (leaf 5021876) (leaf 1247920940039705215139034103928)) (leaf 35738356211759))) (.fork (.fork (.fork (leaf 4309329) (leaf 767577832769376733023948816406)) (leaf 443912020691)) (.fork (leaf 55777923) (leaf 96214716899343)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 139105067163771)) (leaf 48453926946)) (.fork (leaf 54532587) (leaf 68727732019293))) (.fork (.fork (.fork (leaf 4440565) (leaf 1015176725534081272640691126410)) (leaf 470758843163)) (.fork (leaf 56924943) (leaf 123709622395033))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,(monoC true 31 11 (by decide))⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel))⟩,(incC true 8 16 7 (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 138001528610971)) (leaf 43756789853)) (.fork (leaf 53778831) (leaf 61029808201775))) (.fork (.fork (.fork (leaf 4407775) (leaf 886434585716887172541300916262)) (leaf 457335431929)) (.fork (leaf 56335047) (leaf 107213323526147)))) (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 141304358969569)) (leaf 434381398715)) (.fork (leaf 55089711) (leaf 85214097530891))) (.fork (.fork (.fork (leaf 4506061) (leaf 1143928535577249675705230409806)) (leaf 478410187567)) (.fork (leaf 57990033) (leaf 127008827564131))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel))⟩,(incC true 2 4 2 (by decide +kernel))⟩,⟨(monoC true 13 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 132506789159081)) (leaf 58384705)) (.fork (.fork (leaf 4972718) (leaf 1242966761957119472988094644342)) (leaf 35737416622125))) (.fork (.fork (.fork (leaf 4292929) (leaf 703197093815532109814848192524)) (leaf 442301211343)) (.fork (leaf 55614063) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 139104933028021)) (leaf 47245819920)) (.fork (leaf 54368727) (leaf 67626206978075))) (.fork (.fork (.fork (leaf 4432411) (leaf 985462536780692576485103419406)) (leaf 467671458581)) (.fork (leaf 56859399) (leaf 122609439662223))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,(endC h 31 true (by decide))⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩,(incC true 7 14 6 (by decide +kernel))⟩,⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 23 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 137997233119323)) (leaf 42686259806)) (.fork (leaf 53565813) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4407735) (leaf 846815668756404478836625522758)) (leaf 455724622579)) (.fork (leaf 56171187) (leaf 105014032031895)))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 141303956250849)) (leaf 54225993848)) (.fork (leaf 55024167) (leaf 70927023808577))) (.fork (.fork (.fork (leaf 4489729) (leaf 1129071441495734758279360872520)) (leaf 476665144109)) (.fork (leaf 57662313) (leaf 124807926014083))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 30 61 9 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 134702322065461)) (leaf 39729766433)) (.fork (.fork (leaf 53008689) (leaf 1267728283084220674327277207680)) (leaf 44532435656713))) (.fork (.fork (.fork (leaf 4342043) (leaf 792339658304644127970357018656)) (leaf 451294896871)) (.fork (leaf 55941783) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 140202833862815)) (leaf 51004375112)) (.fork (leaf 54696447) (leaf 70926084186193))) (.fork (.fork (.fork (leaf 4456929) (leaf 1064700371882249584611865968782)) (leaf 472369652513)) (.fork (leaf 57236277) (leaf 124801482776643))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(carry (bothC h 15 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(incC true 13 26 7 (by decide +kernel))⟩,⟨(monoC true 18 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 138003676356763)) (leaf 44964896879)) (.fork (leaf 54122937) (leaf 65426780774423))) (.fork (.fork (.fork (leaf 4407807) (leaf 911196409186092210184164016176)) (leaf 462973264647)) (.fork (leaf 56498907) (leaf 118208171548823)))) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 638797008801739530532833755139)) (leaf 437334549187)) (.fork (leaf 55269957) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4522489) (leaf 1188499817268455151218130681952)) (leaf 14844413698051)) (.fork (leaf 58186665) (leaf 129207986053219))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 3 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 21 42 6 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨(monoC true 14 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130303738617901)) (leaf 58203051)) (.fork (.fork (leaf 4522493) (leaf 1188499817268455153417691201632)) (leaf 14844950634499))) (.fork (.fork (.fork (leaf 4260143) (leaf 653673445696395303623195672580)) (leaf 437468783299)) (.fork (leaf 55401045) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 138004481400955)) (leaf 45099130993)) (.fork (leaf 54139323) (leaf 65427854778423))) (.fork (.fork (.fork (leaf 4424089) (leaf 931005867408065628105368862776)) (leaf 464315605771)) (.fork (leaf 56515293) (leaf 118209782161559))))) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 134702322327605)) (leaf 40132468775)) (.fork (.fork (leaf 53025075) (leaf 2163392811492445440261135065858036871672676356)) (leaf 44535120011273))) (.fork (.fork (.fork (leaf 4358523) (leaf 792339658304644129070137081888)) (leaf 452368769771)) (.fork (leaf 55958169) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 140203907735727)) (leaf 51809779796)) (.fork (leaf 54712833) (leaf 70926621089857))) (.fork (.fork (.fork (leaf 4465183) (leaf 1079557465668652625655670014100)) (leaf 473577759523)) (.fork (leaf 57252663) (leaf 124801482793059)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 132506789388457)) (leaf 58384753)) (.fork (.fork (leaf 5014110) (leaf 1242968575345848894931856703606)) (leaf 35737953558581))) (.fork (.fork (.fork (leaf 4292977) (leaf 742796666782183246296282071052)) (leaf 443509318355)) (.fork (leaf 55630449) (leaf 96210421899303)))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 139105066262651)) (leaf 47380054034)) (.fork (leaf 54483429) (leaf 68725718556701))) (.fork (.fork (.fork (leaf 4440493) (leaf 1005271996146404660473263865878)) (leaf 467805692693)) (.fork (leaf 56875785) (leaf 122609976533143))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 137997233135739)) (leaf 42817151055)) (.fork (leaf 53582199) (leaf 56630687948871))) (.fork (.fork (.fork (leaf 4407743) (leaf 851768033450251791294456725528)) (leaf 455858856691)) (.fork (leaf 56187573) (leaf 105015105675311)))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 141303956300021)) (leaf 54494462076)) (.fork (leaf 55040553) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4497955) (leaf 1138971334737397541162416439372)) (leaf 476799378221)) (.fork (leaf 57809787) (leaf 124808194449539))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 131404458745903)) (leaf 58384685)) (.fork (.fork (leaf 4555177) (leaf 1228113899115946189564484649072)) (leaf 29140078338053))) (.fork (.fork (.fork (leaf 4276489) (leaf 688339998553290462583100424198)) (leaf 440690401997)) (.fork (leaf 55466589) (leaf 87421577519247)))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 139100905971885)) (leaf 46440415236)) (.fork (leaf 54319569) (leaf 66528305913909))) (.fork (.fork (.fork (leaf 4424177) (leaf 945862961526514563876414799934)) (leaf 464852542219)) (.fork (leaf 56695539) (leaf 120409073868827))))) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 136904835899561)) (leaf 41877512257)) (.fork (leaf 53385567) (leaf 52232641372183))) (.fork (.fork (.fork (leaf 4407703) (leaf 836910939368709852820780105746)) (leaf 452905706219)) (.fork (leaf 56122029) (leaf 101716973658265)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 140204578791547)) (leaf 53286355050)) (.fork (leaf 54876693) (leaf 70926889607277))) (.fork (.fork (.fork (leaf 4489627) (leaf 1124119076801887445271303995462)) (leaf 475188568873)) (.fork (leaf 57613155) (leaf 124806046703747)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 133605898084451)) (leaf 38118957065)) (.fork (.fork (leaf 5218380) (leaf 1252872095844639916863203786938)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4309361) (leaf 767577834835439091427274178582)) (leaf 450892194535)) (.fork (leaf 55794309) (leaf 96214716899371)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 139105067229307)) (leaf 49796268086)) (.fork (leaf 54548973) (leaf 69823350956079))) (.fork (.fork (.fork (leaf 4440573) (leaf 1049828770395719859609753681960)) (leaf 470893077275)) (.fork (leaf 57072417) (leaf 123709622509721))))) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 138003407790235)) (leaf 43891023967)) (.fork (leaf 53942691) (leaf 62129454243913))) (.fork (.fork (.fork (leaf 4407791) (leaf 901291679798411096616602468428)) (leaf 461496689413)) (.fork (leaf 56351433) (leaf 110512261243017)))) (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 141304358985967)) (leaf 434515632827)) (.fork (leaf 55220799) (leaf 85214097530899))) (.fork (.fork (.fork (leaf 4506097) (leaf 1183547452574598831010953281630)) (leaf 7147429601283)) (.fork (leaf 58006419) (leaf 128108474212521)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 130304812884013)) (leaf 58383297)) (.fork (.fork (leaf 4538755) (leaf 1223161534459014884902752075886)) (leaf 23641312026627))) (.fork (.fork (.fork (leaf 4260209) (leaf 653673446877058986333161201670)) (leaf 440421933773)) (.fork (leaf 55433817) (leaf 85218258296859)))) (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 138005018271867)) (leaf 45636067449)) (.fork (leaf 54172095) (leaf 66524816023605))) (.fork (.fork (.fork (leaf 4424137) (leaf 935920755438411884356153589818)) (leaf 464584073995)) (.fork (leaf 56548065) (leaf 120406925860891))))) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 136904298930329)) (leaf 41206341687)) (.fork (leaf 53205321) (leaf 48934106488855))) (.fork (.fork (.fork (leaf 4407683) (leaf 792339658304644129070137147440)) (leaf 452637237995)) (.fork (leaf 55990941) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 140204578398331)) (leaf 52212482138)) (.fork (leaf 54843921) (leaf 70926889590849))) (.fork (.fork (.fork (leaf 4473257) (leaf 1084509830362490931464203714614)) (leaf 473846227747)) (.fork (leaf 57285435) (leaf 124802288115811)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 132507191861423)) (leaf 58384765)) (.fork (.fork (leaf 5021748) (leaf 1247920940039696207939779362936)) (leaf 35738356146207))) (.fork (.fork (.fork (leaf 4309265) (leaf 747768374289135386171611070478)) (leaf 443777786579)) (.fork (leaf 55761537) (leaf 96211495673899)))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 139105067032699)) (leaf 48185458718)) (.fork (leaf 54516201) (leaf 68727597867061))) (.fork (.fork (.fork (leaf 4440525) (leaf 1010224360840251973481320742936)) (leaf 470624609051)) (.fork (leaf 56908557) (leaf 123709085556937))))) (.fork (.fork (.fork (.fork (.fork (leaf 657) (leaf 138001394393243)) (leaf 43354087511)) (.fork (leaf 53762445) (leaf 57731273482279))) (.fork (.fork (.fork (leaf 4407759) (leaf 866625127531766708720460480542)) (leaf 457201197817)) (.fork (leaf 56318661) (leaf 105015642808479)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 141304358904033)) (leaf 432904823479)) (.fork (leaf 55073325) (leaf 72019286777859))) (.fork (.fork (.fork (leaf 4506057) (leaf 1138976170883411369896697167948)) (leaf 478275953455)) (.fork (leaf 57842559) (leaf 125909316690019))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 132506252353741)) (leaf 58384695)) (.fork (.fork (leaf 4563499) (leaf 1238016210762704572061983604852)) (leaf 35736342749201))) (.fork (.fork (.fork (leaf 4276601) (leaf 698225385127853240133640929290)) (leaf 442166977231)) (.fork (leaf 55597677) (leaf 95115071037483)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 139104127393965)) (leaf 46843117578)) (.fork (leaf 54352341) (leaf 67626072694811))) (.fork (.fork (.fork (leaf 4424193) (leaf 955748349207967563039883952259)) (leaf 467537224469)) (.fork (leaf 56728311) (leaf 122606218076311))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 137997098901595)) (leaf 42414448713)) (.fork (leaf 53418339) (leaf 52232775720983))) (.fork (.fork (.fork (leaf 4407727) (leaf 841863304062557165278745624596)) (leaf 455590388467)) (.fork (leaf 56154801) (leaf 103915459813421)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 140204713140347)) (leaf 53823291506)) (.fork (leaf 54909465) (leaf 70927023743087))) (.fork (.fork (.fork (leaf 4489713) (leaf 1129071441495734758279226654792)) (leaf 475457037097)) (.fork (leaf 57645927) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 133606435217507)) (leaf 39058595863)) (.fork (.fork (leaf 52822711) (leaf 1262776220732490710621275799678)) (leaf 44531361898505))) (.fork (.fork (.fork (leaf 4334095) (leaf 792339655980340863884071403552)) (leaf 451160662759)) (.fork (leaf 55827081) (leaf 99509359501349)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 140200551833775)) (leaf 50601672770)) (.fork (leaf 54680061) (leaf 70926084153425))) (.fork (.fork (.fork (leaf 4456905) (leaf 1059748007188411278803332268172)) (leaf 472235418401)) (.fork (leaf 57105189) (leaf 124801482776611))))) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 138003542139035)) (leaf 44562194537)) (.fork (leaf 53975463) (leaf 62129856946257))) (.fork (.fork (.fork (leaf 4407803) (leaf 911196409186092210184163819568)) (leaf 461765157637)) (.fork (leaf 56482521) (leaf 117111747322053)))) (.fork (.fork (.fork (.fork (leaf 4260105) (leaf 7194383321030331514884)) (leaf 436126442177)) (.fork (leaf 55253571) (leaf 85214231748627))) (.fork (.fork (.fork (leaf 4522465) (leaf 1188499817268446144018875940960)) (leaf 14844279480323)) (.fork (leaf 58039191) (leaf 129207851573347))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 130303738880045)) (leaf 58219437)) (.fork (.fork (leaf 4530727) (leaf 1193447346517305449837751713954)) (leaf 17044242358287))) (.fork (.fork (.fork (leaf 4260161) (leaf 653673446877058986332691415044)) (leaf 437603017411)) (.fork (leaf 55417431) (leaf 85218258280467)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 138004481663099)) (leaf 45501833335)) (.fork (leaf 54155709) (leaf 65428391780451))) (.fork (.fork (.fork (leaf 4424105) (leaf 931005867666333555936184696888)) (leaf 464449839883)) (.fork (leaf 56531679) (leaf 118211393167559))))) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 135804116066455)) (leaf 40669405231)) (.fork (leaf 53188935) (leaf 48933703852041))) (.fork (.fork (.fork (leaf 4366867) (leaf 792339658304644129070137147424)) (leaf 452503003883)) (.fork (leaf 55974555) (leaf 99517413531813)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 140204577906811)) (leaf 51944013910)) (.fork (leaf 54729219) (leaf 70926889525313))) (.fork (.fork (.fork (leaf 4473219) (leaf 1084492905179650891422031331382)) (leaf 473711993635)) (.fork (leaf 57269049) (leaf 124801751244899)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 132507057627309)) (leaf 58384761)) (.fork (.fork (leaf 5014111) (leaf 1247918824308831417896466317432)) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4301323) (leaf 747749031476021552104815771662)) (leaf 443643552467)) (.fork (leaf 55646835) (leaf 96211495673871)))) (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 139105066770555)) (leaf 48051224604)) (.fork (leaf 54499815) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 4440501) (leaf 1010224360840220446634527490072)) (leaf 470490374939)) (.fork (leaf 56892171) (leaf 123705863954585))))) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 138001260109979)) (leaf 42951385169)) (.fork (leaf 53598585) (leaf 57729796874249))) (.fork (.fork (.fork (leaf 4407751) (leaf 861672762837928402911926845516)) (leaf 457066963705)) (.fork (leaf 56302275) (leaf 105015105871919)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 141304224751841)) (leaf 54628696190)) (.fork (leaf 55056939) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4506025) (leaf 1138976170883411369896696709196)) (leaf 476933612333)) (.fork (leaf 57826173) (leaf 125909316427875))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 131406606491847)) (leaf 58384687)) (.fork (.fork (leaf 4555235) (leaf 1228113899115955198962762645616)) (leaf 35736342732817))) (.fork (.fork (.fork (leaf 4276569) (leaf 688339999733882083300511727622)) (leaf 442032743119)) (.fork (leaf 55581291) (leaf 88520954929301)))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 139103322218701)) (leaf 46574649350)) (.fork (leaf 54335955) (leaf 66528440279095))) (.fork (.fork (.fork (leaf 4424189) (leaf 950815326183454880137596502112)) (leaf 467402990357)) (.fork (leaf 56711925) (leaf 121509793800333))))) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 136905372803241)) (leaf 42280214599)) (.fork (leaf 53401953) (leaf 52232641470487))) (.fork (.fork (.fork (leaf 4407707) (leaf 841863304062539150880236142612)) (leaf 455456154355)) (.fork (leaf 56138415) (leaf 102815008776219)))) (.fork (.fork (.fork (.fork (leaf 4227457) (leaf 140204578857083)) (leaf 53689057392)) (.fork (leaf 54893079) (leaf 70927023743041))) (.fork (.fork (.fork (leaf 4489697) (leaf 1129066605497276867736515969096)) (leaf 475322802985)) (.fork (leaf 57629541) (leaf 124806583574659)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 133606032564323)) (leaf 38521659407)) (.fork (.fork (leaf 52642485) (leaf 1257824460501553204927940493436)) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4325697) (leaf 767577834835439091427274276902)) (leaf 451026428647)) (.fork (leaf 55810695) (leaf 97318524526761)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 140200551768223)) (leaf 50064736314)) (.fork (leaf 54663675) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4456873) (leaf 1049843277800734667185862017064)) (leaf 472101184289)) (.fork (leaf 57088803) (leaf 123709890928845))))) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 138003407855771)) (leaf 44025258081)) (.fork (leaf 53959077) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4407799) (leaf 911196409186092210183895384112)) (leaf 461630923525)) (.fork (leaf 56367819) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 734096635537178628)) (leaf 435992208065)) (.fork (leaf 55237185) (leaf 85214231748619))) (.fork (.fork (.fork (leaf 4522393) (leaf 1188490447982663666200514658400)) (leaf 11545476112387)) (.fork (leaf 58022805) (leaf 129207851311203)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 130306960629957)) (leaf 58384669)) (.fork (.fork (leaf 4538825) (leaf 1228109365533442170262822191216)) (leaf 28039358603267))) (.fork (.fork (.fork (leaf 4268551) (leaf 673482905652448238364382052364)) (leaf 440556167885)) (.fork (leaf 55450203) (leaf 85218258313243)))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 138005018534011)) (leaf 46173003905)) (.fork (leaf 54303183) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 4424161) (leaf 940910596906454227163330347068)) (leaf 464718308107)) (.fork (leaf 56679153) (leaf 120407194820635))))) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 136904835670185)) (leaf 41743278143)) (.fork (leaf 53221707) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 4407695) (leaf 831958574674898568059919368264)) (leaf 452771472107)) (.fork (leaf 56007327) (leaf 100617059377319)))) (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 140204578660475)) (leaf 52883652708)) (.fork (leaf 54860307) (leaf 70926889607261))) (.fork (.fork (.fork (leaf 4473289) (leaf 1104319288916514748262704726078)) (leaf 473980461859)) (.fork (leaf 57465681) (leaf 124805778268291)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 133605897822307)) (leaf 58399683)) (.fork (.fork (leaf 5021876) (leaf 1247920940039705215139034103928)) (leaf 35738356211759))) (.fork (.fork (.fork (leaf 4309329) (leaf 767577832769376733023948816406)) (leaf 443912020691)) (.fork (leaf 55777923) (leaf 96214716899343)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 139105067163771)) (leaf 48453926946)) (.fork (leaf 54532587) (leaf 68727732019293))) (.fork (.fork (.fork (leaf 4440565) (leaf 1015176725534081272640691126410)) (leaf 470758843163)) (.fork (leaf 56924943) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 138001528610971)) (leaf 43756789853)) (.fork (leaf 53778831) (leaf 61029808201775))) (.fork (.fork (.fork (leaf 4407775) (leaf 886434585716887172541300916262)) (leaf 457335431929)) (.fork (leaf 56335047) (leaf 107213323526147)))) (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 141304358969569)) (leaf 434381398715)) (.fork (leaf 55089711) (leaf 85214097530891))) (.fork (.fork (.fork (leaf 4506061) (leaf 1143928535577249675705230409806)) (leaf 478410187567)) (.fork (leaf 57990033) (leaf 127008827564131))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 132506789159081)) (leaf 58384705)) (.fork (.fork (leaf 4972718) (leaf 1242966761957119472988094644342)) (leaf 35737416622125))) (.fork (.fork (.fork (leaf 4292929) (leaf 703197093815532109814848192524)) (leaf 442301211343)) (.fork (leaf 55614063) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 139104933028021)) (leaf 47245819920)) (.fork (leaf 54368727) (leaf 67626206978075))) (.fork (.fork (.fork (leaf 4432411) (leaf 985462536780692576485103419406)) (leaf 467671458581)) (.fork (leaf 56859399) (leaf 122609439662223))))) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 137997233119323)) (leaf 42686259806)) (.fork (leaf 53565813) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4407735) (leaf 846815668756404478836625522758)) (leaf 455724622579)) (.fork (leaf 56171187) (leaf 105014032031895)))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 141303956250849)) (leaf 54225993848)) (.fork (leaf 55024167) (leaf 70927023808577))) (.fork (.fork (.fork (leaf 4489729) (leaf 1129071441495734758279360872520)) (leaf 476665144109)) (.fork (leaf 57662313) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 134702322065461)) (leaf 39729766433)) (.fork (.fork (leaf 53008689) (leaf 1267728283084220674327277207680)) (leaf 44532435656713))) (.fork (.fork (.fork (leaf 4342043) (leaf 792339658304644127970357018656)) (leaf 451294896871)) (.fork (leaf 55941783) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 140202833862815)) (leaf 51004375112)) (.fork (leaf 54696447) (leaf 70926084186193))) (.fork (.fork (.fork (leaf 4456929) (leaf 1064700371882249584611865968782)) (leaf 472369652513)) (.fork (leaf 57236277) (leaf 124801482776643))))) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 138003676356763)) (leaf 44964896879)) (.fork (leaf 54122937) (leaf 65426780774423))) (.fork (.fork (.fork (leaf 4407807) (leaf 911196409186092210184164016176)) (leaf 462973264647)) (.fork (leaf 56498907) (leaf 118208171548823)))) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 638797008801739530532833755139)) (leaf 437334549187)) (.fork (leaf 55269957) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4522489) (leaf 1188499817268455151218130681952)) (leaf 14844413698051)) (.fork (leaf 58186665) (leaf 129207986053219))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x81417b8255042209cc1e98533097a117c1a3823304de109423b84fe8a77000c007800700260014008830f07c20f8c1f283dd002e04640168035006e097c02182190476085c1018523022e08bc1d483a3021e0e6c2a4813904ae0a4414981490516054c12a815d07a60f1c0b3826502e20a8c0c1818d0566068c0d681b703820b140e9855104d20b642a781e5038614ec0dc81d5035e06940cd854107ea1064133826d059e078c16b81ed05ca07ec1768201040a0bdc10882730a6612f422f8347047a08cc13784db084a11dc07284ff01e203aa2a8c009002a001c00983e107ca097c0218469083a0ffc296827304da099c15a82f7034a08040d781fb03720b940e181ed058e079c0ea81e505a114e60048015000e004c1f083e307ca0f7412f8043031e0ad40d281af0372070c0e581d30a72095c2a7826908d2110c20e83ff04e60994136826705ee0b1c10081d503f60b4417281e503da079a2a7c009002a001c00983e107ca097c02182d903ca14ec0ea81cd058e071413281bb08ce111c0d8827304da069c17b82b7040215040fd83f505ca099c0f682cf05ae078a29cc0010016001c00983df04be0edc29c825d03aa0abc0e682b7038a069c0dd81b08a9b002400a800700260f841f183e507ba097c021852f054a0ad40b981a502d206bc0af81b902aa070c0a581cb0526074c12b83f307f6105c29c826704d209b40ea82cf058e078c13282d708ce07b413982e505ee08040fd454b8002002c00480150006003c003801307c20f8c1f283df07ba097c021854908ca111422083c9075609cc136826904ca095417b82d9051608040f2814103f6077429d814905ca075c0ea815303da0b24163815d05ae07140e1816703c606ec0dc8171036206bc0bc81a7034a060415b82b5031e06142a5825707e60edc133825d059e0aac0e982b3058a068c0e081b70359152e003801307c2151413383f507e615022a4c0010016000c007824b023a047c0918135026204ac0938547049a0dd41bb825104a609fc142812e8a8f0004005800d0496047413b8279024a09d4140811b04a20dcc12445458012005412f804302820a4c0a4814b02a605540ae815f02ce05a40b881730a5e05ec12d818308ca063413982b305ee068c10081ad03f606dc17281c103da0b1416b81d303c60b3a2a0c0010016002400a8003000e004c0028011061e0f7c00b8025023200dc00682190452148c08a8117045e0c4c1d483a3021e0e6c12e84cd055e02940c280cf02fa030c0ba84db09b205ac11e83a702c2055c0a682950a8210b41b183530a6601a40428091013201b40438093013a0124039808901361214241837106e60be41848491072a1284185830d091915060048003001e001c0098005061e0f8c1f28017004a092c08e82190452148c08a83130a860e1c18a837f06fa0dec262825304a2093402b827700da049402d806305021214098830d050e127409d8311052609640a5829d02aa05a40af45438002002c0048003001e001c00983e307ca005c125811d0432150c29f84c50a82015c1e383c900da095412d805b054a120c0b9837106e605a4126825102be09dc0aa812502960a041498131051604d22a1c003001e04ec146829304aa052c1d5815504b6057c152817302d11506000800b0012000c007800700260f8c1f280170496097c08e8219098a099402b82c700da070c02d81b9090606bc1b88373034a093412882b504ee0ab40928183050205ec0988173026a05a409c815f052205540a4814b02a60a4c0ae828b02ce09540b883ab0546096a29fc003001e092c08e838507060e041298251049a0a1c13b81310502049229ec009002a010c10b820105e60bdc138846d04e514ee0058009002a001c009801107c20f9400b8119006e00340218219042e148c08b822f07520e8c087839b03b614e416881e304ce0b5c20d83f503da09b426682e5014a07ec067820105e6030c10282f709b60844139823d08da14cc1384539800e004c1f083e307e60fec133826905a20b640f2452980120054003801307c60f940218217040607f429584310a6e09a429481f505ce07ec13682f308b209c2294c1ef0a5114de0048015000e004c1f083e50086085c22b841d07fe09c4136826705e60b440fd81e505ca07b40f3452b8a4e07bc29545358002002c001800f000e004c1ef83dd031e06140be852f02ea096c0b583ab02c209540ab828d029a050c14a814b04ae05541db815f04ba05a41568173030605ea299c005061e00ec1b1824106760d4c25f45318016001c00983e107be003412f825d099a0ab41f982b504ce069416881af03aa06e416381c28a5f0004005800700260f7c1ee82a3054a060c0b982ad02d209740af83b702aa095c0a582928a5b002400a800700260f7c22083fd04b6097415182ad030514ae0048015000e004c1f083e307ca010c0ed81e30a5209a4234841d07fe09cc136826705ee0b4410081e503f6079c17281ec8a53002c003801300220f8400b8119001a08642918117045e0ea41d1810f07360b5c16c82df03ca09ac168826707ea0fcc20884cd09b6029406780c28a4f002400a800700260f940218217040607f40fa82e703f609b4100846b05ee09ca292c00700260f8c1f28043042e080c0fe83fd083209a413682d705ce0b7a291c1130221) (q (ReplayFast.packedGroup 6 0x113c206851b09fa036407080de8a9f002400a8011002e046410c8523022a045c11783a90746043c1cd852708620d14188826f04b211cc22783a70a36136406c80e101b5151e001800f06fe0df41bd825304a2093414382830262049c2a3453980120054001800f04be010c10b85490a4e10c422983ab04e20bcc0fd82e503da0b5c0f182cf03a60b140e081b7035a068c159818d030605ec0b9816902be05540a5829302760a2c09b825502660dfc1be837b04a609441268287050604c409385468aa3002400a825f0086085c293843105560ab4159818303460a8c0d6825b036e114c0e08271058a0bcc0e981fb059e0b940f181ed05ad152e0048015000e004c1ef825f0086085c293843108b2111420c827104b6097417982a303f6060c0fa82ad03de0ad416c81a503ca06bc16881b903aa0b1c0e1452780120054001800f000e004c1f083e307ca092c12f811d0a4e07bc2a5838706fe0df41bd825304a2093413b8125050204c4143813b028205240a9815d02ce05c40bc81810aa209a416c81e503ba075c29c8265059207140dd81b1034e0adc2a7826705a2075416381c3037206bc0d282b5031e06142a6854504b61114136454f8016002400a8007002600441f283df07ba005c08c800d04be010c10c8523022e08bc1d483a3021e0e6c20d83f507e609b412e84cd04ae0abc15580a50526061415980cf029615340d180c302aa096c0d684db02be11940db841102d209cc0e0817305ee0b140bd820103a6060c0fd81d9055a0b940f082b505aa069416e81af04d606e42a781c28a73002400a8003001e001c00983e107ca0f7c12f804308ce111c1e4827304da096c17b854d040206140fd818f0a720b9415a852b03da06940ea82d7035e07340f181b9038a070c0dd81cb0362074c0d382cf056e099c15783f504b91546004801508861544132454b80120054003801307c20f8c1ef83dd04be152c29e81fb0a62099c2aa81ed03ce079416881d5039a07140dd81b1034e0adc0c881870a6a09a422083fd07f6096c12e8257054e0abc0ba818502d6150c0b0829502ae053229ac0010016000c007800700260f941ef83dd04be152409c813f028e05440ad816502de0b5c0f182cf03a6072c0e181b9035e069415a818f030a14d429f853b0aa60b140e081b7035a068c159818d030614cc1368545051609541d5825b05420a8c0c081710556059c12e815d076e054c12b8149052114ce0048015000e004c1ee84590832105c299854104ad14d609d81410a6a05240b8815302ce05722aac009002a001c00983e5008607cc17281f904da1164235827104e60bdc17845538a760992298c00700260f8c1f283df07ba097c1ff841b07ea0fcc134826d04ba095c17281ed05ae078c0ed81d5039a07140dd81b1034e0adc157818502fa150c0ba829502d605340b081568a97002400a8003001e001c00983e107c60f7c1ee825f0a9204e4228842d0a9614ac0ea81cd038a06ec0d881a7056e14ec13282c7038606e40d781a5056a063c0c2852d04d214cc13383f507e6097412b82ad0522060c0a4817b02a605cc0ae816902ce057c0b881550546052c12d829307560a2c12a453380120054003801307ca0f7c2a48139027e051c0a8815b02ca05bc299826d088a106412d825d054214c40c0452d800e004c1ee854902720fec296825702e20a440b3814902ba054a299c0010016000c0078007002600441ef83dd07ee005c08c8035007a097c02182190476148c08b822f07520e8c087839b0a9204e409f814702a2056c0b2816f0a8a0a2c12a83d30756096c15081810a62097420c83b704ae0a440a4815302ba059c0b882a30306063415981a3035a06dc0e082c503a60b3c0f182d70a4a07b413582e5081a104c0fd820105ee09cc22d845f08c211d428580c901da03e406780f1020602ec05f80e501fa147426d84d909fe090c21583a707b2143a298c00b002a001c009801107ba005c08c825f0432148c08b822f07520e8c087839b0a9204e415682ab03060acc15181a302e206b40b381b702ba07040a982c50292074c14882cf04ae078c1f383fb082e0b5c26c82df0186039413580cf01e2103420980bd01da146423084750a151516000800b00120054003801307be0f7412f8043028215140a4825702a60edc0ae825d02ce05c40bc854d0302096c1558465056609cc0d182f7035a08040db81fb03820b9416281ed03a60b5c0f182ce8a77002400a8003001e001c00983e107c60f941ef825f00861524233844708860f1c1e4827304da09a412a825b05ee0a2c100814103f60524172815303da057416b816703c605c42a68185031e0abc15a825d034a0fd40d7826703720b3c0e181d30395152e000800b0006003c0038013000a00441f083e307ca0f7c00b81190076097c10c8523022e08bc1d483a3021e0e6c2a48139027e051c0a8815b02ca05bc120833b06c60d4c2a5825b0542060429c8185054a05cc0b4815f02aa052c29d83e707e60fec20b83b709b2099c134826d04ba030c07282d90556033c07881e50566029407581a3035a06dc0e0853104ca0f1c12a828b028215340a4817102a6059c0ae4531800a0c3c0168035008608ec10b82030a9214c4162818303a60a8c167817103c6059c16b815d03da054c172814903f60bb40a082010516) (ReplayFast.packedGroup 4 0x7b417281fb05da08042a78205041e1294123836f0a36113c137454b8016002400a800700260014008830f07c20f941ef83dd002e009408c800d04be010c10c8229042e080c0fe8523022a045c117831307520e8c087839b0a9204e42938359086205e40c0854b04ce106c1fa83f304da0974266825705ce0aac052829103de0acc067814905b2068c061815303ca06b426d84d902ba07740db8429074e059c0eb81c105920b140e281d3037607640d881e1034e0b5415b81eb055e0b8c0c281f90a52096c229827105e60bc4175820504de083c1a2836f094914a6002830f004a097c1148523022a0c4c293835905460a940c1829b055a096415a8311034a06bc0dc81c3058e07540ed81e305ae14a40f6836b05ca12940fd820f040a08022a5c0010016002400a800700260014008830f07ca0f7c1ee8025006a010412f8043047608a410b820303fa148c08a81170626152409c852706b210c42a5826d05ce07bc16c81e505a2075416381c3037206bc0d282b5031e06142a8825d076e095c148814902a605740b3853904b60a8c152852f03060a6c09d828b031a04dc1598133034606b40db81c1058a074c16781e305ae14940f682e503f60bb410082f3040a09c4107844b089a11242a3825507a6153c252824706de0dac137826b084a))) (q (ReplayFast.packedGroup 3 0x70c0e581d3059e099c1fa83f304ba095c1578293030a052c152815502e605a40af452f831e061429745498a9204ec145813704aa04cc2a345238002002c00480150006003c0038013000a004418783e107ca0f7c1ee8017004a0464020825f0086086411482170406148c08a8117045e0c4c1d483a3021e0e6c2a48139027e051c0a8815b02ca05bc293846306b210c42a581710532059c0ae815302920504148813b0516095c09b83e707e60fec20b83b702661364133826d04ba151c06180db04aa033c07083ab078e02f406c825b0a320a84225844d0892060415582b3034606b40db81c1058a074c16781e305ae) (q (ReplayFast.packedGroup 2 0x9a4221852d0a6e099415a81d5058e06940e181b9035d148e00480150006003c003801307c20f941ef83dd04be010c10b8527086210bc291826508aa111c1e383c904e209b412d82f303f60b940f682d703c6076c0ea81cd038a06ec0d881a7056e15240a0814902a605740b381710a5e0ad40d281af0372) (ReplayFast.packedGroup 0 0x9002a001c00983e304be149c218842f0a46))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x200002100000002001204044000000080000011020400810001000240 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200002100000002001204044000000080000011020400810001000240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x4ec146825305260dfc0a5825502aa0eac1e3815f04b609940b482c702e6070c15281b9030a06bc15781a5033514fe0048015000e004c002830f07c60fdc02182170406148c08a853903b6078c29f82690a060b5c208842903da0b7c13582e5067607ec176820105e609bc10282f706c20d1410884bf0a7a0d4c1ac827108da09ca29fc009002a001c00983e108ae11a41ff852904ce07ec16882e503ca07b40f3453d800e004c002830f07c200940218229042e080c2918115062614e40f782d905ae07940f682df05a20b9413381fb05da1044214820104d609bc1028361041e129229ac0010016001c00983dd0496047420b853504ae05cc0b4815f02aa052c149813b026e04cc29d837106e60c6c1268251049e09dc141827a8a7700040058003001e00341258249023609d409081250a760dd41bb825104a60a0414381308a77000c007800700260f7c1ee800d049a148413c8379024e094c0958287026114e60048015000e004c1f28043042e080c0fe81f505ce07ec136845908d614a2292c0010016000c00780130022005c08c80430432085c10181fd0a46045c11783a90746043c1cd82e705ca07bc0fd82d90402079410282d1041a075429283e707d611ec26c8301060e0de4061853304a6033c14380af02760a340a0825502920f1c0a9826502ba0b1c0b381c3037206bc0d2819b055e0614152829b04b20ed41d284e28a4b00040058003001e001c009801107be0f7400b8119001a08642918117045e0ea41d1810f0736095c29084cd06020c1c1bc80a50a66094c0678287018604ec26c8293074e052c12c8155053a05a40af452780120054001800f000e004c1f083e507be0f740068043042e080c0fe845308ca11141e483ab04da099417381ef05b2079429481fb05ca07b429382d703aa078c16381c3037206bc0d2819b0a4a06140be817502d605840ab814d0a7206640d181ad036e070416281d3059e099c1fa83f304ae148414a837906fa094c12a828d050d14e6001800f000e004c1ee85370a7211f41bc837d04a6095414682868a73000c007800700260f7c1ee800d04ba0ab40c1817b02e605a40af8155029614e412a837d08f6148229cc003001e001c00983dd05160a34149828704ae094c1bc847a8a6f0004005800700260f7c1ee8143052a052c12b8155076e057c12e8169055a05cc0c1817a8a53002400a8043042e080417982f704e210c4139452580120054003801307c20f7c0218217031e0abc0cc825d03460fd40d68267036e0704162852503a610c4167827103c60bcc16b81fb05ca07b2298c0010016001c00983df07ba051414b814d04ae055c1db816104ba05ac1578175030a05f2297c00100120054001800f000e004c1f083e307ca0f7c1ee80170432093c240827d00b604b40368133008a013423f8301060e0de41be838304a60a2409e8143029605540af816902e614cc29a826d0a5e07b40f381e50a4e07540e681c5037606c40d3819d03260624298825b086e11041e4852904d209940be82d7058e06140f181c3031e06e40cc81af034606940d6819b036e0abc0e0825d058a0fd40e982cf04cd149e003801307c20f8c0ed82d103c6099c16b83ff04d114d60048015000e004c1f083e307be010c10b845908d6111c222841908361074132825b04ba099c13482a5030a0abc0cd81a5035e06e40e182c703aa0b440f282d903de07d40fd820105e60bdc138843104e514be0048015001e001c009801107c20f8c00b81190086086410b820303fa148c08b822f07520e8c087839b05ce0b940f781fb04020bcc17b852f04e610c4138845708aa114c134826504b60b640f281dd03ae0b240e281bb0362069c0ce8193031214d413382d103aa149c14e852904b20ecc1da84d909ae030c06780aa8a6b001c00983df07ba0fd41f9825d04ae0ac414a8187029a0a9c0ab817502d60582297c009002a001c00983e107c60f7c1ee81190a4608bc087846908ce1194134826504b60b640f281dd03ae0b240e281bb0362069c0ce819303120aa4297817703aa05b4168816304ce05641fa83f3029e097412b82b1052e061c14782a704aa116c29445338042148c08a8311062e089419784968a630a94293818502ea063c0b5819902c2068c0ab81ad029a06dc29881c08a5b001c00983e303b614b40f182d704d114c6001800f000e004c1f083e307ba051414a828f04ae09541f983fb078e099c134826505ae0b140f182cf03a514be00480150232148c117810f08ca096c293829d0a52117412c452b802207b416f852b082609aa296c009002a001c00983e1008611a41ff827304ce0bdc168820103ca07ec0f382e503d914ae00880170232010c10c8217040607f42918117045e0ea41d1810f07360b9c17282df05da09ac137846f081a10ac26d850901ca03c40764527854e0aa40c381770a4e05b40a7816302b114a60058007002600441ee8017023208642918117045e0ea41d1810f073605d414e816b04b205841d3815709b205340618145052a033c1478257015e09541f583a509c5149e000800b0006003c003801307be0f740c882b1033609740d283b7035e095c0dc829703860a3c1638255078e0992292c009002a000c007804308ca0f24139826505ee0b1410081d303f60b3c17281e303da0b5a291c1130221) (ReplayFast.packedGroup 6 0x54233846504ca096c16382a70386061c0dc8191035e06940cd452380120054001800f007e010c10b82030a46045429c813d0a5a15142a08133026e154409d83ab078e0a4c12d826502960b1c0aa81c302be06e40b481af02e60694152819b030a06440c7818703320a9c0d1829d035a06dc0e082c503a60b3c0f182d703da0b7c17281fb05da0804179820505ee083c10882130a5211b42a3827106460ccc29d854b0a5609141a28355098514a60028011061e00b401d853904e614a42a4835906b6112c22681010a86040c29580f704820ce41b584f5046612ea2a2c0010006003c003801300220f7400b8119001a092c0218219042e080c2918117045e0ea41d1810f073614e4124811b04ea04840928129025e1514126847d04f20c04183837906fa049c297825302560c8414281310a4e0a1c12d813b051a0a4c12a814b078e0554132815f058e05a40e1817303720a940d78185034a063c0cd81990322068c0c381ad054e06dc14e81c1058a074c16781e305ae07b416f82e503f60bb410082f3040a0bdc106820f042214cc2a382590a920e9c06c84d901c2036a2a2c0010016000c0078007000a0c3c01d8043042e14e41ba82ff060a0ddc1bd825104a60a04144813102660a1c141813b051a09ec1498255049e052c1d583c70642055412d826502be0b1c0b481c302e606e415281af030a06940c7819b033206440d18187035a0a9c0db829d03820b140e982cf03c60b5c0f682df05ca07ec10082f3040a0bdc105820f0422151c139835906b6150c249852b066a09041b584ba8a8f002400a800500220c3c00b8025023208641148523022a045c117831307520e8c087839b0a7211b42a3827101da14ec078854501ca14ac26c8345074e129418b82588a5b000c007800700260f741c283830702094c23e82890266150229bc009002a000c007800700260f7c1ee800d04ba14dc2178385070e0e0c1c082530a5a04f414481330a8211ec290452d8016000c0078007002600441f083e3002e046410c8523022e08bc1d483a3021e0e6c29c81ef0286052c0aa815f02d205cc29683e707e60fec23d84d904ce09a42a080db01ca0b6409980e101e2079414480d901da0b442a681d505ae07340f181c5059e06ec0e981b10396069c0e1819d03720ac40d78187034a05fc0cd8177055e05b40c28163054a056412d814f075614c414782548a5b002c001800f000e004c1ef83dd001a095c2668521052a02942a0814d019e04cc0ab80c901960a240b0854d02d614b40ba81d5039a07140dd81b1034e0674158818702fe0a9c0bb825b02da0eac0b1825502b20a3c0a782968a6f002c001800f000e004c00883dd002e046401b800d0432148c08b822f07520e8c087839b0a6a14dc12b84cd014a0414067810d0186042c26d823d0a7e07540e681c5037606c40d3819d0562061c29e8295029a055c0b0816b02ea05f4153818504b60abc1e4819b04ca069416381af038606e229ec13d0a7914de0058007002600441f083e3002e046410c8523022e08bc1d483a3021e0e6c29c81ef07ce0fac1f983fb09b2099c13480c301b6039416c80cf01c203c40f280af01b203b416881d5039a07140dd81b1034e067415881870a9a0b5c0f182cf03a6072c0e181b9035e06940cd82af030a05f40ba816b02c2055c0a68537027a14942a08133026e154409d854f028205c40a4816702ba054a29bc003001e050c29b814b033205540d1815f035a05a40db817303820a94162825b079209922a8c003001e04f4146828904aa0dfc129454f8006003c1d583c704b6099415182c50306070415681b7033206b40d1454d8012005401f8043042e080c29181150a7207b416f82e503f60bb410082f3040a0bdc107821104261524236854704e20c8c199853b0a9614ac122834506aa130a2a5c005061e00ec120833b06a612fa2a4c009002a004429181170a5209cc2258451089a11241ac854304de11cc227851a8a87001418780250452148c08a8313068a0dbc25245258002002c001800f000a0c3c08c800d0496010c10b8523022e08bc1d4810f0a72092408d827502420494094812f0a4a0dd417f830506ee0dec128825305020a240988133050e0a0c09d828d04f6050412a824f02920eac1e385430642054c12d826502ba059c0b8829b0546060c1568199034606b40db81c1058a074c16781e305ae07b416f82e503f60804179820505ee082c108854704e60d641ad8493065e09641da83a509c5151e004801500220464291822f021e0e6c23682710a761514135840d0826118423a850a8a8b0014187803b04820cec1a984bc8a7714e41b283630a551496001800f049a11ec13c837906fa049c129812b050a04c4293828704b604ec14682a7028209542928149078e07b40a9826505ae05740f18167059e05c40e982a3058a060c0e082ad036e06640d681a28a7b002c001800f000e004c00883df07ba005c08c8037001a08642918117045e0ea41d1810f0736095c26680a5020a033c08680c30216136c11e853f03aa14f409985410a7604ec1468293029605540af816902e6150c12a837d06f614822a1c003001e0eac1e3825b04ca0a94163818503860abc0dc819b035e06922a0c0010016092c08e837106e60c6c1268251049e09dc141827a8a7b000c00781370512)) (q (ReplayFast.packedGroup 3 0x5ac1588175030e0a9a29bc0010016002400a800700260f841f183dd0086085c29c81ef0a6e0fb41f883f507fa0edc133826904ae0b640f282d103aa148c14a814d02ae05840b5817502fa06140c78199034606b40db81c10392074416681e105aa07ac17181f90a5a10b4217854504b60a9c0c38191033606940d781b90386072c0e982cf03c60b5c0f6852905ca11b40fd82f304e1151600480150086114c232827104e60bdc178452d8006003c296852905ae078c16781d303960b140e1826503720f240d7825b034a0a9c0cd8191030d14a60218217040607b417281fb05da080410282f7041e0844294452d8012) (ReplayFast.packedGroup 2 0x9002a000c007800700260f841f183e507be0f74006853903de14dc13684450832105c20d841d0a6a096c12e825704ce09a41c2838307020b64129852103ca1504168813303aa0a240e6813d038a0a540dd814d0362055c0d38161033a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x200002000000002001205044000000080000012020400810001000240 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200002000000002001205044000000080000012020400810001000240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x384081810d03be02ac06a80fb02120b4c29984d509b607a4225821f07a6103c21382e104e2135c0fb82ef08ca09cc17b82f505e2083c0fc82e905c609bc16d834504d60d8424f45258002002c00480150006003c0038013000a004418783e107c60f941ee83b907aa0f5c00e8025023200c4125811d008608a410b8523022a045c117831307520e8c087839b0a6a0dc41b9824d04a209dc0928281026214941f683ef07e20fd41fe8419076e13ac133826904da095c06280dd01ce03d408380cf01c203c4081810d0156035407580ef01f6042426a84db043e0f4c20784270a5e099426b845308ca14cc11b8527062a0dfc129828702760a4c0a5815502be05a40b9817b030606340cb81a1035606d40df82c303a20b340f082d503d60b8c0fc81ff0a6e083c24e834504de0bac10082f305ee09c421882728a4f00040058003000a092c08e8523022a0c4c29a837106e60be417d824d04a209dc0928281026204d412a828b0526052c0aa815f02d205cc0bd8183031a065c0d081ab036a06fc16181d1059a078416a81eb05c607e40ff8537040e083c2478253091a0a1c04f852701460282299c00500220f5427a840309e114960058009002a000c0078007002600441f083e307ca0f7c1dc8119001a148c08b822f07520e8c087839b04ba14ac1338525087a10fc22a8467088e110c1e383c904da09a412d8533018e03ac06780f1014a039426683e709b114ce000800b0012001418783d507ae00740128119006a0104125811d008608ec1148523022a08bc189810f0a6a0dc41b982f905f60c24126825104ee04941408131026a13ec280821f048e14cc12a828b028205240a9815d02ce05c41518183055a06640d181ad036e07040e481d1059a078416a81eb05c607e40ff8537040e0824107852d09420a1c1ac839504a609cc248848f05ee0d5c17882708a6f002400a820505ea0bc4139843104e114ce000800b00120054001800f000a0c3c012824b023a08a42918115062614d41b88373049a094413b8125050204c418a837f0942094c1078287040a04ec0a0814902a605740b381710546060c1568199034606b40db81c10392074416681e105aa07ac17181f903fe0bc417a8271086209ca292c0010016002400a8003001e001c009801107c60f941dc83d7003a0464125811d0a46045c11783a90746043c1cd853506e20dcc126825104ee04941408131026a099429883e707d60fec20b84d904d209b406180f3019e040c05580af01f6135410f83d309ae10dc22984650a4a07040db81ad03460664156818302f614cc0b3815d02a605240a0813b05160a1c12a837f04a514ce0048015000a0c3c01282290a4604541898171053605e40c082ab032e06840d581b5037e0b0c0e882cd03c20b540f582e303f207fc2998311062e1274107820505ea0bc4139843104e114ce29181170752138c12c45358002002c00480150006003c00380130772003412584830492016c044811b00da024c13a804500ae023c09081250a6a0dd41bb837b07020944129828102620a1c09d8527028214ac0a4815302ba059c0b88529030614cc22183fb0a6114d60008009002a000c007800700260f7c1ee824d08fe09e41bc837d0706049c129812b02620a1c09d81410292054c0ae816702e214a40c185270a5614cc22183fb0a6114ce003801307c614b413445318016002400a800f000e004c1fb83b907ae003429181170752133405280e3020a033c078810d018203a408584d507a6135c22284410a05149e000800b0012001c009800500220c3c1f183e507ba0ee41ea83d7003a009408c82290a46045408b822f06260ea41d1810f07360fb41f783b709d6095c07380f5020e03c4081810d01d603bc07d810909aa136c10f83d3081e109c12a828d052a05340ab816102d605d40be8185031e06640d181ad036e07042978265058a074c2938345093e0d941b784c48a5f002400a800f07aa0f5c0128035008208ec114843d087e11542338501048e147a296c00b001200540078007002600441f083df07ee0ee41eb8119001a148c08b822f07520e8c087839b04ba0ab40cc81a3035a06dc0e0852b04ce14b426c83e7099a02940718105019e03c408680c101d2042c26a850307a6111c22284d68a5b002c00a800f000e004c002830f07ca0ee41ea83d7003a008c012803500820034021823b0452085c10181fd0a46045408b83130752030c07280f3019e03c408180a5015602bc07580fb099a13541f383eb082e087c1e9826d04aa0b9c14681ef02860b640a581e502aa0b440af81d502d207340e281bb0362069c0ce82b1030e149412d84d7054e10f421f829d0a02091c2508227062e138c12c452580120054001800f0086085c22984650792099416281d3059e078c29281fb04020bcc17b8271086209ca295c00b000e004c00883b9023200342918117045e0ea41d1810f07360fe41f984db099a030c06780a48a53000c007817b054605cc12d81690756057c12a8155051a052c0a145278016001c009801107c20f8c1f283b907aa0f5c08c8043042e080c2918117045e0ea41d1810f07360fb41f783f507fa1064275826704d209b408382cf021a078c08482d709b607b421382e505da09ba292c00700260f8c1f283fb082e09a413682d705ca07b2291c1130221) (ReplayFast.packedGroup 3 0x59c0b88529030614cc12e852b0a620ab413383e707f6105c0cc84d904d209b40d180c301e606b40678103036e02ac07d81c109aa07241e981d109ae0b34229846503c209c413982d505ee07ac17881f905c514ce000800b00120054001800f000e004c0028011061e0f841f183e507720f541eb801d004a0464125811d008608a42918115022e08bc18983a90746043c1cd853506e20dcc126825104ee049414081310a4a0f14216842f070a0e1c1298287027605040a4815302ba059c0b88529030606340cb81a1035606d40df81c7039e0fb41f783f107ea0ff420c84eb04ce09a413680c501ba03d408382cb019e)) (q (ReplayFast.packedGroup 1 0x92c08e80430a46045c11783a90746043c1cd853506e20dcc126825104ee049414081310a4a0f14216842f070a0e1c1298287027605040a4815302ba) (ReplayFast.packedGroup 0 0x40058009002a000c0078007002600441f083e307ca0f7c1dc83d70232)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x200002200000002001244044000000080000011020400810001000240 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200002200000002001244044000000080000011020400810001000240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x149c08a821f062614ac17182db04d60dac2508063011e026c0368093013a012c0448099090a12ec25f831d071a124a295c005003a00941148529021e044c2938115043e0c4c0fc82eb05e209bc102836f068a083c25145358016002400a800f000e004c1fb800d0a52043c29383d30a661334071810501e20434074810b09ae111428145338012005422185328a4b00040058009002a000c00780070026004418083e30772092c128811d0a460dc41268277024a0a040988529021e044c1cd8527022e0f4c1d483a3078a0d3c1c2834d0a66094c1348287051a050c0a5815502be05a429283e70a6a136421b80c309ae033c0554525800e004c00883e107be0f741dc8043042e080c294810f02260e6c08b83a90746095c298829509b613640a6842707f20e9c0ab826f04ce09640b082ed02d607d414f81ef02fe0b640c381e503220b440cd81d5034a07340d781c5037206ec0e181b10396069c0e9819d0a5a0ac412e45358002002c003801300220f841f283df07720f5c0218217040607f429182fb063214a408781130736045c1d483a307ce0fac1f98417076e1364133826d04ba030c07982e7019e040c0f780af01f60b6427184d303ca09641dd82d1053a12b40ea817d04c207340c281c5055e0af40cd81af034914be00080090006001c009800500220c0418783e107c60ee400e80250452148c17c8529021e044c2938115043e0c4c184852f072a0e4c18b8489008e01b402d805d00c2018c03384850922127c243840106d20d7c25c452f8002002c00480150006003c0038013000a0044180830f07c20f8c1f283df07ee0ee41ea83d7003a00840128027005600bc0188035047608a4291837105f20bec294810f02260e6c2938115022e087c189830907520e8c24e80630106023c04d820f00da021c049809d040a011c024804b009a013c028805300aa015c02c807100e601d403b80790112022c0468095012e0264100848b091212140fd8235067e0894197849b073e14bc246848f046e14d429284db018603cc0848531019e040c08683f307f6105c1db80b301f6041c133826904da097426984ef05ca0aac1dd822b03da065c25b84e905ae068411881e303560b3c0e9852b09220e3c24384a706ba0d1c29b843106a212c413082b903820b14132843f087612d425484ae8a6f00040048015000e004c1f183e5006a08ec29182fb06321314259846309920cb419584aa8a5700040048015000e004c002801107c20f8c1f280350476148c17d831908020d5c26284b30972118c1b584c9065a0cac25545258002002400a800700260014008830f07c20f8c1f283f7006e148c17c8529021e044c08a8313061208f420784b706620ca4292838f092210041ab84c50972118c1b584c88a4b0004004800700260014008830f07c60f941ea801d006a08ec29182f90a52043c0898527022a087c1898309090e1494253838d097e0d9c1b584c48a6b00142918529021e044c08a831306120e641cb85248a5f00040058009002a000c0078007002600140088301061e0f841f183dd07ee0ee400e80370496094408e852306e20be41268277024a0a040988529021e044c1cd8527022e087c1d483a3078a10b4217838504a60a1c1468143029605540af816902e605ec0c1818d032e06840d581b5037e071c0e7853304d214bc12b8531052a136c0a6823d084e0fe40ab826702c205ac0ba817d030a063c0cc81a3035a06dc0e081c903a20b340f082d503d607c429a826f09820c9425b8399072e14ac243453580120054003801307ca0bac17482e305e209b422c82708a67002c0048015001e001c009800d0a52043c29383d308820ff41fd84d7099a03a407880e28a63002c00983b907aa0f5c00680c30212033c08680a5020e13341f683ef09d514be0058009002a003c003801300220f841f283b90a52043c089839b0a4e045c1e983a907460f9c1f9841709b2099c13680c30596033c0ef80ab05a6135c0f4845308ca0b84138827303ee0bd4177452d800e004c1f083e307ca0fd41fe841904ce09a413682cf05ca078c0f682d68a5700040038013000a004418783e107c6148c17c85290226045418983090922124c200833d097114a608c822f0221149e005801300220ee41ea83d7001a088c1cd8113022e0ea41d184d5018203ec0678103014a03cc07a84d907ce13341f683ef09d514960008009000e004c0028011061e0f841f183b9004a08a429182f90a4a12442008527090a016c03e808900da021c049804b00f2023c24984a506760da425c45278002002c001800506020c3c1ea80350476148c1b882f90a4e018c04d806d013a01240258095012e1234249830b06760cdc25384868a4f000400580090006001c009800506020c3c1f083e307ca0094114852306e2129424e836906161234024806f013e01b404380a300ce020405084b909260db426245258002002c001800506020c3c1dc80250452148c1b8806100e601b4043804900fa020c246848506161272291c0010012000c007800700260014180830f07c60f941ef83dd0772008401282290906016c03e808900da021c0498045008e012c026805700e6023c23f82fd05fe0c141bd83810916122419f8317044a0cbc24a849304460d6c08984c5022a045c1888313093612941ce83690921) (q (ReplayFast.packedGroup 5 0x8040df81fb05860b940e882cd03c20b540f582dd05c609ac0fc836303fe128410782f48a83002c0048015001e001c009801107c20f8c1f283b907aa0f5c00f80370086085c294810f02260e6c293811707a60ea41d1853304d2118c1ad84310a8214c426d84d9047a103c21383f90442099c29a82cb07da0fbc20c81df09d609b416980c5019e02ac26b845304e20bcc29b45418002002c0048015001e001c009801107c20f8c1f283df07720f5c02182170a52043c089839b0a4e045408b83d307520e8c29982690a7e05040a4815302ba059c0b8817903020f9c1f98417076e1364133826d04ba030c07982ab019e040c0cb80ab017603ec07f81a109ae134c0d58453084206d41388539037e0bcc29582c305c607440f582cd05aa078229fc0010016000c00783010496094408e852306e2093413b8125050204c409a8529021e149c1e9813b05160a1c12a837f04a514e60008003000e004c0028301061e0fdc1eb801d00420094017803d007e01041148529021e044c2938115022e087c18983a9048a109c28985150486091c250806300da011c02c84c9064e12242458225046a1442296c0010016002400a8003001e001c009800500220c0418783e107c60f941ef83b907ae00740128035007601041258251023a010c11d8229042e148c1b882f9049a09dc0928281026214a408781130736149c08a8117043e0f4c189830907520e8c2998269098a015c03d806d010e016c02e806100c601ac03f8485093a12841a28311048e132c244824106060dfc243825306ba0d7c143849102760e440a0814902a605740b3817102f2060429683e707e6105c1db84d904ce09b412e80c301ca03cc15580cf01e2040c0cb80ab01d603ec07f81a109a606ac21081b5037e071c0e782cb03be0b4c0f482e103ee14f426b845308ca09c417982ef0a72109c28a453d802a003c1ea83d7006a08ec21e843f0a0114b60048015000e004c00883e107c60f941ee83b90086085c1018529021e044c1cd811707520e8c299826904ae14c414984db09b2052c21383f9074e0554137826704b2057c176829b02d205ec14e818302fa06340c28197031e06840cc81ab034606d40d681bf036e071c0e081cf03920b2c0e881df059a0b4c0f082d503d607c417481ff0a5a1154233844704e209b417985388a5b099429a82c50a5a074a29dc0010012000c003801306020f8c1f28359062e0c54262848900f6021c03f45398a7209cc1ad85368a730014187801d004a010c1148529021e044c2938115043e0c4c17b82f505e2083c174849d068a09ba29bc00500220c3c1dc801d004a08a4294810f0226) (ReplayFast.packedGroup 4 0x4418783e107c60f7c1dc801d004a01041148529021e044c1cd8527022a045c10f831307520e8c299826907ce0fcc1db84d904ce097407282ad01e2066407581a30a7a06b412381b70942070410781c905ea07440ff82cd03f2078417181eb05a914be0008003001e0c04294810f0226149c08a811707a614fc0a0814902a605740b3817102f206041c382550a5e0e841a283110a4a1224032806d008d1506000800b00120054007800700260014008830f07c20f8c1f283df07720f5c00e80250082010c1148529021e044c1cd8527022a045c10f83d306260ea41d1853304d214fc0a0814902a605740b3817102f206040c58195033e06a40d981bd04ca0b040e785410a5a14d41f383f3082e0edc26c826704da097406180f30556033c0818197015603ec07f81a109ae134c0d58465084206d413981bf05ee0b0c10081d1059a078416a81eb05c607e417581ff05ea083c24e84a1068a091c13784270a2914d60058009002a003c0038013000a004418783e107c60f941ee83b907aa0f5c00e8025008608a4294810f02260e6c2938115022e087c1e9831307520e8c29982690a7e095c298829309b6052c20783f902aa099c29a815f07da0fbc20c816909d609b40b980c502f6033c0c180ab031a135c0cb8465034209cc0d582f7036a))) (q (ReplayFast.packedGroup 3 0x2400a8003001e001c009801107c20f8c1f283df07720f5c02182170a52043c089839b022a045c1d483a30a6609a429f81410292054c0ae816702e214bc2a0843d08aa119c22383c9087209b412d82a30306149412e82ad0332068c0d681b7038207240e8853107ce0fcc29e84d904ce09cc06180f3059a0d6c21880cf0206078413880bb01f603fc16a82f309a607ac21082e30a7214aa298c00b000e004c00883f707720034294810f02260e6c08b83a9074614cc29884cd09b604141fc810d0216140a292c00b0026001400883b907aa0f5c1f683ef09d6037407080d509ea100c278453d8002002c0038013000a) (q (ReplayFast.packedGroup 1 0x148c1b882f905f614a408781130a4e045410f8313061214bc2998395062e0c5429d8489008e01fc036808700be01840378491091a0d5c24745338016) (ReplayFast.packedGroup 0 0x4005800900060014180830f003a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x200002200000002001245044000000080000011020400810001800240 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200002200000002001245044000000080000011020400810001800240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x13ac27783bd0a72109c29884fd0716138420f850c8a4f004408c8523045e043c1cd83d109f2102c1e784de8a5b00441dc83d507ae046401d8523045e043c1cd8241081e104c283841509de0f4427c4537802a003c00883b907aa0f5c08c8035007608ec2918115022e08bc1d483a3021e0e6c29b853d0a3210d42968241081e104c28484ed08de0ef429c84fb0716138420f850c8a5b0ee41ea83d7006a08ec29685270a02109c29c84ec8a7b002400a800f07aa0f5c01a823b0896114c27d83d309ad14b600a8003001e001c009801107ee0ee41ea83d7023200d401c823b0a46045c11783a90746043c1cd85190a6210d421b83ab084e13bc276852d0a7213ec1c584e108e2139426883c30a76137c11f85048a77006410d84ce8a73004408c8523022e08bc1d1810f07360f2c20384dc8a5b0084291811506220c5c112832f0a5914de0048015001e00441ea83d7023200d411d8523045e043c1cd846509ae0f4c1c483af09fe11e426f452d802a000c007800700260014008830f07ee0ee41ea83d70032009408c803f008208a42918115022e08bc18983a9021e0e6c28c8435086e0eac2688527048a109c27784230786145c12384a500c601b402684990686141426f821b099d149e00883d507ae00d411d8523022a045c1d483a30a6213fc280838b07b6138420f85268a6300940208229048e147a292c00b001200540078007002600441fb83b907aa0f5c0128119006a0104006823b0452148c08b822f07520e8c087839b09b61364207842707ce133405280e3020a033c078810d018e0334074810b0a4a14c42818459088a135c1e983cd09fe091c28f45318012005400783d507ae009401a8041047608a422b844109ae0f4c1e684ff048e147a292c009002a001c00983f708d611a4281452b8002002c001800f000e001418783b9004200341258523022a120c124805b0112046c036809304ea0114025804d011e024409081250a560dd417f830506ee0dec1c0825104a60a040988287027605040a4815302ba059c292853106220c5c112832f09320d0c24945258016001c009800500220c3c1f083e307ca0ee41ea83d7003e046401b8043042e080c0fe8523022a045c11783a90746043c1cd83ed07de0fd41fe841909d6099c134826d01ce041c17380f1021a07bc07580ef02120b6426d84d903ca08f42078427074e088416881d50a660994292852906220c5c24c8343092514960be8525030a07040c781b7033206b40d145338012005400783d507ae009401a8041047608a421e843f08aa119c28082470a3d14ae000800b00120054001800f000e004c00883e107c60f941ef83dd07720f541eb8025023200d401b8041008608ec1148217040607f42918117045e0ea41d1810f0736093423f8279060e0de41be8383024e094c0958131050e04ec0a0814902a605740b3852b0a620fb41f783f507fa1064275826704d209b4073810705ce03c408681ef01d603bc08482d909b613640f2823d081e109c29482d102fa07540c2818f0332068c0d681b703821494132843d087e11542338501048e147a292c009002a010c10b82c7058a070c0e981b9059e06bc0f181a505ae066c0f682df03220b94135818703f60cec15382f30a4a096c22982708a63002c0048015000e004c00883e107be0fdc1dc83d507ae009408c80350082003411d82290a46045c11783a90746043c1cd825d0a5e099c298853309b61364207842707ce14a4266817d014a04140c280cf021a0abc06380cd0216066c0d281af0372070c0e581d30a6a14b41e984ff09f6091c225851f08d611a4281453580120054003801307ee111c22185028a67002c00480150006003c0038013000a0c3c1f183e507aa0f5c00e8025006a01040068043047608a410b820303fa148c08a83130186039406780f1014a03ac26683fb082e09a413682e703de0b640f282d103aa14cc21e8467078e0f2428084fb04aa096c123821f051a12840a18359029609cc0aa82f702be08040b481fb02e60b9415281ed030a0b5c15781e303360b3c0d281d3035e072c0e181b88a67000c0078265058e070c0dc81af034a066c15781850a660e941d5825904b60a9414d453384aa14b414681d302860b140a581c102aa06dc0af81ad02d2068c0b9819902f60ab40c14531802a003c1e6843f04aa0994296828d03a6050c162814b038205540db815f035a05a40d18173033205ec15681828a5f002c003801300220ee408c800d0a46045c11783a90746043c1cd83f907e6136c26680c3019e0292296c00b001200540078007002600441f083f7077204640068523022e08bc1d483a3021e0e6c13382cf03c614b406780c309b20f9c26680e3020a03c408680e90216135c22284410a0514b60058009002a003c003801307c60f940068043042e029405584cd09ae0fec20b845308ca09a413682d703da0b940fd820105e60bdc138843104e514ae0108523022a0c4418b8225065e125a294c00b000e004c1ee81190a4608bc08783a707ce096412b829d052605a40a5815f02a9149e0058015001e001c009801107aa0f5c01a800d0476148c08b83a90746030c06d80e5019e038407880a50156034c06b80eb099a13fc28083eb082e0f4c1c5843d0a1a135c21a84e08a4b0014187836306a612fa291c1130221) (q (ReplayFast.packedGroup 5 0x52c0fd815505ca057c0f6816905ae05cc0f1817b059e060c0e9818d0396065c0e181a1037206ac0d781b5034a06fc0cd81c70322073c0c382cb02fe077c29482d306220c5c0f482e103ee14d416a81e1059a07441618265085a10bc138827305de0bdc17a82f1041a0ba424c834b04dd14d6005800700260014008830f07ca0ee41ea83d7003e009408c82290a46045408b822f06260ea41d1810f073614bc1f683ef083213ac1368107021a042426d84d9081e109c1d3822103d60b74171826b05d609bc1b0834b094a1264031806d009914a6000800b0006003c003801300220f741dc83d507ae0464125811d0a46045c11783a90746043c1cd852b06e20dcc126825104ee049414081310a5e0fb41f783b709d6095c073810701e2043407580ef0212136c26c840f084e0e9c29982590a520a7c0be816b030a05840c78157033205340d18295035a06dc0e082c504ca0e141c3825304aa0a3414345258002002c001800f04960474295837106e609341288277024a0a04098813502760a2c143825506fe094a298c009002a010c10b820105e60bdc138843104e514f60058015001e001c009801107720f541eb8119006a08ec2918115022e08bc1d483a3021e0e6c29783ed07de0fd41fe841909d6031406e80e7020e033c07080f1021a02ac05e80d301ae03ac077810909b6103c21385330a7a146429884350866140427f83db0716138420f850c8a5f002c00480150006003c009800500220ee41ea83d7023200d411d8523022a045c11783a90746043c1cd852f0a4a10f421f845508ce111c22183c7079210e429a83e707d6136406d80e502120384078810d01a6035406b80eb020e13ec280838b0a76103c209846f09da13cc1de83ad09c2107c2864535801600342668535020a0434085453b8016004c002801107720f541eb8021004e04640068523022e08bc1d483a3021e0e6c26c80c301b6039408480cf01c203c408680a5014e02a405680af016202cc05a80b901a603540778107099a14cc1f483eb084e13bc115853b07861344112853708e213841d6840509e514ee003801300220fdc08c80390a4608bc087839b0a7613a41e0852d09be08fc282452d80460094114822709cd14de1ea81190056148c08b822f0752043c11883c309a2139420483b109ed14960058009002a003c003801300220ee41ea83d7006600d4006823b0a46045408b83a90746149406180db01ca03cc08480cf01c203c4081810d014a029c05480ab015a02bc05b80b9017a034406980d701d603b407780ff020e13341f383e907d60fec20b853704720f3426b8435086e114c232852d0a4e) (ReplayFast.packedGroup 4 0xe9c16881670a6607540e681c5037606c40d3819d0326062429e846508da096c26b82a907a60f3427f82470a6a096414d829f054a05ac0c28161031e055c0cc814d03460a540d6813d036e07040e481d1059a078416a81eb05c607e4216838504e2094c17982f1051207ec175820502660b94137820f04220a0c16e834504f609ac24f824f06760c7c25d45358002002c0048015001e001c009800500220c3c1f083e307ca0f741dc83d507ae007c0128119006a0104125811d047608a42918115022e08bc18983a90746043c1cd852b06e20dcc126825104ee04941408131026a04e429783ed07de0fd41fe8419076e13ac133826904da095c06280e7020e0a4406780f1021a052405580eb01de04240a984db09b205742078427074e08840b3853302e214f4232825b09ae0a8c1e983bf079a060c27f818d048e065c0d081ab036a0c4418b84a500c6083c0368205009a080424c81fb06820b941318535057e0b540e481e1059a074229ec0010016002400a800f000e004c00883e107c60f941ee83b907aa0f5c00f81190086148c08a8117045e0ea41d1810f073614bc1f683ef07ea0ff420c83b709d6099c134826d04ae03140738107019e03c408680ab01d603bc08484db09b2103c21383a7044214cc29e83cd09ae149422982930a62))) (q (ReplayFast.packedGroup 3 0x13fc11b83db048e14d412c829b054a06140c78199034606b40db81c10a4a099416382c50386074c15d82cf04c2078c16b81ed05be0b9413581fb05da0804179826f040a09c41a4821506a6131a292c0010016002400a8003001e001c009800500220c3c1f083e307ca0f741dc83d507ae009408c8035006e0104125811d008608ec1148217040607f42918115022e08bc18983a90746043c1cd852b06e20dcc126825104ee04941408131026a04e429783ed07de0fd41fe8419076e13ac133826904da095c06280e7020e0b9c14880cf01e204340f78149015603ac077810905b2054c26d84d903ca057411e840f084e) (q (ReplayFast.packedGroup 2 0x8bc18983a90746043c1cd852b06e20dcc126825104ee04941408131026a04e429783ed07de0fd41fe8419076e13ac133826904da095c06280e7020e0b9c14880cf01e204340f78149015603ac077810905b2054c26d84d903ca05742078427074e0b440b3853303aa14f4232846d04b6135c1e983cd09f6) (ReplayFast.packedGroup 1 0x10016002400a800f000e004c002801107c20f8c1f283dd07720f541eb8119006200d4020824b023a010c11d8217040607f42918115022e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x200002200000002001285044000000080000011020400810001400240 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200002200000002001285044000000080000011020400810001400240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1b0439)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x80000000000000000000000000000000800000 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000000000000000000000000000000800000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x290459)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x200000000000000000000000000000002000000000000000000 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000000000000000000000000002000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b73 : plus l z d 73 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 73 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 8 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b69 : plus l z d 69 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 69 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 4 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b72 : plus l z d 72 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b20 : plus l z d 20 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b32 : plus l z d 32 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j14.mpr trivial)
  have b84 : plus l z d 84 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j15.mpr trivial)
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j16.mpr trivial)
  have b38 : plus l z d 38 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
  by_cases h_100 : (∃ i,(z i).2.val=35 ∧ (z i).1≠(z 0).1)
  ·
    have b100 : plus l z d 100 = true := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 100 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 35 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact eq.mpr (h_100)
    by_cases h_36 : (∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1)
    ·
      have b36 : plus l z d 36 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 36 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 35 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_36)
      exact peel_all [73,201] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b36,b100]) rfl
    ·
      have b36 : plus l z d 36 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 36 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 35 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_36) (eq.mp a))
      by_cases h_75 : (∃ i,(z i).2.val=10 ∧ (z i).1≠(z 0).1)
      ·
        have b75 : plus l z d 75 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 75 = true ↔ (∃ i,(z i).2.val=10 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 10 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_75)
        by_cases h_11 : (∃ i,(z i).2.val=10 ∧ (z i).1=(z 0).1)
        ·
          have b11 : plus l z d 11 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 11 = true ↔ (∃ i,(z i).2.val=10 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 10 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_11)
          exact peel_all [23,151] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b11,b75]) rfl
        ·
          have b11 : plus l z d 11 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 11 = true ↔ (∃ i,(z i).2.val=10 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 10 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_11) (eq.mp a))
          exact peel_all [6,9,22,24,40,47,58,65,72,76,103,134,138,144,146,151,153,156,169,201,205,225] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b11,b12,b20,b23,b29,b32,b36,b38,b51,b67,b69,b72,b73,b75,b76,b78,b84,b100,b102,b112]) rfl
      ·
        have b75 : plus l z d 75 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 75 = true ↔ (∃ i,(z i).2.val=10 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 10 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_75) (eq.mp a))
        by_cases h_11 : (∃ i,(z i).2.val=10 ∧ (z i).1=(z 0).1)
        ·
          have b11 : plus l z d 11 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 11 = true ↔ (∃ i,(z i).2.val=10 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 10 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_11)
          exact peel_all [6,9,23,24,40,47,58,65,72,76,103,134,138,144,146,150,153,156,169,201,205,225] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b11,b12,b20,b23,b29,b32,b36,b38,b51,b67,b69,b72,b73,b75,b76,b78,b84,b100,b102,b112]) rfl
        ·
          have b11 : plus l z d 11 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 11 = true ↔ (∃ i,(z i).2.val=10 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 10 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_11) (eq.mp a))
          exact peel_all [6,9,24,40,47,58,65,72,76,103,134,138,146,150,153,156,169,201,205,225] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b12,b20,b23,b29,b32,b36,b38,b51,b67,b69,b73,b75,b76,b78,b84,b100,b102,b112]) rfl
  ·
    have b100 : plus l z d 100 = false := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 100 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 35 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact Bool.eq_false_iff.mpr (fun a => (h_100) (eq.mp a))
    by_cases h_36 : (∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1)
    ·
      have b36 : plus l z d 36 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 36 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 35 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_36)
      exact peel_all [6,9,24,40,47,58,65,73,76,103,134,138,144,146,153,156,169,205,225] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b12,b20,b23,b29,b32,b36,b38,b51,b67,b69,b72,b73,b76,b78,b84,b102,b112]) rfl
    ·
      have b36 : plus l z d 36 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 36 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 35 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_36) (eq.mp a))
      exact peel_all [6,9,24,40,47,58,65,72,76,103,134,138,146,153,156,169,200,205,225] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b12,b20,b23,b29,b32,b36,b38,b51,b67,b69,b73,b76,b78,b84,b100,b102,b112]) rfl
