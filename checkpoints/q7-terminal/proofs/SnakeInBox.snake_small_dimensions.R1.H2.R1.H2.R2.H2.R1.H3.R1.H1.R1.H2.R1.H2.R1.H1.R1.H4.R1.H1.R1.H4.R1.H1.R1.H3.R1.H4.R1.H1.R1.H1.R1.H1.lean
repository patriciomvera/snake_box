import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4211067) (leaf 4522433)) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (leaf 39729766433) (.fork (leaf 138003676356763) (leaf 121509793849541))) (.fork (.fork (leaf 466329117457) (leaf 16084282273381965851)) (.fork (leaf 128108474212521) (leaf 56007327))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 18 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 871577492225609516479488327712) (leaf 44562194537))) (.fork (.fork (leaf 68723570810925) (leaf 56628540203047)) (.fork (leaf 4211063) (leaf 57842559)))) (.fork (.fork (leaf 130303738880045) (.fork (leaf 141304224768221) (leaf 25841409253391))) (.fork (.fork (leaf 70927023824959) (leaf 62129454243881)) (.fork (leaf 52615184480) (leaf 55597677))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 51 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(monoC true 16 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42548682827) (.fork (leaf 68727329300533) (leaf 4309325))) (.fork (.fork (leaf 470490374939) (leaf 97318524526761)) (.fork (leaf 136903762043033) (leaf 107211444477955)))) (.fork (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 69826572574799) (leaf 462973264647))) (.fork (.fork (leaf 54516201) (leaf 4588023)) (.fork (leaf 72018749857795) (leaf 138005018271867))))) :=
  ⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(incC true 21 42 6 (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 130303738617901) (.fork (leaf 68727732019293) (leaf 125908377247941))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 41206341687) (leaf 4292977)))) (.fork (.fork (leaf 105014166282395) (.fork (leaf 57236277) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 59930162339885) (leaf 1010224360840220446634527490072)) (.fork (leaf 56318661) (leaf 44532435656713))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4391265) (.fork (leaf 689) (leaf 62127843434513))) (.fork (.fork (leaf 124806583574659) (leaf 475457037097)) (.fork (leaf 54225993848) (leaf 55794309)))) (.fork (.fork (leaf 4407735) (.fork (leaf 43219853397) (leaf 772530199529286403885239697432))) (.fork (.fork (leaf 440421933773) (leaf 4489677)) (.fork (leaf 138005018599635) (leaf 472101184289))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩,⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 68725987057693) (leaf 38118957065))) (.fork (.fork (leaf 4538825) (leaf 120409073868827)) (.fork (leaf 56728311) (leaf 46732801187861)))) (.fork (.fork (leaf 4399639) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (.fork (leaf 95119231787051) (leaf 836910939368709852820780105746)) (.fork (leaf 1247920940039696207939779362936) (leaf 58384713))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 35 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440491) (.fork (leaf 139105066770555) (leaf 4407763))) (.fork (.fork (leaf 57731273482311) (leaf 452503003883)) (.fork (leaf 99516876496949) (leaf 69825498701911)))) (.fork (.fork (leaf 601) (.fork (leaf 109412615250051) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 467537224469) (leaf 85218258280467)) (.fork (leaf 67627146567755) (leaf 460020114175))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204444672183) (.fork (leaf 4506029) (leaf 113812943986823))) (.fork (.fork (leaf 455724622579) (leaf 1084509830362490931464203583542)) (.fork (leaf 42817151055) (leaf 1138971334737397541162416439372)))) (.fork (.fork (.fork (leaf 470893077275) (leaf 67626072629275)) (.fork (leaf 136903762026649) (leaf 107213323526147))) (.fork (.fork (leaf 4292893) (leaf 4243787)) (.fork (leaf 102815008776219) (leaf 141304358510783))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4563499) (.fork (leaf 54696447) (leaf 58384681))) (.fork (.fork (leaf 97318390046765) (leaf 4374829)) (.fork (leaf 1158785629363652716748094996564) (leaf 4325757)))) (.fork (.fork (leaf 4276583) (.fork (leaf 51809779796) (leaf 56630687899719))) (.fork (.fork (leaf 4588005) (leaf 55450203)) (.fork (leaf 42334217805837) (leaf 42145980485))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),⟨(monoC true 11 5 (by decide)),(endC h 19 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide)) (by decide +kernel)),⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (.fork (leaf 110511187370119) (leaf 67627952005219))) (.fork (.fork (leaf 57285435) (leaf 4407727)) (.fork (leaf 62125695672337) (leaf 4325659)))) (.fork (.fork (leaf 4456857) (.fork (leaf 56367819) (leaf 106115691307167))) (.fork (.fork (leaf 124801751244899) (leaf 62127843418129)) (.fork (leaf 476933612333) (leaf 140204578889951))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 128108608430249) (.fork (leaf 43756789853) (leaf 4407775))) (.fork (.fork (leaf 94018647187587) (leaf 53926305)) (.fork (leaf 139104664330421) (leaf 99513654485029)))) (.fork (.fork (leaf 112707257344075) (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946))) (.fork (.fork (leaf 55530505183301) (leaf 129207851573347)) (.fork (leaf 450892194535) (leaf 4374827))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4342099) (.fork (leaf 4424185) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 58384741) (leaf 4571561)) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)))) (.fork (.fork (.fork (leaf 4571585) (leaf 49796268086)) (.fork (leaf 55531042021381) (leaf 4506083))) (.fork (.fork (leaf 134702591025205) (leaf 40132468775)) (.fork (leaf 138003407790235) (leaf 112706183635021))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 18 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57056031) (.fork (leaf 1163737993836125587323841855574) (leaf 15940131898786537499))) (.fork (.fork (leaf 18143082831881) (leaf 136901614280873)) (.fork (leaf 871577491081897872010833952800) (leaf 96210421899303)))) (.fork (.fork (leaf 4440533) (.fork (leaf 55614063) (leaf 42682916941))) (.fork (.fork (leaf 31339772813353) (leaf 53565813)) (.fork (leaf 1138976170883397857448144502860) (leaf 921101138278652443468940214356))))) :=
  ⟨⟨⟨(monoC true 24 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 16 6 (by decide)),(carry (bothC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57465681) (.fork (leaf 67626206978075) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 69826438291535)) (.fork (leaf 16480603444543774819) (leaf 130307497500845)))) (.fork (.fork (leaf 56548065) (.fork (leaf 54663675) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)) (.fork (leaf 51407077454) (leaf 4473317))))) :=
  ⟨⟨⟨(monoC true 26 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 21 8 (by decide)),⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 453979579121) (.fork (leaf 623) (leaf 4358513))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 62125695672361)) (.fork (leaf 4210971) (leaf 1010214688548219814063071363096)))) (.fork (.fork (leaf 461496689413) (.fork (leaf 106115691372719) (leaf 42686259806))) (.fork (.fork (leaf 444985893593) (leaf 58203051)) (.fork (leaf 4334095) (leaf 457201197817))))) :=
  ⟨⟨⟨(incC true 15 31 5 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(monoC true 30 10 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 668530540958528860065840054278) (.fork (leaf 647) (leaf 55528894341157))) (.fork (.fork (leaf 69826975162455) (leaf 136905641205941)) (.fork (leaf 57662313) (leaf 68725718556701)))) (.fork (.fork (.fork (leaf 575) (leaf 4530727)) (.fork (leaf 464852542219) (leaf 99515801968661))) (.fork (.fork (leaf 64328477483107) (leaf 48051224604)) (.fork (leaf 137997233119323) (leaf 4243795))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))) (.fork (.fork (leaf 4276565) (leaf 140204578660475)) (.fork (leaf 70926889607261) (leaf 117111747322053)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 4972718) (leaf 911196409186092210184164016208)) (.fork (leaf 57105189) (leaf 4407767))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68727060930605) (.fork (leaf 15940171481205268579) (leaf 56187573))) (.fork (.fork (leaf 138001260109979) (leaf 4325729)) (.fork (leaf 69823216672815) (leaf 443643552467)))) (.fork (.fork (leaf 58022805) (.fork (leaf 4235779) (leaf 4489725))) (.fork (.fork (leaf 96214716899371) (leaf 4211071)) (.fork (leaf 53823291506) (leaf 53332690018337))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 29 10 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 641) (.fork (leaf 57613155) (leaf 22541129293829))) (.fork (.fork (leaf 53332555767837) (leaf 4432411)) (.fork (leaf 4374813) (leaf 4456905)))) (.fork (.fork (leaf 16228415060087103611) (.fork (leaf 4342091) (leaf 464449839883))) (.fork (.fork (leaf 129207986053219) (leaf 137997098901619)) (.fork (leaf 1158785629363652716749034520660) (leaf 52212482138))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56630687948871) (.fork (leaf 631) (leaf 437334549187))) (.fork (.fork (leaf 121509793800269) (leaf 4407711)) (.fork (leaf 4506031) (leaf 76425118900227)))) (.fork (.fork (.fork (leaf 18143888236565) (leaf 69826572574823)) (.fork (leaf 16516663028424859803) (leaf 138004481728715))) (.fork (.fork (leaf 4538777) (leaf 105015642808479)) (.fork (leaf 124801482776611) (leaf 100617059360903))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58399683) (.fork (leaf 11545476112387) (leaf 53332287348809))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 136901614297269)) (.fork (leaf 655) (leaf 53959077)))) (.fork (.fork (leaf 926053502972490749277473783862) (.fork (leaf 4211023) (leaf 473577759523))) (.fork (.fork (leaf 99517816021045) (leaf 583)) (.fork (leaf 101716972740661) (leaf 70926084202545))))) :=
  ⟨⟨⟨(monoC true 31 11 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 43, 27, 123] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 24] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56908557) (.fork (leaf 4424129) (leaf 48856629288))) (.fork (.fork (leaf 46734143692805) (leaf 55073325)) (.fork (leaf 935920755438411884356153589818) (leaf 64327403610181)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4424105) (leaf 4555177))) (.fork (.fork (leaf 140204713140347) (leaf 4243835)) (.fork (leaf 4555201) (leaf 55530505150469))))) :=
  ⟨⟨⟨(monoC true 23 8 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473315) (.fork (leaf 57729259741193) (leaf 101716973494325))) (.fork (.fork (leaf 593) (leaf 138003407855771)) (.fork (leaf 91818818592899) (leaf 4432411)))) (.fork (.fork (leaf 70926889525345) (.fork (leaf 16079778123998781467) (leaf 101716973658265))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 665)) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 52883652708) (.fork (leaf 100615985488007) (leaf 455456154355))) (.fork (.fork (leaf 635) (leaf 121509793341517)) (.fork (leaf 68727329169461) (leaf 4342093)))) (.fork (.fork (.fork (leaf 57449295) (leaf 106114751783085)) (.fork (leaf 4243763) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 69826572574767) (leaf 56531679)) (.fork (leaf 54532587) (leaf 72019286728707))))) :=
  ⟨⟨⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004481663099) (.fork (leaf 4227373) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4210967) (leaf 55401045)) (.fork (leaf 24740152582149) (leaf 615)))) (.fork (.fork (leaf 4309361) (.fork (leaf 122606352326811) (leaf 68726792233005))) (.fork (.fork (leaf 16516627844052246619) (leaf 139100905971885)) (.fork (leaf 124801482793059) (leaf 5014110))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 96217938911367) (.fork (leaf 54303183) (leaf 4407759))) (.fork (.fork (leaf 53331750395977) (leaf 99517413531813)) (.fork (leaf 58186665) (leaf 4301323)))) (.fork (.fork (leaf 141304358985975) (.fork (leaf 4325759) (leaf 127008023044231))) (.fork (.fork (leaf 54494462076) (leaf 457066963705)) (.fork (leaf 668530540958600925356459376646) (leaf 645))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 29140078370853) (.fork (leaf 4506061) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 138005018599603) (leaf 57645927)) (.fork (leaf 40134925950981) (leaf 4407731)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 569) (leaf 4497955))) (.fork (.fork (leaf 4587977) (leaf 464718308107)) (.fork (leaf 46732801122309) (leaf 129208120270947))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54876693) (.fork (leaf 4210987) (leaf 137997233119347))) (.fork (.fork (leaf 58384717) (leaf 140204578857083)) (.fork (leaf 57731273482279) (leaf 134705812644067)))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 40669405231) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 121509793849421) (leaf 911196408632676376074215096368)) (.fork (leaf 57088803) (leaf 67627146567723))))) :=
  ⟨⟨⟨(monoC true 12 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56171187) (.fork (leaf 4260193) (leaf 45501833335))) (.fork (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166)) (.fork (leaf 58006419) (leaf 4440573)))) (.fork (.fork (leaf 61026049810447) (.fork (leaf 69827243532351) (leaf 62129454227497))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 639)) (.fork (leaf 1138976170883411369896697167948) (leaf 4530727))))) :=
  ⟨⟨⟨(monoC true 19 7 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 8 16 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53332555767885) (.fork (leaf 4325661) (leaf 136904835801289))) (.fork (.fork (leaf 16480616639220310139) (leaf 120407194820635)) (.fork (leaf 45631544647683) (leaf 46843117578)))) (.fork (.fork (leaf 448073278175) (.fork (leaf 4276521) (leaf 58384685))) (.fork (.fork (leaf 4522491) (leaf 51944013910)) (.fork (leaf 131407277777123) (leaf 87421443301511))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 11 22 5 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(endC h 21 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 454248047345) (.fork (leaf 629) (leaf 4210999))) (.fork (.fork (leaf 110512261111943) (leaf 67627683438675)) (.fork (leaf 822024830477183337389646970892) (leaf 16228362279233740827)))) (.fork (.fork (leaf 4473241) (.fork (leaf 461765157637) (leaf 140200686117039))) (.fork (.fork (leaf 124802288115811) (leaf 445254361817)) (.fork (leaf 114912858317001) (leaf 62128917192777))))) :=
  ⟨⟨⟨(incC true 15 31 7 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 127005875314855) (.fork (leaf 58383297) (leaf 96214716899343))) (.fork (.fork (leaf 70927023743073) (leaf 55958169)) (.fork (leaf 4210959) (leaf 653)))) (.fork (.fork (.fork (leaf 53942691) (leaf 56628003282983)) (.fork (leaf 134705544077493) (leaf 653673446877058986333161201670))) (.fork (.fork (leaf 99513654485013) (leaf 4596271)) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel)),⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42336097181701) (.fork (leaf 129207851311203) (leaf 55056939))) (.fork (.fork (leaf 137996964552795) (leaf 4456953)) (.fork (leaf 1049843277800734667185996464168) (leaf 58384743)))) (.fork (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771))) (.fork (.fork (leaf 95115071070253) (leaf 4325755)) (.fork (leaf 4596271) (leaf 61029942616163))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),(endC h 50 true (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452368769771) (.fork (leaf 599) (leaf 91819355463811))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 112707257376845)) (.fork (leaf 53332287332425) (leaf 4210991)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 15935627749403353115) (leaf 56138415))) (.fork (.fork (leaf 26939175854089) (leaf 136901614280857)) (.fork (leaf 871577492225609516479488393296) (leaf 473980461859))))) :=
  ⟨⟨⟨(incC true 14 28 4 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),(monoC true 19 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440493) (.fork (leaf 34637770743823) (leaf 4473301))) (.fork (.fork (leaf 69827243728959) (leaf 118211393167559)) (.fork (leaf 57731273269289) (leaf 455590388467)))) (.fork (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 5218380) (leaf 53582199))) (.fork (.fork (leaf 106113677910169) (leaf 470758843163)) (.fork (leaf 106114751766697) (leaf 67626341195803))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136903762026697) (.fork (leaf 4227357) (leaf 69826438291503))) (.fork (.fork (leaf 16476099295160590435) (leaf 139104127393965)) (.fork (leaf 87421577486363) (leaf 463241732871)))) (.fork (.fork (.fork (leaf 125909315919971) (leaf 54680061)) (.fork (leaf 4301323) (leaf 58384669))) (.fork (.fork (leaf 97318390243373) (leaf 4407803)) (.fork (leaf 4309293) (leaf 4268551))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4211047) (.fork (leaf 56630151028807) (leaf 4506085))) (.fork (.fork (leaf 55433817) (leaf 24740957888517)) (.fork (leaf 435857973953) (leaf 121510062301261)))) (.fork (.fork (leaf 4391281) (.fork (leaf 57269049) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 851768033450220264447797690392) (leaf 141304224751809)) (.fork (leaf 119311441764553) (leaf 4243739))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (.fork (leaf 56351433) (leaf 106115691372703))) (.fork (.fork (leaf 5218911) (leaf 54335955)) (.fork (leaf 4506063) (leaf 62128917192781)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 476799378221) (leaf 141304358985919))) (.fork (.fork (leaf 55827081) (leaf 43488321625)) (.fork (leaf 4325689) (leaf 1183547452611514839356069757022))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel)),⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),⟨(incC true 30 61 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69826975162423) (.fork (leaf 472369652513) (leaf 68725718491165))) (.fork (.fork (leaf 99513654550581) (leaf 1168690358751333830316596461656)) (.fork (leaf 114912858317003) (leaf 1109271653573446052925511303232)))) (.fork (.fork (leaf 55024167) (.fork (leaf 4309291) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)) (.fork (leaf 125907840344261) (leaf 61029808365607))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel)),⟨(incC true 27 55 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 13 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 130307497681093) (.fork (leaf 117110136316053) (leaf 452771472107))) (.fork (.fork (leaf 14844413698051) (leaf 139103053717709)) (.fork (leaf 53002939) (leaf 121510062301381)))) (.fork (.fork (.fork (leaf 4227441) (leaf 88521357615255)) (.fork (leaf 467805692693) (leaf 141304358969537))) (.fork (.fork (leaf 26941189365777) (leaf 698225385127853240133640929290)) (.fork (leaf 62129722466349) (leaf 15935667331822084195))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 460288582399) (leaf 138001260044443))) (.fork (.fork (leaf 62128917192783) (leaf 475322802985)) (.fork (leaf 4522493) (leaf 4235779)))) (.fork (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 140202699579551))) (.fork (.fork (leaf 53746059) (leaf 54428711542787)) (.fork (leaf 138005152948451) (leaf 40133315338245))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(incC true 19 38 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 17 5 (by decide)),⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555265) (.fork (leaf 99513654485043) (leaf 136903761928345))) (.fork (.fork (leaf 4473289) (leaf 16223910910703919227)) (.fork (leaf 56711925) (leaf 47245819920)))) (.fork (.fork (leaf 133606032564323) (.fork (leaf 4374825) (leaf 137997098901611))) (.fork (.fork (leaf 58384695) (leaf 1158778375661147563935220793428)) (.fork (leaf 70927023825007) (leaf 100615582834823))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 26 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42414448713) (.fork (leaf 4243789) (leaf 4260185))) (.fork (.fork (leaf 757673105447744466510940487698) (leaf 136903762043081)) (.fork (leaf 80823165411331) (leaf 62129856897103)))) (.fork (.fork (leaf 16512158879041675419) (.fork (leaf 4276553) (leaf 138004481728683))) (.fork (.fork (leaf 4571545) (leaf 56498907)) (.fork (leaf 4227345) (leaf 124802288148579))))) :=
  ⟨⟨⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54483429) (.fork (leaf 62128917192721) (leaf 478410187567))) (.fork (.fork (leaf 37933755179011) (leaf 131403384971311)) (.fork (leaf 136904835899593) (leaf 55990941)))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480)) (.fork (leaf 4260175) (leaf 57826173))) (.fork (.fork (leaf 134702322065461) (leaf 91818415939715)) (.fork (leaf 466194883345) (leaf 4456897))))) :=
  ⟨⟨⟨(monoC true 10 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(incC true 23 47 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4243813) (.fork (leaf 1193447346517305449837751713954) (leaf 139105066262651))) (.fork (.fork (leaf 4522489) (leaf 4456873)) (.fork (leaf 58384765) (leaf 1138976170883411369896294056012)))) (.fork (.fork (leaf 64328208916533) (.fork (leaf 470624609051) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706)) (.fork (leaf 139104127590573) (leaf 463107498759))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 61 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel)),⟨(incC true 26 52 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4342033) (.fork (leaf 58384657) (leaf 72020360470531))) (.fork (.fork (leaf 138004481400955) (leaf 4243757)) (.fork (leaf 886434585716887172541300916262) (leaf 4440549)))) (.fork (.fork (leaf 55417431) (.fork (leaf 24740957921293) (leaf 41743278143))) (.fork (.fork (leaf 53188935) (leaf 53328528777233)) (.fork (leaf 4334095) (leaf 57252663))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel)),⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 15 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4587991) (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 56335047) (leaf 124801751228515)) (.fork (leaf 5014111) (leaf 113810124955783)))) (.fork (.fork (leaf 54319569) (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 96210421866511) (leaf 54628696190))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 9 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55810695) (.fork (leaf 4473271) (leaf 43354087511))) (.fork (.fork (leaf 440556167885) (leaf 29140078338053)) (.fork (leaf 827006209981051255601953849358) (leaf 139104933028021)))) (.fork (.fork (.fork (leaf 472235418401) (leaf 4440499)) (.fork (leaf 51132995575837) (leaf 38521659407))) (.fork (.fork (leaf 99513654517813) (leaf 112705109844037)) (.fork (leaf 133606166782051) (leaf 54893079))))) :=
  ⟨⟨⟨(monoC true 17 7 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 6 13 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 27 55 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4243755) (.fork (leaf 137997233119339) (leaf 4211027))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 58384719)) (.fork (leaf 4506027) (leaf 4243797)))) (.fork (.fork (leaf 140204578791547) (.fork (leaf 4473299) (leaf 688339999733882083300511727622))) (.fork (.fork (leaf 124808731320451) (leaf 65428391780451)) (.fork (leaf 50467438656) (leaf 128108474425541))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 452637237995) (leaf 134702322327605))) (.fork (.fork (leaf 69825498701903) (leaf 4972590)) (.fork (leaf 4407687) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 467671458581) (.fork (leaf 26941189365801) (leaf 136905775325399))) (.fork (.fork (leaf 62129722662957) (leaf 460154348287)) (.fork (leaf 138001528610971) (leaf 679))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel)),⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 24 49 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 4465183) (leaf 96210421899279))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 118210990497927)) (.fork (leaf 53689057392) (leaf 455858856691)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (.fork (leaf 68725987057749) (leaf 4342045)) (.fork (leaf 4424137) (leaf 16476112489837125755))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56695539) (.fork (leaf 127008962797667) (leaf 54712833))) (.fork (.fork (leaf 137997233135739) (leaf 58384687)) (.fork (leaf 1158785629216065251710269030484) (leaf 135805324288227)))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 42280214599)) (.fork (leaf 121509793800333) (leaf 67627683438643))) (.fork (.fork (leaf 1025081454921766890906921844766) (leaf 16223858129850556443)) (.fork (leaf 138004750229731) (leaf 4522393))))) :=
  ⟨⟨⟨(monoC true 22 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140200686117023) (.fork (leaf 127004935774343) (leaf 478275953455))) (.fork (.fork (leaf 7147429601283) (leaf 55974555)) (.fork (leaf 4260111) (leaf 101717107974297)))) (.fork (.fork (leaf 43891023967) (.fork (leaf 57809787) (leaf 39058595863))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4473305)) (.fork (leaf 466060649233) (leaf 1109252612881106658073752371264))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 23 47 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 133605898084451) (leaf 451026428647))) (.fork (.fork (leaf 95110776053797) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)))) (.fork (.fork (leaf 841863304062557166928214507588) (.fork (leaf 139105067032699) (leaf 4358523))) (.fork (.fork (leaf 65427989127267) (leaf 50064736314)) (.fork (leaf 4588003) (leaf 4276489))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53332690001999) (.fork (leaf 40266702889) (leaf 4374837))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 57072417)) (.fork (leaf 67627415068771) (leaf 136904835670185)))) (.fork (.fork (leaf 56154801) (.fork (leaf 44531361898505) (leaf 443375084243))) (.fork (.fork (leaf 62127843434573) (leaf 57990033)) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel)),⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 19 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 1084509830141125496230477217846))) (.fork (.fork (leaf 4243829) (leaf 67626072694811)) (.fork (leaf 1267728283084220674327277469824) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 4243741) (leaf 4211019)) (.fork (leaf 14844950634499) (leaf 127008827564131))) (.fork (.fork (leaf 447939044063) (leaf 4227369)) (.fork (leaf 103915728511021) (leaf 4440571))))) :=
  ⟨⟨⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),⟨(monoC true 16 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 11 22 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4358445) (.fork (leaf 114912724066501) (leaf 454113813233))) (.fork (.fork (leaf 42334217674757) (leaf 767577834835439091427274276902)) (.fork (leaf 92919001325703) (leaf 67627817787491)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 4424089) (leaf 461630923525))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 445120127705)) (.fork (leaf 53331750395921) (leaf 58219437))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4366867) (.fork (leaf 53332287348821) (leaf 96211495673871))) (.fork (.fork (leaf 135804116164807) (leaf 136904835915945)) (.fork (leaf 457335431929) (leaf 4571575)))) (.fork (.fork (leaf 649) (.fork (leaf 4374841) (leaf 30239724216359))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493)) (.fork (leaf 4563499) (leaf 112706183602251))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56875785) (.fork (leaf 64328745918563) (leaf 46734412161093))) (.fork (.fork (leaf 133606435217507) (leaf 55040553)) (.fork (leaf 4358443) (leaf 137996964618331)))) (.fork (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 58384737) (leaf 97318390292525))) (.fork (.fork (leaf 138005018534011) (leaf 97318389293101)) (.fork (leaf 65427854876743) (leaf 134705544192197))))) :=
  ⟨⟨⟨(monoC true 23 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel)),⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440501) (.fork (leaf 69825364418639) (leaf 4260209))) (.fork (.fork (leaf 112707257475149) (leaf 1064700371882249584611597336622)) (.fork (leaf 62125695688749) (leaf 1010224360840251973481320742936)))) (.fork (.fork (.fork (leaf 26940249612297) (leaf 106115557138605)) (.fork (leaf 4366867) (leaf 46173003905))) (.fork (.fork (leaf 53331750412305) (leaf 124806046703747)) (.fork (leaf 58039191) (leaf 4268551))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 118211393151111) (.fork (leaf 643) (leaf 53762445))) (.fork (.fork (leaf 54429248413699) (leaf 138005287166179)) (.fork (leaf 57629541) (leaf 53332555702301)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4506057) (leaf 464584073995))) (.fork (.fork (leaf 29139004465157) (leaf 47380054034)) (.fork (leaf 125909316690019) (leaf 54843921))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 737863646672391243276268879882) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 70927023824991)) (.fork (leaf 62129454243913) (leaf 135805726941411)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 633) (leaf 110512261243017))) (.fork (.fork (leaf 437468783299) (leaf 112713163448397)) (.fork (leaf 4292941) (leaf 57432909))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4276569) (.fork (leaf 99517815234611) (leaf 89619258433539))) (.fork (.fork (leaf 51129505521691) (leaf 1129071441495734758279226654792)) (.fork (leaf 62129856897071) (leaf 56515293)))) (.fork (.fork (leaf 4260113) (.fork (leaf 54499815) (leaf 127005338427527))) (.fork (.fork (leaf 7129) (leaf 85218258296859)) (.fork (leaf 48933166964745) (leaf 136904835899561))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel)),⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 871577492225609516479219892256) (leaf 33538661785629))) (.fork (.fork (leaf 473711993635) (leaf 138003542139035)) (.fork (leaf 109410601984131) (leaf 56924943)))) (.fork (.fork (.fork (leaf 4489665) (leaf 49259331630)) (.fork (leaf 4407779) (leaf 95115071037483))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4473257) (leaf 58384767))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4211067) (leaf 4522433)) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (leaf 39729766433) (.fork (leaf 138003676356763) (leaf 121509793849541))) (.fork (.fork (leaf 466329117457) (leaf 16084282273381965851)) (.fork (leaf 128108474212521) (leaf 56007327))))) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 871577492225609516479488327712) (leaf 44562194537))) (.fork (.fork (leaf 68723570810925) (leaf 56628540203047)) (.fork (leaf 4211063) (leaf 57842559)))) (.fork (.fork (leaf 130303738880045) (.fork (leaf 141304224768221) (leaf 25841409253391))) (.fork (.fork (leaf 70927023824959) (leaf 62129454243881)) (.fork (leaf 52615184480) (leaf 55597677)))))) (.fork (.fork (.fork (.fork (leaf 42548682827) (.fork (leaf 68727329300533) (leaf 4309325))) (.fork (.fork (leaf 470490374939) (leaf 97318524526761)) (.fork (leaf 136903762043033) (leaf 107211444477955)))) (.fork (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 69826572574799) (leaf 462973264647))) (.fork (.fork (leaf 54516201) (leaf 4588023)) (.fork (leaf 72018749857795) (leaf 138005018271867))))) (.fork (.fork (.fork (leaf 130303738617901) (.fork (leaf 68727732019293) (leaf 125908377247941))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 41206341687) (leaf 4292977)))) (.fork (.fork (leaf 105014166282395) (.fork (leaf 57236277) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 59930162339885) (leaf 1010224360840220446634527490072)) (.fork (leaf 56318661) (leaf 44532435656713))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391265) (.fork (leaf 689) (leaf 62127843434513))) (.fork (.fork (leaf 124806583574659) (leaf 475457037097)) (.fork (leaf 54225993848) (leaf 55794309)))) (.fork (.fork (leaf 4407735) (.fork (leaf 43219853397) (leaf 772530199529286403885239697432))) (.fork (.fork (leaf 440421933773) (leaf 4489677)) (.fork (leaf 138005018599635) (leaf 472101184289))))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 68725987057693) (leaf 38118957065))) (.fork (.fork (leaf 4538825) (leaf 120409073868827)) (.fork (leaf 56728311) (leaf 46732801187861)))) (.fork (.fork (leaf 4399639) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (.fork (leaf 95119231787051) (leaf 836910939368709852820780105746)) (.fork (leaf 1247920940039696207939779362936) (leaf 58384713)))))) (.fork (.fork (.fork (.fork (leaf 4440491) (.fork (leaf 139105066770555) (leaf 4407763))) (.fork (.fork (leaf 57731273482311) (leaf 452503003883)) (.fork (leaf 99516876496949) (leaf 69825498701911)))) (.fork (.fork (leaf 601) (.fork (leaf 109412615250051) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 467537224469) (leaf 85218258280467)) (.fork (leaf 67627146567755) (leaf 460020114175))))) (.fork (.fork (.fork (leaf 140204444672183) (.fork (leaf 4506029) (leaf 113812943986823))) (.fork (.fork (leaf 455724622579) (leaf 1084509830362490931464203583542)) (.fork (leaf 42817151055) (leaf 1138971334737397541162416439372)))) (.fork (.fork (.fork (leaf 470893077275) (leaf 67626072629275)) (.fork (leaf 136903762026649) (leaf 107213323526147))) (.fork (.fork (leaf 4292893) (leaf 4243787)) (.fork (leaf 102815008776219) (leaf 141304358510783)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (.fork (leaf 54696447) (leaf 58384681))) (.fork (.fork (leaf 97318390046765) (leaf 4374829)) (.fork (leaf 1158785629363652716748094996564) (leaf 4325757)))) (.fork (.fork (leaf 4276583) (.fork (leaf 51809779796) (leaf 56630687899719))) (.fork (.fork (leaf 4588005) (leaf 55450203)) (.fork (leaf 42334217805837) (leaf 42145980485))))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (.fork (leaf 110511187370119) (leaf 67627952005219))) (.fork (.fork (leaf 57285435) (leaf 4407727)) (.fork (leaf 62125695672337) (leaf 4325659)))) (.fork (.fork (leaf 4456857) (.fork (leaf 56367819) (leaf 106115691307167))) (.fork (.fork (leaf 124801751244899) (leaf 62127843418129)) (.fork (leaf 476933612333) (leaf 140204578889951)))))) (.fork (.fork (.fork (.fork (leaf 128108608430249) (.fork (leaf 43756789853) (leaf 4407775))) (.fork (.fork (leaf 94018647187587) (leaf 53926305)) (.fork (leaf 139104664330421) (leaf 99513654485029)))) (.fork (.fork (leaf 112707257344075) (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946))) (.fork (.fork (leaf 55530505183301) (leaf 129207851573347)) (.fork (leaf 450892194535) (leaf 4374827))))) (.fork (.fork (.fork (leaf 4342099) (.fork (leaf 4424185) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 58384741) (leaf 4571561)) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)))) (.fork (.fork (.fork (leaf 4571585) (leaf 49796268086)) (.fork (leaf 55531042021381) (leaf 4506083))) (.fork (.fork (leaf 134702591025205) (leaf 40132468775)) (.fork (leaf 138003407790235) (leaf 112706183635021))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57056031) (.fork (leaf 1163737993836125587323841855574) (leaf 15940131898786537499))) (.fork (.fork (leaf 18143082831881) (leaf 136901614280873)) (.fork (leaf 871577491081897872010833952800) (leaf 96210421899303)))) (.fork (.fork (leaf 4440533) (.fork (leaf 55614063) (leaf 42682916941))) (.fork (.fork (leaf 31339772813353) (leaf 53565813)) (.fork (leaf 1138976170883397857448144502860) (leaf 921101138278652443468940214356))))) (.fork (.fork (.fork (leaf 57465681) (.fork (leaf 67626206978075) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 69826438291535)) (.fork (leaf 16480603444543774819) (leaf 130307497500845)))) (.fork (.fork (leaf 56548065) (.fork (leaf 54663675) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)) (.fork (leaf 51407077454) (leaf 4473317)))))) (.fork (.fork (.fork (.fork (leaf 453979579121) (.fork (leaf 623) (leaf 4358513))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 62125695672361)) (.fork (leaf 4210971) (leaf 1010214688548219814063071363096)))) (.fork (.fork (leaf 461496689413) (.fork (leaf 106115691372719) (leaf 42686259806))) (.fork (.fork (leaf 444985893593) (leaf 58203051)) (.fork (leaf 4334095) (leaf 457201197817))))) (.fork (.fork (.fork (leaf 668530540958528860065840054278) (.fork (leaf 647) (leaf 55528894341157))) (.fork (.fork (leaf 69826975162455) (leaf 136905641205941)) (.fork (leaf 57662313) (leaf 68725718556701)))) (.fork (.fork (.fork (leaf 575) (leaf 4530727)) (.fork (leaf 464852542219) (leaf 99515801968661))) (.fork (.fork (leaf 64328477483107) (leaf 48051224604)) (.fork (leaf 137997233119323) (leaf 4243795))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))) (.fork (.fork (leaf 4276565) (leaf 140204578660475)) (.fork (leaf 70926889607261) (leaf 117111747322053)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 4972718) (leaf 911196409186092210184164016208)) (.fork (leaf 57105189) (leaf 4407767))))) (.fork (.fork (.fork (leaf 68727060930605) (.fork (leaf 15940171481205268579) (leaf 56187573))) (.fork (.fork (leaf 138001260109979) (leaf 4325729)) (.fork (leaf 69823216672815) (leaf 443643552467)))) (.fork (.fork (leaf 58022805) (.fork (leaf 4235779) (leaf 4489725))) (.fork (.fork (leaf 96214716899371) (leaf 4211071)) (.fork (leaf 53823291506) (leaf 53332690018337)))))) (.fork (.fork (.fork (.fork (leaf 641) (.fork (leaf 57613155) (leaf 22541129293829))) (.fork (.fork (leaf 53332555767837) (leaf 4432411)) (.fork (leaf 4374813) (leaf 4456905)))) (.fork (.fork (leaf 16228415060087103611) (.fork (leaf 4342091) (leaf 464449839883))) (.fork (.fork (leaf 129207986053219) (leaf 137997098901619)) (.fork (leaf 1158785629363652716749034520660) (leaf 52212482138))))) (.fork (.fork (.fork (leaf 56630687948871) (.fork (leaf 631) (leaf 437334549187))) (.fork (.fork (leaf 121509793800269) (leaf 4407711)) (.fork (leaf 4506031) (leaf 76425118900227)))) (.fork (.fork (.fork (leaf 18143888236565) (leaf 69826572574823)) (.fork (leaf 16516663028424859803) (leaf 138004481728715))) (.fork (.fork (leaf 4538777) (leaf 105015642808479)) (.fork (leaf 124801482776611) (leaf 100617059360903))))))) (.fork (.fork (.fork (.fork (.fork (leaf 58399683) (.fork (leaf 11545476112387) (leaf 53332287348809))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 136901614297269)) (.fork (leaf 655) (leaf 53959077)))) (.fork (.fork (leaf 926053502972490749277473783862) (.fork (leaf 4211023) (leaf 473577759523))) (.fork (.fork (leaf 99517816021045) (leaf 583)) (.fork (leaf 101716972740661) (leaf 70926084202545))))) (.fork (.fork (.fork (leaf 56908557) (.fork (leaf 4424129) (leaf 48856629288))) (.fork (.fork (leaf 46734143692805) (leaf 55073325)) (.fork (leaf 935920755438411884356153589818) (leaf 64327403610181)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4424105) (leaf 4555177))) (.fork (.fork (leaf 140204713140347) (leaf 4243835)) (.fork (leaf 4555201) (leaf 55530505150469)))))) (.fork (.fork (.fork (.fork (leaf 4473315) (.fork (leaf 57729259741193) (leaf 101716973494325))) (.fork (.fork (leaf 593) (leaf 138003407855771)) (.fork (leaf 91818818592899) (leaf 4432411)))) (.fork (.fork (leaf 70926889525345) (.fork (leaf 16079778123998781467) (leaf 101716973658265))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 665)) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))))) (.fork (.fork (.fork (leaf 52883652708) (.fork (leaf 100615985488007) (leaf 455456154355))) (.fork (.fork (leaf 635) (leaf 121509793341517)) (.fork (leaf 68727329169461) (leaf 4342093)))) (.fork (.fork (.fork (leaf 57449295) (leaf 106114751783085)) (.fork (leaf 4243763) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 69826572574767) (leaf 56531679)) (.fork (leaf 54532587) (leaf 72019286728707)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004481663099) (.fork (leaf 4227373) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4210967) (leaf 55401045)) (.fork (leaf 24740152582149) (leaf 615)))) (.fork (.fork (leaf 4309361) (.fork (leaf 122606352326811) (leaf 68726792233005))) (.fork (.fork (leaf 16516627844052246619) (leaf 139100905971885)) (.fork (leaf 124801482793059) (leaf 5014110))))) (.fork (.fork (.fork (leaf 96217938911367) (.fork (leaf 54303183) (leaf 4407759))) (.fork (.fork (leaf 53331750395977) (leaf 99517413531813)) (.fork (leaf 58186665) (leaf 4301323)))) (.fork (.fork (leaf 141304358985975) (.fork (leaf 4325759) (leaf 127008023044231))) (.fork (.fork (leaf 54494462076) (leaf 457066963705)) (.fork (leaf 668530540958600925356459376646) (leaf 645)))))) (.fork (.fork (.fork (.fork (leaf 29140078370853) (.fork (leaf 4506061) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 138005018599603) (leaf 57645927)) (.fork (leaf 40134925950981) (leaf 4407731)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 569) (leaf 4497955))) (.fork (.fork (leaf 4587977) (leaf 464718308107)) (.fork (leaf 46732801122309) (leaf 129208120270947))))) (.fork (.fork (.fork (leaf 54876693) (.fork (leaf 4210987) (leaf 137997233119347))) (.fork (.fork (leaf 58384717) (leaf 140204578857083)) (.fork (leaf 57731273482279) (leaf 134705812644067)))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 40669405231) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 121509793849421) (leaf 911196408632676376074215096368)) (.fork (leaf 57088803) (leaf 67627146567723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56171187) (.fork (leaf 4260193) (leaf 45501833335))) (.fork (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166)) (.fork (leaf 58006419) (leaf 4440573)))) (.fork (.fork (leaf 61026049810447) (.fork (leaf 69827243532351) (leaf 62129454227497))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 639)) (.fork (leaf 1138976170883411369896697167948) (leaf 4530727))))) (.fork (.fork (.fork (leaf 53332555767885) (.fork (leaf 4325661) (leaf 136904835801289))) (.fork (.fork (leaf 16480616639220310139) (leaf 120407194820635)) (.fork (leaf 45631544647683) (leaf 46843117578)))) (.fork (.fork (leaf 448073278175) (.fork (leaf 4276521) (leaf 58384685))) (.fork (.fork (leaf 4522491) (leaf 51944013910)) (.fork (leaf 131407277777123) (leaf 87421443301511)))))) (.fork (.fork (.fork (.fork (leaf 454248047345) (.fork (leaf 629) (leaf 4210999))) (.fork (.fork (leaf 110512261111943) (leaf 67627683438675)) (.fork (leaf 822024830477183337389646970892) (leaf 16228362279233740827)))) (.fork (.fork (leaf 4473241) (.fork (leaf 461765157637) (leaf 140200686117039))) (.fork (.fork (leaf 124802288115811) (leaf 445254361817)) (.fork (leaf 114912858317001) (leaf 62128917192777))))) (.fork (.fork (.fork (leaf 127005875314855) (.fork (leaf 58383297) (leaf 96214716899343))) (.fork (.fork (leaf 70927023743073) (leaf 55958169)) (.fork (leaf 4210959) (leaf 653)))) (.fork (.fork (.fork (leaf 53942691) (leaf 56628003282983)) (.fork (leaf 134705544077493) (leaf 653673446877058986333161201670))) (.fork (.fork (leaf 99513654485013) (leaf 4596271)) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42336097181701) (.fork (leaf 129207851311203) (leaf 55056939))) (.fork (.fork (leaf 137996964552795) (leaf 4456953)) (.fork (leaf 1049843277800734667185996464168) (leaf 58384743)))) (.fork (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771))) (.fork (.fork (leaf 95115071070253) (leaf 4325755)) (.fork (leaf 4596271) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 452368769771) (.fork (leaf 599) (leaf 91819355463811))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 112707257376845)) (.fork (leaf 53332287332425) (leaf 4210991)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 15935627749403353115) (leaf 56138415))) (.fork (.fork (leaf 26939175854089) (leaf 136901614280857)) (.fork (leaf 871577492225609516479488393296) (leaf 473980461859)))))) (.fork (.fork (.fork (.fork (leaf 4440493) (.fork (leaf 34637770743823) (leaf 4473301))) (.fork (.fork (leaf 69827243728959) (leaf 118211393167559)) (.fork (leaf 57731273269289) (leaf 455590388467)))) (.fork (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 5218380) (leaf 53582199))) (.fork (.fork (leaf 106113677910169) (leaf 470758843163)) (.fork (leaf 106114751766697) (leaf 67626341195803))))) (.fork (.fork (.fork (leaf 136903762026697) (.fork (leaf 4227357) (leaf 69826438291503))) (.fork (.fork (leaf 16476099295160590435) (leaf 139104127393965)) (.fork (leaf 87421577486363) (leaf 463241732871)))) (.fork (.fork (.fork (leaf 125909315919971) (leaf 54680061)) (.fork (leaf 4301323) (leaf 58384669))) (.fork (.fork (leaf 97318390243373) (leaf 4407803)) (.fork (leaf 4309293) (leaf 4268551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211047) (.fork (leaf 56630151028807) (leaf 4506085))) (.fork (.fork (leaf 55433817) (leaf 24740957888517)) (.fork (leaf 435857973953) (leaf 121510062301261)))) (.fork (.fork (leaf 4391281) (.fork (leaf 57269049) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 851768033450220264447797690392) (leaf 141304224751809)) (.fork (leaf 119311441764553) (leaf 4243739))))) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (.fork (leaf 56351433) (leaf 106115691372703))) (.fork (.fork (leaf 5218911) (leaf 54335955)) (.fork (leaf 4506063) (leaf 62128917192781)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 476799378221) (leaf 141304358985919))) (.fork (.fork (leaf 55827081) (leaf 43488321625)) (.fork (leaf 4325689) (leaf 1183547452611514839356069757022)))))) (.fork (.fork (.fork (.fork (leaf 69826975162423) (.fork (leaf 472369652513) (leaf 68725718491165))) (.fork (.fork (leaf 99513654550581) (leaf 1168690358751333830316596461656)) (.fork (leaf 114912858317003) (leaf 1109271653573446052925511303232)))) (.fork (.fork (leaf 55024167) (.fork (leaf 4309291) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)) (.fork (leaf 125907840344261) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 130307497681093) (.fork (leaf 117110136316053) (leaf 452771472107))) (.fork (.fork (leaf 14844413698051) (leaf 139103053717709)) (.fork (leaf 53002939) (leaf 121510062301381)))) (.fork (.fork (.fork (leaf 4227441) (leaf 88521357615255)) (.fork (leaf 467805692693) (leaf 141304358969537))) (.fork (.fork (leaf 26941189365777) (leaf 698225385127853240133640929290)) (.fork (leaf 62129722466349) (leaf 15935667331822084195)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 460288582399) (leaf 138001260044443))) (.fork (.fork (leaf 62128917192783) (leaf 475322802985)) (.fork (leaf 4522493) (leaf 4235779)))) (.fork (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 140202699579551))) (.fork (.fork (leaf 53746059) (leaf 54428711542787)) (.fork (leaf 138005152948451) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 4555265) (.fork (leaf 99513654485043) (leaf 136903761928345))) (.fork (.fork (leaf 4473289) (leaf 16223910910703919227)) (.fork (leaf 56711925) (leaf 47245819920)))) (.fork (.fork (leaf 133606032564323) (.fork (leaf 4374825) (leaf 137997098901611))) (.fork (.fork (leaf 58384695) (leaf 1158778375661147563935220793428)) (.fork (leaf 70927023825007) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (leaf 42414448713) (.fork (leaf 4243789) (leaf 4260185))) (.fork (.fork (leaf 757673105447744466510940487698) (leaf 136903762043081)) (.fork (leaf 80823165411331) (leaf 62129856897103)))) (.fork (.fork (leaf 16512158879041675419) (.fork (leaf 4276553) (leaf 138004481728683))) (.fork (.fork (leaf 4571545) (leaf 56498907)) (.fork (leaf 4227345) (leaf 124802288148579))))) (.fork (.fork (.fork (leaf 54483429) (.fork (leaf 62128917192721) (leaf 478410187567))) (.fork (.fork (leaf 37933755179011) (leaf 131403384971311)) (.fork (leaf 136904835899593) (leaf 55990941)))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480)) (.fork (leaf 4260175) (leaf 57826173))) (.fork (.fork (leaf 134702322065461) (leaf 91818415939715)) (.fork (leaf 466194883345) (leaf 4456897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243813) (.fork (leaf 1193447346517305449837751713954) (leaf 139105066262651))) (.fork (.fork (leaf 4522489) (leaf 4456873)) (.fork (leaf 58384765) (leaf 1138976170883411369896294056012)))) (.fork (.fork (leaf 64328208916533) (.fork (leaf 470624609051) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706)) (.fork (leaf 139104127590573) (leaf 463107498759))))) (.fork (.fork (.fork (leaf 4342033) (.fork (leaf 58384657) (leaf 72020360470531))) (.fork (.fork (leaf 138004481400955) (leaf 4243757)) (.fork (leaf 886434585716887172541300916262) (leaf 4440549)))) (.fork (.fork (leaf 55417431) (.fork (leaf 24740957921293) (leaf 41743278143))) (.fork (.fork (leaf 53188935) (leaf 53328528777233)) (.fork (leaf 4334095) (leaf 57252663)))))) (.fork (.fork (.fork (.fork (leaf 4587991) (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 56335047) (leaf 124801751228515)) (.fork (leaf 5014111) (leaf 113810124955783)))) (.fork (.fork (leaf 54319569) (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 96210421866511) (leaf 54628696190))))) (.fork (.fork (.fork (leaf 55810695) (.fork (leaf 4473271) (leaf 43354087511))) (.fork (.fork (leaf 440556167885) (leaf 29140078338053)) (.fork (leaf 827006209981051255601953849358) (leaf 139104933028021)))) (.fork (.fork (.fork (leaf 472235418401) (leaf 4440499)) (.fork (leaf 51132995575837) (leaf 38521659407))) (.fork (.fork (leaf 99513654517813) (leaf 112705109844037)) (.fork (leaf 133606166782051) (leaf 54893079))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243755) (.fork (leaf 137997233119339) (leaf 4211027))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 58384719)) (.fork (leaf 4506027) (leaf 4243797)))) (.fork (.fork (leaf 140204578791547) (.fork (leaf 4473299) (leaf 688339999733882083300511727622))) (.fork (.fork (leaf 124808731320451) (leaf 65428391780451)) (.fork (leaf 50467438656) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 452637237995) (leaf 134702322327605))) (.fork (.fork (leaf 69825498701903) (leaf 4972590)) (.fork (leaf 4407687) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 467671458581) (.fork (leaf 26941189365801) (leaf 136905775325399))) (.fork (.fork (leaf 62129722662957) (leaf 460154348287)) (.fork (leaf 138001528610971) (leaf 679)))))) (.fork (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 4465183) (leaf 96210421899279))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 118210990497927)) (.fork (leaf 53689057392) (leaf 455858856691)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (.fork (leaf 68725987057749) (leaf 4342045)) (.fork (leaf 4424137) (leaf 16476112489837125755))))) (.fork (.fork (.fork (leaf 56695539) (.fork (leaf 127008962797667) (leaf 54712833))) (.fork (.fork (leaf 137997233135739) (leaf 58384687)) (.fork (leaf 1158785629216065251710269030484) (leaf 135805324288227)))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 42280214599)) (.fork (leaf 121509793800333) (leaf 67627683438643))) (.fork (.fork (leaf 1025081454921766890906921844766) (leaf 16223858129850556443)) (.fork (leaf 138004750229731) (leaf 4522393))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117023) (.fork (leaf 127004935774343) (leaf 478275953455))) (.fork (.fork (leaf 7147429601283) (leaf 55974555)) (.fork (leaf 4260111) (leaf 101717107974297)))) (.fork (.fork (leaf 43891023967) (.fork (leaf 57809787) (leaf 39058595863))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4473305)) (.fork (leaf 466060649233) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 133605898084451) (leaf 451026428647))) (.fork (.fork (leaf 95110776053797) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)))) (.fork (.fork (leaf 841863304062557166928214507588) (.fork (leaf 139105067032699) (leaf 4358523))) (.fork (.fork (leaf 65427989127267) (leaf 50064736314)) (.fork (leaf 4588003) (leaf 4276489)))))) (.fork (.fork (.fork (.fork (leaf 53332690001999) (.fork (leaf 40266702889) (leaf 4374837))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 57072417)) (.fork (leaf 67627415068771) (leaf 136904835670185)))) (.fork (.fork (leaf 56154801) (.fork (leaf 44531361898505) (leaf 443375084243))) (.fork (.fork (leaf 62127843434573) (leaf 57990033)) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453))))) (.fork (.fork (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 1084509830141125496230477217846))) (.fork (.fork (leaf 4243829) (leaf 67626072694811)) (.fork (leaf 1267728283084220674327277469824) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 4243741) (leaf 4211019)) (.fork (leaf 14844950634499) (leaf 127008827564131))) (.fork (.fork (leaf 447939044063) (leaf 4227369)) (.fork (leaf 103915728511021) (leaf 4440571)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358445) (.fork (leaf 114912724066501) (leaf 454113813233))) (.fork (.fork (leaf 42334217674757) (leaf 767577834835439091427274276902)) (.fork (leaf 92919001325703) (leaf 67627817787491)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 4424089) (leaf 461630923525))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 445120127705)) (.fork (leaf 53331750395921) (leaf 58219437))))) (.fork (.fork (.fork (leaf 4366867) (.fork (leaf 53332287348821) (leaf 96211495673871))) (.fork (.fork (leaf 135804116164807) (leaf 136904835915945)) (.fork (leaf 457335431929) (leaf 4571575)))) (.fork (.fork (leaf 649) (.fork (leaf 4374841) (leaf 30239724216359))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493)) (.fork (leaf 4563499) (leaf 112706183602251)))))) (.fork (.fork (.fork (.fork (leaf 56875785) (.fork (leaf 64328745918563) (leaf 46734412161093))) (.fork (.fork (leaf 133606435217507) (leaf 55040553)) (.fork (leaf 4358443) (leaf 137996964618331)))) (.fork (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 58384737) (leaf 97318390292525))) (.fork (.fork (leaf 138005018534011) (leaf 97318389293101)) (.fork (leaf 65427854876743) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 4440501) (.fork (leaf 69825364418639) (leaf 4260209))) (.fork (.fork (leaf 112707257475149) (leaf 1064700371882249584611597336622)) (.fork (leaf 62125695688749) (leaf 1010224360840251973481320742936)))) (.fork (.fork (.fork (leaf 26940249612297) (leaf 106115557138605)) (.fork (leaf 4366867) (leaf 46173003905))) (.fork (.fork (leaf 53331750412305) (leaf 124806046703747)) (.fork (leaf 58039191) (leaf 4268551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118211393151111) (.fork (leaf 643) (leaf 53762445))) (.fork (.fork (leaf 54429248413699) (leaf 138005287166179)) (.fork (leaf 57629541) (leaf 53332555702301)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4506057) (leaf 464584073995))) (.fork (.fork (leaf 29139004465157) (leaf 47380054034)) (.fork (leaf 125909316690019) (leaf 54843921))))) (.fork (.fork (.fork (leaf 737863646672391243276268879882) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 70927023824991)) (.fork (leaf 62129454243913) (leaf 135805726941411)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 633) (leaf 110512261243017))) (.fork (.fork (leaf 437468783299) (leaf 112713163448397)) (.fork (leaf 4292941) (leaf 57432909)))))) (.fork (.fork (.fork (.fork (leaf 4276569) (.fork (leaf 99517815234611) (leaf 89619258433539))) (.fork (.fork (leaf 51129505521691) (leaf 1129071441495734758279226654792)) (.fork (leaf 62129856897071) (leaf 56515293)))) (.fork (.fork (leaf 4260113) (.fork (leaf 54499815) (leaf 127005338427527))) (.fork (.fork (leaf 7129) (leaf 85218258296859)) (.fork (leaf 48933166964745) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 871577492225609516479219892256) (leaf 33538661785629))) (.fork (.fork (leaf 473711993635) (leaf 138003542139035)) (.fork (leaf 109410601984131) (leaf 56924943)))) (.fork (.fork (.fork (leaf 4489665) (leaf 49259331630)) (.fork (leaf 4407779) (leaf 95115071037483))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4473257) (leaf 58384767)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [118368613908542942973958,984185451737702101558333458,120139825651574157971476,984185451792022408108281878,120139825651606370488344,127596536662731886634,127596536630518583345,116292382422731106390066,8451416384296620163979120693,8451416384296690532723298359,559878120757257931113495510918467671,147384471650,122368679916897112170,8313575523995877288760840308,3347527697054273456135469600886,36775956599,38386765944,40534511737,43219193978,44830003323,45366939772,49125494909,51273240702,52884050047,53420986496,53957922945,54494859394,55568732291,56105668740,56642605189,57179541638,57716478087,58253414536,59327287433,59864223882,62548906123,66307461260,68992143501,170744811662,7933077041267435314578821263,1895449268368,1901354979473,1907260625042,127989809984170758292,70363060031578063471875343061150,15624128417435807,15575371702440096,1038482444534174224814243,8451416384314775299976958143,303476245283290184458277060,1761687081161,8204768656978469449680130251,146312696012,170726461645,148996395214,145238757583,64907355517319433304240132390916304,115702014128147984322769,144700641491,2275064072654846713770461000619386356819918759701680353,37971087502987729356439623719227621,121467850038112489702,118260847290719539438,103009051139467647226095,121467608145554378997,1546346762942753162776418475827936876466424,2179109547496039597077731751637735090475778568187285758,281815159004974887521045105129060307200,559883588187146742138953175634088204,244597424051107799771622916636940865806,4586566354429101257452281882572462297377,252573684006177816238196290913606439202,8153984033592630577723019557,4482700129461215894136961126892461297959,281815158975264327168581929053797486888,150606221610,7923106419746847741335381119279,1840079802672,8315993375545137908655853876,959924146214113622600290614,974875963039274552627511,981369216953220314796345,987862470867166076965179,991109097824138958049596,7356828727185507732824659269435200897831558848760349331774,1906829233628789268760224428599329563179497323753771330,4479511246942883287180971623146208727365,89162127092199144606650601701643293897115918668107,15324652449206607,1797660381522,15320253865824595,37808897559263344393583656522289495,66777521439370740430017735266648,547041454953117720798898323748393305,2463368815891396524965253886115029513221703662145883,1031704150026294503215454,69236481321630906087779769586017,145237709154,1798198038884,1798735696234,311057201673539447808240220712296157548,150605697389,126769088193474859383,122729011869162672504,567164715057864448183450861143331194,125106960857369153920,1846523040129,1852427899267,1025170976152472486154634,121503641340619854219,1834710438284,15126698479161743,306806014093868873628156406454549713856738529682,110979053482423726641555,15478992077164950,1028742545615871454319001,1025495918658898573234586,1022249291701925692150171,15223485031092636,14682453367886239,145239019936,8451718616184010128357429666,134473048839004391865198345694923741438059707109797,20743052159596410192788860657480965740592833438237229203042583626418313226604529131858911680856067413647084274479764680577521,281811021314183953288591506789509632498,165333134916631357438408335803191534024847324623743403004404,6099008317469355430265308994217384920014119259963809177078054429390416059142650,337644682622688423273093138116352283131,15227865897734652,548827396413282917639214063354188287]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1379556478298248489760397390893606665079869695643043204561718872078417685035891646708493291589069705310765757112392861283440988787270505453643026938288950118196788684724224241107128355367781989667220378667438304863740388818155352542377359074042681147123995485944180584325333721023924098900028771776759253696152974821149318465556580816303960127543756881469924736554421646056006929181505883377815277618691630364326261491256772953249317397923832685286948657112908342991226194673650492851143584274357752754537997557367840633890807890021268502975714294845411032316262049029596075088798844143102649586121439454842367807601980959174619041830648284171567801521420843005110574663885610237860639564375647023601974240949235736751818271021390876356516855769879765825449938961624595549289981649467008529764908400020893979686784075099140807385876904520609710996710837735315515479391091932518937687358010273108344056493303469783530056430485766827482297868806552509672342513544271261026732034469097146209848353709140864247258768957384834406931042437054676617997672941178855371741759463815616778184290212943339780851558853997393896207980239343526067650302888832705979014911099199026458996000477672681136982314318113907494325570191995907936681195903426906884923774066195338009402026278753407269464443614563980872485535435623463637202013323149221480749678954239343752894894127712810143931582083604140319087288947452352877908584519749803103644776347374121149537210068425633169491911143398679090881716401280913964562117987831903520883377441494903763487976868772488821874493527990482788878652375344779926224280337703225266408955498405683159502598495702988598834814545563971897476668451402296246172858291701175665345308520060004911432411121958240782617257365055432503018307875699634897626737030658094255911465408490020019606880415997627926105921271147843562715500817990993032633081988958965236853121697375915262057292999571658622331435938467074391710158129919680251828692317316130866897829186675423659909693921493281625687819861539553834461667374664214829260646313981803909683179827392663885282496169302326202203530588178729952592173883364108605362760562699443427901629002147664522488332358882002474542759392441153234804640630021590760533449144418267820749933888938804624403664481726586548765397199757383158614502961510093951390590266004067865850437614497912020494964296589462384644503805217556272711284057466195158109216557413038236342897581775220301714439782927919389734482257630181595976370671752719898684204044008794486958233757291134478358438134986445446896787430441978825396067455918121782986189816456072478062112506757692091078201151032373197701152883368773495493421411510924796309189943124886337862004436711421641556797860053381696749590846155774980214130137194099189708676305156965965768374381641919237757642175174048341511766236981801587095874773969905685327629783731212647941158192987304020769043751143867858801601816623640729454632424998634917759403669431799469074869434794587475164383028760444498468550557804747642621085978463666448951171087094528601081335251226511370920857986780142197414265334940734037959113994211370927464890330566217498556151693313747438866266125093010542337751672809322615593870980985315791970238313313465143391586376652554282)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [121467801659600867844,15474204284391974,15421421283807783,148459786804,90882677945258400215863650415757043863914721474203512487433321524073013,123125328636371276342,160702828759445231709515636518265313858624540599905508033663585,1392042666323261786516983307639042188727824319119021846550457531694795705816345125786237569742973964232430589800876963863902038364870,15131114779873991,69235813989854400959545846600417,567185007398778506051506683612304098,412094234064215766092853796186501831172830451718394189166116427936975579212227104838373,1363693952990905858950929339494352974330642700723545098573583100,38682367038498999303421315741032926048949001,126764729727234609930,779715480163821961848913371475798953349708419718439396020399081174150419219,38682501290526603175637321275183071092642585,4721985020816235739213540194724495856426,1031664230066418248323891,1544543071196068588884867125147094755274978732817126199,576414187769016089404685779075404605,221997789259465972898250749747359191871,1038455442166899510088515,90882677945258400221852518750129751296983870997466661231228419102053188,3268289863133344097525284803397,730416145139295392617681729139864373028979547398476614,70581075010332554258768285504330,57003381317803621266705598980817587093056845648792,57004139461467950948881932758473788029012697027483,1051739546661867618931615,8480437402727610269727560608,567179788214572678761046820105851816,147386045353,3693336544184603595,27655175908999882493089003447763632782181906266812234439870786782596476673740907633359114572748,36707424001001085249352314232383174139286477,4615343940339763719919879951310,15227883614475215,765283548991366399401650723909289137978458830915851160873643099139684526566594298197488713956006660787302122104262924221379986505974043174343640,21265856197914095537522028699470039752834773965780128748,11691045905792690858694715480508431079123684719613521293891697742847]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3257808687845269716888182547352189117567600535941574403417184324450177572250288251431493345048455085795898731519777421989298123976055381599730153396819983968511689490549453671263077646705954929664750571928699260636185077166642295510539747353026470863215404273723063093169372688489680784621700606427241627109084448714702715003388477905482464708223214375195492456226128299694126801443021050243760583088450988276057350370636751391561487003600397252501817258500615547159498463728363522193729861067532523395994503214971848269574510995265589318144508221390906648111242858612367471003490482213477859669681297004403573875298939639812587903949484259861755742252480504119620801933701848881041925196721225250110578961233158633657454891063668749304181080818351747611055420117994418348779284585406825115732119711150674076996482484413745089927244669508903005301148252576563423325373785624709827868846893206895793060155027418609233977395469390350098511560436820777289068045834768076426748223731490665518202598778518335624492901441571225453128121142444776788367213240838527510216544248723252028053475327371067718287996514788164986673457896208207592846329439031568871425713367261043521676137537891926443971084793231425410074892062800700546137701392073608994864851924617176643397466524582653327140273788589388625010433971538308522391374018381106749031495402126496651315413887253452501553317725892843576570209236771309070777743924180257339107747101148017451751139356400629340389836748483354792259221905153195515934193996839957541600118166079328265218355172054050056196390194823475135134897151991365632063009499737318985730302749712041806619964095534824635458375957466161985658336780248182665102628854481320703728282517696223286720822203760377295470262208547938016687877895653129732770682013717575798039952637849543399619947972330535450542319553799612244427688427924861879400496700862794593902835557972810965140159124040026172652537497583290475756024611195026812500998651643415155103498339179320973334526153170780587042916128965552010880758492907759649047740382187511827203798190735856116031787140608590811007713212893954133069476668855010192476918694496252388706851121773734947738154342626218292368046762732154098446435580707063041221452800344711782522776687307566965718912652371529031080813030212717280912722277871244597285508185199122693079199675229132354763668573548349899422073682305263205900028545715749665020769813629584362013406786543176012384696335926362782108542607338061390487004660367349216911052429024722597882156719365958770527502748453917649321619763780860509748568533409206133427973496026069556823178023704693511750449551627552779799808829397488594605436651398908046782420786843909863285301895125042589659686335778764728451152146650006345401327541842789030268179898643023839691018302356773831546923765923422492185974435120348843447617951520005084594554422847816612216569979974312920972)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [225985959985051634747715398348646781957,1051739511868956834993190,125106912478857532542,89398875264,37440999681248359627212899617362448564196493,21332293111556207734601726883917981499227096578043286673,308768338320569638685837463156680318141639791762,15025548778312851,11403613522520160555147127256179033610058336822223026966941363478722626596813590715074742184306514311843810933684038945274130256890008860,126332331384838100275,15175076990784820,15570967213479222,576414167304315092601760240004044094,169549172548311161437196710395250355222226104308223447739656492817998419078439006913998879418839749339021211913280432346738721841079387097592183756250,303081509091134938580820626119015536092,125106912478857532899,1031664230066418248324588,3476711154544297163984598008754792014906581842660051170445395851988392631895578277041575423]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 6886668261925422602054751439470977193125279652874515245353022945019091510605768667886421792406559303032297123809606057277007141704157278900581679155256137650256057922647024046236940012541232124257137177089170426709465745383962314626839518237739657795769144661875930953260368505714150658675169079971903166898304890520498970211496203089720159253972876478157672523160689495683793325219687977980892962075143079040175862949559035512114862113934630737229015317869845621289196290050798734443798674593307979131011612220670920957976096153441715135762553573305310499073931062694899144784233005357503535888250856493005976281606857242256077774844145272838386556900331329255352861868573177194207726685926978088624347715705583745935566557486038027417664962733591028430877160798892067148181338244380671016925885164483743960764196741608521973204356004614601672642542195771319747851717137583135034290923407222338765266517887377295350948203701797887913016983357296138646738491230646648070133766584327780126023249016030495468890357341483906666292360415934909095521382593605942770966761529745351517795287998761906508582379813427791128306466343294601605429603372560181886416072891289020930704489798369785506568691593428640553665188045794581601459828047771533203260657155770358916314578099731924256179036803003927707380710910269673851507828070351261350610503911038297709837135914516263670773401784797672460479022210205122020525406518867195540850375173559542719775722732245659842240727392099195941059906899733196976752603050377730103499156262150217123728897708971710911989147641464026419384092217266830337884103249358591320053357950891847178116263078008833056126546283340743872687082332068257293508956311017784676923709540472013937581473392231152904669552057373677965623306319763828827575901432412003266115020376353015412298998295476728563431031995121214974591224352458600282784973206776182145294127258977235980953245390021272649710639613819218429266208604839333449942892992035361666450141791353840414517696844461520107257350692649055562540819289670752301092293898359491811225766120657360972830131602676028876697012129462559670811586575561794045249619829618275405492809324602264580037295247395052857434631738332627493782522336052759673890711533406562559230161628932615235357074069726774298102886166729151135217040675989906816896083899473242664371205840918951817469694866155900828123663145644343765975539722731781277573611184584328946445605439182944725979012934292905774633466946158984311270261665233827034132264986214064113943719104983700902911661744413384292612714217412910963771082153874108683163749620374678525761825090602170912732571950519259529633689026430511175802648506555372197760629361335019352306196058598744303243214930121051845412230686305269340822639720261479034353233901315803373386036019829)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [244597423605448176703030321461914473997,17228848493038744660099527828258672720603938039553456474163299961731651098,605596502395342859349655892801334785621373491425577478751914563109,229579516026061895519168188801417394868982202234223313043908351033483956899155536776827984049018430,1041998045708973755405888,8536047980341835442569942593,69927305056879083593766737876547,156517474458303209121830243986759581312872513083220066260217737759836896073445,199394179373058743697148950166381139687,233962301555045857633859777429498763034,431322805615704498229988698540511165540908199151075996808999767002933855724200094701364,308408148245346022007996475217749835690015693642763880834173653194295486188506997343016865470294009761395713286285957858790132894427879308,36707427988685072604099932943804354980321170,148458739603,1393964740100260887103775631151765384992666,14328880324446736367729677767931304810632865370960801029922779782140066296209708160935,69927305056287634861903425378217,302758918641572932101807937937879040707545634733,730416145005420137376698494945947303714536061382432686,128267647849109737891848533754132183424550251919176569642869283925792169946589538641291715293889425954746505165,311059716959742275538589418610991175631,15814509490020366214919100713110651720945556192251450684359119867642240225537730210584703420528571957647344,667452352125903806061938484955182462191550871963726958760019899688658997763794526693949226254777679735471118154405887]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 41910777518021187433854906224532754614168931540724122095769761922279638350740423226943428649949587675975169153066216399456271072511899670845859752437419876309843550141617302806440960757798907867510663629127752681655713192669392425162523789606807425599510905856242501337332498233343818461710942367010499369626671179292569479005593642404516512756920663116166834758756347033875043082881175300055712314074597942072023572382661015643247629682520163207285478756677646350356830515539445628412906879302143562854054524588081502335288050560504179648064940687612155436682209417006119245695757800429713772427578726933336669205323466039800987435351923609304501593169101530663860490544845395596987139997552197306674910326226710219802757619398100562296321561082881616302249105394507560839403120653415625486215630426650986779598772672826122684933064030881181694204010279573034418760791604318785036383887166950462047777743208817157155396422110072213571858193520355341769852748253095891853882233220051972983659535265304578358056651827480620055705400550818431564579698925449991610834764771846491824447401171891285638810522586948197972454050968306903680261122844733270157107023389688966169496819696524432542241222287439223500878667621480040955122256794237792935475328612759572140688685566418729091212821363825643639156458552247197866884001029026326482894798155440295980102219470671418608995314728651688501200197222632514113570712819113440880657739820977205334926974991828980976715237479068636420541949645464537388762208894895620417165956956973497692807258844182500747635112671504409965182586818784787866170400504483077169780614129212660655499849710655748078728491712080123096417831664671477830669315106240853303559419393598060753938017423171596305311696586094155113164772183588215296832016564223101614105405071499274693591201823493741018684011727726832311375769385350887529209929825641508552640772815249671275960941128107049200303093399147350013392423938636048524473002028827529588195908168152160284615976263910402491776398963581352697334558327873209530033860894349159335103702205339025079217356001453595765732697016516831436001443009798782237040164424362574389435749818053012322013767171673842852652161972933127646028916154031691554354913100610883322839519682415215329125823790359563705942102414168999721021041025307245195254903147212190916915547724168612830335740486483979152753032101576683795422317956850139268425710779094211836043106157767663890222394617236042540285102662884040501137151222805333040864835310668678484677962441091419262891126303447613379966954324408533559224780608418688221017464166262462172819865828034379798499905412163320042946303847234010922486730328608923674017397630972255916155961048779561927877298642258494791710819440526714010395500485256919603511056142041453)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [122296565148254541859,135573837958,302758885974465707691715445453916727257797335181,572681748346290966598018158214355095,69451935860136988395560926025883,127161046494980151471,4691412762077711676392349616762386487473,1051739115552189626390846,125143235944992741779,11403613522520160555147126955308704450509095946128433019642302140237925675683772739925918398604762620356654769974073291414646955733785066,316886680344778724224125929417160362267784518126,431323961569023170089977037769903275927472477391879910938740056358414361791500006988271,213516955441932922120834555743004695742819626072205138009275037795352669067761,2595938709389799019209150903853688823659101238172159]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 27808376822817018305943158869225591773510699562943157882559599711497704406471306299997381073436535310941115932223246894710564750326070156848577031092676363586036454074923187239594954726684570026032817222415369839792434144240428246366122100963794037476487340630174169903408013789071308420891423657842976352507302915812230581497957942484871420684513122349058909898140162131527400699399669719526638935313110178162502332762636813710882726254237891103858994001331195588119474234317997496078246993307693717186703185280586802057905946109433674074111438134104899128517868702298890531694491569109551581060682572536759044818011699468269629921143014969126211210383653890431512552894024222209216951292801588715102384069945342785233618487552147010091168823573576479127322656756562410162238714800376563343253419705086786306895748899548211919070771233150543668056169566958978918505966721277291305494616130490696418909775689663001536971392719390575409888926167171887121794509221663556972324967217233826471301145033277599091362377056084931845718902957028049383656941828834670964901389337210912015831805427578343398132581224717111225394263535509946197184204896885987512647321388265467183576114230035229499240004339226938631668921463281707825495494518275634103468272657168702631730104850302884778367316761538140141283891160022682413104855471365324408893064311099365162384203787918195264475610598904697083262585628654684743870747292609560284823549141257279693249727526038182241242945448160952920779239834673039725489381230720198514660196686757178380444094487612130341869596027947305352110537379588032203998163268963886854536214076710537054879347249580969566248020048260051913778440468035202146474887889122717012913008098745915377360725662948678903021946033988215780821992597431038595773118161862327623067960204490097902590348765238880885068408510532025018891439150298032165889901836243318597425608773099385892463858386957488751157583642571045392363712176955216881683672781294448955068299314453220280859225747597037411842410567097601562940044165662681485349826414370798154807270829883933122266535851050871564621738713050836236788628918262827814997048932025780500632309009788552140867380487670040706037050844229725534908708306006148988434292105154605826472246453048666583223999274793222373859937455844780580993949148023171952922598822107804935837178902430167673951522391279229016988219816944172657868098063215074478887874883361702501404655818831437706193236853135257587307569999044900450219723864572854191071254388150239858031435233889795036469895273556730959739260801711586283673489035173252774821827044610899574194689723724841269514814646210838582675081019065655532442291830997821664105988216068526954060571560497508781206892681321653235118383392976580879501837339199116)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [8398524109233535368553404939,8345329897430965788102203916,8015285767888661174575798797,126372767029025151502,8371927150906203168004217359,8121673306050084797419723280,8148270264377416997968910865,27585295333006009325259093646645780,1392042666323261786516983270911707086243786126236380983843054460478250890841001672425264310206849394665837227140234367232240886323923,305740289611161949215212099532488088277,19322383304432904974099893587598576388446033112893078379253,38682441475266792854423040603865357403101966,4692738435204877347167925724912043531028,1051738754028333201693470,128386126751916301089,70580990671228353688033663228707,578199019349436439635096395136178988,4692738435204877347167925724912848837421,8775354693970262656056729704309161585383432815853088163696184876890108328428951156328024328227355523710641655721597853,8451413137669663191098039198,801687818466560937165447774900174713655702490712842259892280769897155372505803207063743297559851845609797073608772394979713003258885041392013971516077976629473811444,240799865033945130852214276434918890203486850555095548221083775408070758309295973279295071334257113884542155139742227198066442238535652977746042714186282614122444694838159316374168392539135]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 239689001663977616710297177404363881357248418213867098202143320705593416035189577648151128827972816567800179535028342163540587109549841313263278516791974396700713656767955063810245856548924659333409616423331131828894204956785086479408154968059564307159024956852770070573392001491501769226207708318754992215791393286737882057421621280028375907351439629750300313037348851103315053705963119245764082533695975721375539663669574435949000476998074775811269352494967367240197886050287956560427739089074196036749885306766033768828182890170527766575839205003266025764764216340908056381286818043097249920831636258060897507498140472210062172040612758475598372086694022931382248008725534330065825326453723997927564962051377202135239737589642174727777710065078630203437065650439014338502062136272461482362734983811996990563558538200425056195435353392030931011980879039638461118961940301388098226230901667031708628413228444704495132063771718384944656547837024792586178079299024020959467592535955205719239235625338370073295227954489511193801367740111444754115892118678907138530847862323386849131886954972347922422759265828235823721518527475246540774966923683693780086146447847074017297353516613582943859640928985784050568957442781574801173737316112227883360396048489847604343276564027493203013300234082625799042707901400088875900919803755251865880843278107463489353308916730812014539251601963916733315249707194341132218396181828053174912216752521506091258236118428176228402606895478469633724544007274766340368643621645069148538773387060389976899061293627235890090608463668559724916330255755195253449875835367908112975741675224951818258614966596862965556570795256154166923671318777954583869812764818960426039459945875449267572727944587723122312108524283053665790066038440698055906041672329675051370768168472555027534303730606669039603943619073530365809715999183397931493311918702851724439752916317209248111404130754353242023890297930293744463891676269335487218178225429776499238327269206837482901701467487331492642219866272793819950619372947756672808392389622642536603576351982417352732379312367167629093725010263216213415221466028060339621295125519478293438985144365061628075583589185962624211904784674983457054802634276608884051271327235522013568361715812145739572501071164370291888995816844282863347126514414545182110789551148562904010874198364661614298978059523148336762496333019630887116868589323428252126506379393551757869202158150525568302168702719681189679945980904739152241808994419390437112098124887672123760199917272414142813242861933972375714198489401002436900855019743277908890920705060175869776157533976833793237583459078148880361292300726164472782667548834136413529829600796867697381850351279636311523565918325570972354870612768934110506786465587981466147957240963140291039479609360036128743227669)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3610478067038625717258453517753797141285115587553808799431755286544564984326102902868186473560348825767045228191136929276337418156096246974942341044263532132815280574643021602200846,90989004122520579011121121537226811674958311464208,15527370857258258,1041702896537121842109719,1041729071504341245631770,121503834854666345756,126764681347112181021,572763354057283750202980082289810724,123918058929422540070,4512127639276525464116153458089622773037,4971874301383395579727426821422,4587850793239128237902128547915696512308,69233814506534471240789254839615,124314230557874658626,567163407788337223271637043863461191,8451413137669733559842217288,69235813992955309446974990818633,7665625777811543762984175115595,121936281575574478156,150607011150,127161042247548443983,2603972876948478525307845899362831593364893601701220,3367337155829698736964179205479,537071723579411578328858675613361151336,90989004122520579011160741663113041916900956970345,4736606528769869814110629977566932475249,285804384960600707011213509683399040372,2439272292007333915841851488161085662436725,91502356859388080941145095043104783643158537673725025543438007510605192,2526479550425874612289507124983806653972608562321521711793550566972192524688206435386103158962640417293804723768328767871828684206268301286878,1948520165622974100903699131853962990306851707954767922207016886717648166876292583453226236623211830783]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2225974096506315706550386318790039248915960547306768435211477686961166001707716514699020011915279798823333101680891424220973703476048405462124017588911413599009236812157835949352293109262060665704234440756660922725866173721112299001650268691026356409804678776579429602091832711356658796375379309352157799486411878254655776300598218351058812455868764868994173680865284717254505090261677411488389148002529868856560535587156405222381526742527690224038518971101678099815738953997241368388339902337130347467584641148067590820588794722311565820713537718734036713648500194815526451180407708861773627363840452071569066746976736245441472327743471672459038698538200973101552413433470696477914169518973076062531437597803287904004696502500030791681269857869793579509900099758798600066057434252415739151768749270259424543307405674572029951280847758551064622364930229642123024689885574484911250816812678096588446172747526054495878011948590199582192552758111458113552439570068061944506118389798007563357137855336846046539203326179855740776344405531703906871423428406327795735214580945422830501588804917946955582064740954314496397667338735064216008914507828047436516895293854825311907747154545467247836027703063928144227259855854960801716263152499095981455825126249213285160438149718493666067412263985767341073082163747171509644837940091198989842994378199886282010815765973182540608779612396090765201966908566015608413341883489034336265654355956399220021172693465013394568239866999694579594584720275816619670086610507741107975121197739139603926793264738577420837505745143713681605078520232785415316156154133049495923774303442534042964520442536063094927913981998280247228835228351965423595333306460646849211494529428621239841789115479941555354989590670882683634052925862246097797327602405683061193408976812598390572830008879887499957399059653743340604170456382004276113670477509248756617456459479703544628774831121030035281772004860895626772090999312116656086433096785770118219672013532931483412624113842587121354579774991809321942652376149899507595110759639816604089244445234454324398542746476775970611980092483314502930470939755451344303670590304929629334816786833484616520126186318403033974547768052241556968912733850083348179745219937482610389905159787344565248273895994795946817396418063960170237000431236024520602382615398630365550363565367631698809273989820700279433200201882558733325767736770165078429356304709562448270547053411803117983049858470786422633279519792577444575868787270940825886543382579842787590419877632523562978807251389712964929859546815163338150142757284825432699197561535517098464208687789626284523040296653055152211409404607522914745139294757805220419055089509898887134009565747167786748593546335544735755720631419805677937268601578871916991864979351547669580242043960459891073877566995324822980864054949837706690910568318456)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [169927083291413792299436434437464243926243423612839475566779108945096776109495787787283871186406109363691649334200600926085029593,69235813985132034476676201389787,20402609887,174755438230887978426080964625106250420276018610168987524837,1870148247270,41945271053836209382297112546189032,67233245373428931195303618518763,567179817954143118950470444983328492,69235813985132070505473220353773,91502356859790158743184349493153305342591468599410451290391501816831757,70581075010332608579074835455761,1344005682906954889535208962346770114150218598298951454,20792928152339222979494403941371923968527877498113990475,57004986998691803668888944674686235299125120901064,225985960004830868458990729612585738185,308362720825077546577337142479756835406618591057725399607426647930286154892242636210107531171205002960976921311951598797929605036347858927,173107101640870383256997190808194329554807616656535527759857,1024875792218496114368504,574030063657961035619538396598127126514820363654963889172149828602859231266527035716198851535128008817021015465768255571992575]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 452772667362389948765290763188560998610579590496775947205178364013732622459957037899714726298408327518385988303897406603226872840515917013112937796169502824480453346280028003155414614424242255398899798556741992432497723947830077161696803721901395145810991490247206591835199158946561723897850735359841218153116341683948326156504654035659994873996720113002594689730873309538254305650142129507493461700003121292819939210472399410208450033870953704918581211316541912132959939962009526625863851886984899020538082370142620059555119039424120279791970026704885554218707568215981024705142607007029856395572380715145237206374750597182610902320888971306878525504246361019104555575773525645323875452721128504506162888890691117982819603710745698634486818459998759226706838292507082550444116817909915459300923369840142036339546564343832825211432607276647719388642734403650713482057897019566844652157446397592610585659856773985074885443724194525472791655496858348263048323049496775174070457298061174084113203269157554411253679408442894977871702605100268703338116045330398321492411275752149950461443448256868942826046074183381677584514446506552912119600233099859914615789332762326897406999383572170077018977705068642831278471829731664061048069319507761629473318862524841635014845239473364269758954800406121352531381060254879890897114873194575399111901179230904060558051606006864524529260676379445802174168461496347794328705452747846707841883803389535530596718466434230958477187576807055422582409755661541286509537127559050193842675023362365917911509807863797499367826350986257215381760308576354176407795625268471161382807257540732992907941853257935454484408088276537358885760890867953778132270837203319752771796929384542781220607564694089625172306145573382124123741171073000981175289141117828307921982387418442537826592072835822428302785797495074835272984354212268965199627214369896705327642771836828745769975975116661357163465191912791236139923962468773818809358453725080407039544407094385148681016272857836537946915237632567038046718695522136549466592885219977292340803225278967569916649866352673221385801142927008338581682929289892597135217403439723952782921705639980878276879188297986547650554353352081599578507551005364083763715829269623800316479854606241319517208688207978052617772451549974290827644304108281917952450942632324742901260168335470795990382292684859659537569566118671661031707902355733545916104336000690442575146448781455876813603086399773941057156017815843070012137253713065383575542394192779000736352394392092063410403865156829140386881049135857951891031224535934988773101083023046714779204422933931335412858912565920819738140722168902090790769237877427330540788827134116462023533530473577454529455508668488962855470877152679209222664823959506109742138737518929832809066037422866657739803516)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4355858894011617780503027506495912892866636,4355858894012657621121807555175727964266576,572682221933314116438563186411675732,37641933694467473947428850400360941822096995978726245069265948233677509142119462427991641988672484383700732855838922877916842895188288,15623750214066500,271179793743935201531046476141237641548,145237975385,567179788214567956376512165334589789,120674974606304747871,69235813991036703948119510983012,170730660197,38507006639033168183617315625813583937569164346243499840719137862829270990154817622380114003376975932067118913658880792327482832429423,1458264375629132490146693978612241194786260783512754266915166474458244735833450945232378725458005149858889336134060876800419772019555007907639597824319894,140939796887,119243663258979848167832,70525661661023181162414181553553287766111602090399,4736615763168766612058005986942802567585,19322975963078809724734500626296294841442391484702372503984,4692738435204877347167925724912848839089,287934734822155387854571509874017708218511732777395,287936162069858064728390949739498662776686474699192,578199039156478248738720929056661948,51806890631090587088988093709704430484040316651751932889605764144517615450969612767,120540930528,35682673386028880073505105442300132129100931558,14730843690869223,319666095633100226779432555991948070468523060126238983809484824428970674379703721562327427563105206348558766693495385200407040580405862911]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 66397092086111071100539603309103229522739394923627838719611322848659930587565883046423318752101631634590040773864160469198385826602884457625778032896455689860360650331822413430210221566920509531685161022453865272387024818467794604999848509578939938768051844903013589552808034855694724116831282383747879155007325443043244947392479696510881457244534634408693858221567600014203767092498239089667289562960492082303531831297215807485303239696145951753360865492524911644449894844863060680061708491173644552964063650115854575605904659440953389421681536309275955107154922637675246564199049775985734758999155674367647122893685257466088609536425685049426778609099341911706343856572980947070237891563078978831467728059544816721482363108012983786244757448628297028729720732579010104267402871973402918823946915875520101112418533292724866357425694982208710277916995581981634016612306380687753228306769047414255623134507753023447571421662313168218523039665990580968703205439592925656614790721848560086024879169440779234997616668229871518445534971629786236188157063311351545479929413663113503632253078580409923878960926279974299080875496132866104836926589548247138465349553472067040863464247157787683730610529378671516281166441220968508583618465452025007561926029881541041562528148697588587205200906127102012721818867918443489315640175078492188692476938866311412057386552979098130405647779876580672089938602323920628806493374211213374375650891511188738850319158613453853197030306668453107976587586721534797171940460471792687191990140728768701725343619345441712390684561725718215569778942915922995093687174673457578097550022333947450371292852467988254776406095188688023143587077059609885604629391689527863386083527515250034018671931770376696120535180083844729788389237413939591786542099448529908002591403738100982819014359158539533518750540966975167947580521949866240908604930208130574552214052315747597318447071927403491588397761112478960148748015171967812083995612106374154881342274651589614209842311336368941488867500504113937038113260997850013042473035023729631797624598156075878822250205765723978562079857928154640906907443850396044609522017352839535320882246078994343829881931231502673253325953590744849228112432148425661007528087117536789375223427692279508075574251786613772748222272464211291047715419897894295181722793835941192647861923131372628385927359349797558281845283438129460982027760032998273596100500787052282667676506835558713115443621722874644516374164611938698916448045001593971621030864368452214544187494126977395835775444710136422096842747020459228680269930773908776758996045215263668507833674443849794761287379153622226558699606743769998809748178934959859161021015450145223465437125215137873712570023657862649056057902772116959298742518519724138613122221472852536849179108095845367424540580012177825150829624429789728)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [297762730898501753850008625134205674039,78929697505426987951793208888932010937920818782783,37696894725716731285032002394765422208557635,2504683176903579057889618163733852709919296049521281,145237189406,219333248337025400654317630065960133407,69235815202176403069772645081914,69235818830280045900932190643005,4498792517521652513444419076240152011635,147387622274,11403613522520160555150822096100297377636447491797440749861596089980790172476267456479675930671461241777028994471882361126955897048900532,4646202636602129859663473019344623543232,91605865667002652217383172975306206955721805949489856105423811,10622636995438159480446534044050543900424806854673458300159952466224074,3541593755109409609580114039675261524635678899391207077841169288525428600718573040122700610309623118741504777391862169047710398244658407274533146538811330676938074964020267000636388,1070381033282791436533143211041942223708879879895710581742599013132682108344371549306336081747572820711909069333104702087315399463135928194406043580138795076222703912821477283445654290851438172758276678655]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1832173352993824915903236479414358245235479254228135198948425404920746522137019906941232125217410156065406205388552096577523228265649502849617184896810743940113377383428582484397130987398028405706363846672273891208084877608035108117239065077384686316602763993486620080170329653665160771194087885503755940499577002228688207947722626173400582377102371592936391158204738387264332360117354381926916897228797947673483733747114758034126131253150192537067821042763954308784304880115381012443602748481300663021624337872730088998787252335927810947266536048774642426142529194360918843744206549285891279843092939449503690857132742159049503882625669989212583455680164682494982896430632454382782292314259979586570033247787732034749777595932771141462443460665521177016070140134862256187408860740798018769830033560565159071518828628276097840256328149897489165563069796954127272641978950766877480754359343648787654465229899949806381961638647236037295201238548699267556109337639760962216880795176039019394477419524298604390941355755184292851228160795842580517691442974317897258960716607391891268124105046484157545401486777238972677746384622893104716312751274958850635974022285760279964431405915046336425271005367955104036227600411212972306407214154987233689602437202683508590894968258011367585247801236071301297939029439905729635994202768705757938997729404481897973494389887378274725796584680208857598821378346889048261304555240045594465244253769996376443014505533120823611739795270235222052462218293487722959282592157720905573732832926325701726095646910419633246195210676264416633864405055779387947817985067733136123610987495796859864599362985220660780865092579138141182295455112205776893859791846687569584677405664067626995213537379428454011530119897121774300540009136304135224182374094088355770493091207216060650262449108872211693008811854959788034996181002512601369590547699034097124326439093193223100351170782334578829010111814620494413839335278116040834740209096397791992797065544984710089312330626602981360338527281904559574218085777153501657293995754734842987456637621137793314629622356710484526178923144768532285995732927743757761541937036594237918655005395581862935567542072195461255969247387246147024037484367682551493196551305730381995853940173729848286786918240438155497376237861514588524890409262652770540089458968514375738958066391085414487683737624099600391293031757662199472001145746360829063499717653573810651512621945128590057967382589933388146145988560749492039548802979300886848262471897871386344842575128634374935791077629906628089944915638322304866142481094148808173559837889296974092277499137355806033062551423887483165171278839902576390639843146874138161945488406688352495249035970125913547830826125275286125347270790965274932614834190314796635889019571633985056709358919716794998584199610424)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [281815078043705989663732045959830709371,15623756119844086,121900248380509005047,1392042666323261786517434337902868332231011656713554779035839366452733175351106867246054190755792279306214750677824680064957013927174,46710269192,1038482426519775446148368,297762730957926503398663511738679305489,244597423575720690355786573903256003859,1798197323028,1785849226517,122296560900822836502,1845984666926,1038482372476579113149743,1845986108721,1857798710578,140938356019,42269611266746657269405941041079605,14808364562631199524194012085828302203164730682,271180036934751020713509114522490381628,244597423456874819511891398246761243965,1031694024579704590017856,244597423595527730689330853911855605057,64987088914678026340640730752322,8451637450077511537241466182,14836409692431687,128386078372599276877,36946603957009910597696744397998973515834705,67037232481264139153659410851159,66819355034349912225277164987736,37305942136478421615114067983446920747132251,37545500922790762293392283707078885567997277,15276268031681886,4479511246942883287180971623146208732511,8345251977951424170941326695,8318655609919902329097790824,8292059241888380487254254953,8238866505825336803567183211,283144549279841255679351079270186558830,124314375698778891633,147385460082,4338039321449963725856814867827,4337971620718603565688125334900,148459988341,123918058931033351543,297767842154853557047076794422966363513,225978739130287441632479847558395635070,303467979844908465599128963,69235813991036703948121926903172,8451637449356935600889210245,38682441475266792854423040459743572257482118,36347989608005851935649620457170311,27585869709377320450984302746445194,37971156855437289494456716139046284,34400759437766595860423767918650765,297762730957922875883280830919040050574,24015403004543931401038843736171919,297767842154857184562459473043582363025,1208811252490964544870084550594089490261401,2614616411533125878225601504666,4516285764802221305012859184539,321692972949234104031969997296585811356,3307908780684086572792720860573,3307908780684086572792722695582,236621000826574076888484617188686308768,3248480404358026903089244677537,5070913132336882697309109888418,3307908780684086572791647118755,3070166259093691435659924546980,288462110706147077643479683010251007397,237950228842168451241629766703257953702,4654951975344502349295367431591,4635142517454610866992379995560,4635142516864261006841076131241,247256204075952750948333933133501703594,4338039321449963725853593118123,4338039320564501984921908880812,4338039321449963725856814343597,3406956072347351475513652422062,4575714140242945341170752366000,3367337155829644687171580994993,27585315112239720600590357585601970,11107018054345552226680508951688139331301647797,8041882135920183016419337654,1810548303287,1834173507000,1869611312569,1881960850874,1894310389179,45434994447018386152554990564091324,44786076203709068153779755927020989,42837340469862738669863241236424126,4736716620114328340358944851130610755007,352258076017783333585737262795894171072,578212002633638396551788109022766529,350930876540270651635100593584320816578,42837697076396882880950791602775491,38803245693227757678421519636638503999546820,2874872264247390952104575085562689161176517,350936555694264008684753275828303766982,44217990394058842542234905365325256,44218069622222537542325996582741450,44218049870799285927118155486930380,44218168734806821381909232891012558,4331965884616519511943952929877265589713,139865728466,139865794003,139865990612,139866056149,2836760639152245844196677129530331121493463,42269433000960491897992718200415705,42269789607494636109080268566767067,138791069148,138791331293,138790020574,138790282719,138791986656,138792117729,138793428450,41944914447302065171209562179839460,343623854507069263137482427995545347558,343625801717446971383782336996761871848,145239287273,43893650181148394655126076870436331,150606685676,142551328237,43081085991640702926038158618207727,144159581680,356910374003030539140900587506875377138,43567685481380364176538565123384820,43567764709544059176629656340801014,356912402521302773063167725355582367224,44542568424457712653901311507506682,148458939899,44867027501375695995801217406477821,44867086978116139380684467528082943]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 138383321990007436584537893686561672452879995655146542943950209145169302608607296844748569571203911577422208182898524058573776627260435969871632052473810704841550475914148885611054013801437840768763541719538522113185362653521669187537993410919428775976312659254720604972257105816507093051014098347240581375822680182687507182736452427369095011926615239998839514164521794229122097541258852139194442780232150640874034584236832254877451190513455717754858049361279642324838353192000850524007892581282641446954705104432533479898743003506563890690224771623065153794673343172510357094137984022153377642431675749438220515835635059075910732117453729558685062880981019607011814892354491430964167629610993469202398967436516552506938344803542066413556459290372508599622102439056584901605774478243852931377815607088871400281605984576864656488321012174365495570741683783641218447132654552869210816163880375572811378410196579797885422655538475658947136944936846831693063239855394702985157414733401198859791973695775123027072679269307434540123158567791770213892065218563807225139543369340540962596360438125848462581835992089299879789110058639595042196314193083794583460670783803968902046229870057170793071376668969991813974692895233163577957295376687912032979187586832855922222546679822864279718061149291551408915622620814616506373431833757049348136336595941773575509082020870612809102736310686539944359407657111217186045209323149107485843881486329759197292351200715878454740938584357103980734075347461135363515290185177745321015705203408442718435680143978888091993432366909330922911536019589667133186556015738220529098966198512451149249868896801747642064738650429138704057513979968050702897398991291574516809641829848935487689370237272233227830694582709705744841618515549411957022236769625146579559998086157008163067789328768226636514892889623462992761732742583296966753850399449702682159580186033845067434296049783864949989486052029323495472041244671484633544769314163237310846143579207237203508201729714221433826693233475918210172474549797166016540019206812683476442366884331324456557794422656545392698192845531181609574137399564549212580089471635155546955790095991579324837319519789798628197289283051439295552638940217731410731836862928039181609166709116911285213748605918117420033617691222720583804670861477791751436788128997168853019440786319233741967016037120869170416133677545444745874717949367962250127799194088323622885647218447224613117933694251598282142393583963888116115642407105137975655609246047550800868711261451824283210702067223298142108119313345655473138483256071732367096969646199111688600204920773908561095206490514344172435730974789698900458373377427610165325319982187336155620847061466026061101699338667972189698086180131474470855681963748129141256914223369543396316483928101432866315508315508706764825405870980593228651862572843744310817204701226841431206954259275695595302954440435556013259694862488801406072758177200952332285210488831146827991611751424987020431055850101646704329938880803112179165703309100738010164025388240880541919935577739817503589735516037105550786730726184623016790231604512245017065553283596102785719879182726908590020657573009211693785313034125591956728064837032060682274755664578456250407208080236237933378120523096604166809675201988238453110972012813902016397099338666414216689372894752721206725946160718945792967240)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [148998497792,140937307649,140939404802,140939929091,348940766490208926629097656236666725893,142014457350,125503519517135873545,125539552712201348619,126296249811261007373,126332283006326482446,69235813992955435547764557424145,2496253717725042964111489724783168548748842951091731,124314472455802136084,558093268712135992523297119877670422,127989809983096890903,123125280256248849946,20317609429279804616348885200364273627894977852724061725,36843219267795729181776880734129774940726817,554523564621892117937061686239766051,554523564621893003380777224298440229,2512330770953567660946685669307396040901284449068583,124710789224084612650,125539504332078917164,4586521565243464228630873813984763258415,125539552713275221553,4601143073207005451210001295472451397172,4586521565253371375722615702271308932663,127989761602974459450,8533633080181671171888522812,119053577583770805822,66314175143901789397270967461443,120711007801370224198,120674974607915558472,4451598676104722037035680516110096115275,4453598765664926688139461968050586986061,2967424424514961720574726897470906058253906,3010980567480841843898038847222172389320277,2836714115847855007815440174424582463858264,1796777971756205066891312161756930212210266,27422946894268903300566948704790108,34401264526975211570229864594417246,281815159004980933183323050757121484384,34401264523347696187571036261459553,34400789154372610601545474997757539,38782482959815263049639263740995173,297767842154864438560189090580207248998,297767842154864438560189097180766676583,22554891218279445370613413905016425,26773998937976510772478590708950634,21905774882800077508576728058013292,40729594281769217737377141439014509,220661827365028850651958753277446891122,38803229741518084215638617454737763683706484,2967429076082324593615180072895991424296567,2967432401262328468139465179081774431315581,346278578495595070196581451335937369728,2836744687442572381413774947629590805653123,343619473387689757902320179812118111878,352924069358184169012646829234080523913,356911753345538916631358250414921557644,351594841362399253139743022173800179346,1051739150345100409546392,7991961705168306560635381401,15239491496530299519360579201758857465803141894900738365862958890669915206218693060261,69909253375505328485190044755624,8533844406189608695457752746,69691375927705657841269740218028,8207183557138646914501289645,4391781955832163595749869744951503464113,1807661689774316348168214275873845123884724,1051738321682768973375165,8615847119681389467405231823,308643179329031394618292318006298218475689191120,281816538684202956582497904731472635601,281816538684202956434923952141796222674,1051739150345117590464212,536331471165347983835383557687191258,168648703903226401214233069777703890740861247333138075592411,168648703903226401214233069777634562471883807193856200517343,4391782442619897603703216143368710104800,559878120758468183801602772959045353,298786750894781799593531869921193022049281189610,559878120776602071095822210579637995,29858083918074505915017220169574124,2439314167962716772951626198374783740028653,8207176769799798247726589678,1327537846995066884355729901670663732849315108700872543598716656,8425041082045989695397930737,565394975812547989158280073147688692,3010980567156293577258751758876491555907318,8424816769656296485252343543,8478009210553350222332929786,2003742092958659066466063912057527900481278,1041729107541934894622463,1048517509358860717893376,69909257002875335211928843462402,38803245693227757678420338630653635521324805,244597423456874818921181256715626522374,572696603652140093654513618131134217,233962301515400343419901837537016915723,2529427459355003072871142133728968144494813825050383,8533844848983537250785601297,297767842154853557047076814216054712082,297767842154857184562441458645072881427,225978901399467791160198382917081769748,2967432401262328474184094277154920304846613,570911811031785120832488057880520472,234621398390818278833750337961083676441,244597423595527730689204753122289231645,4736714105253993813023297030399788984096,111085747517962432178375463102555456231118549840726582411831074,38803182552382542878616891758654970504029987,38803229741518044597930287319503132826183460,550774309668449984940700500914710310,300704261041003239255646219454236814948515817255,64551319513739737081937863485224,20317609427807933647863627156144216378952185447513696048,536106195756114299248672129610262322,2571157951798802810423211357733627066650236268717881,128285187791122649653792648338102822715,233962301564917945434038917296321767230,281811021314186371730580589602096260932,2967429076082324603288062675563905038329669,36429030089346940816746071636846406,35536663516926800410136914683995975,366882586738742128789661478873257224015,568949567130793450269223302164752208,2989166602622789061416753136537548988524370,2314082280026759870725047651201911092258644,6106192650954706691718751085419825911500346727732819896150,8615833542823565050775152481,20721134342616278677441780594089106686848702525539985251,3307912407461527391279371560806,547202842741920384747511863848085352,2529435344572749244123087487774339666451619359074156,123125231877737228141,646592081830620745672399137192118480239391419050764144,2521395088601176248318687021396449200154801662076793,2836658285512980501242336083551006860060571,24015403003335005581428613681817501,173086936721102477088211796243438059633017740728018968029090,173086936721102477088211796243438059633017740785194110461862,38385009172491852329795865640253066103311717593783602457181937351114179205878765281217303001900723406554446178423392252879584859629480,281815159094112616011870430549858428843,69235817621356081910089396627378,70580937397474190655024633325496,70580937397621764607614309738450,271177359656683338692977124710313371603,317621480106084227591724967174705234295247583889523840662087754562318854510460001659623263846522640365284922519401558367160951881016125412,13560244974684843428190358614485260698858672764759021037551,567164715066326928920753265366280176,244597423605431251003613933502228604913,398259111376151937209413002426198121488572107966522694944082110450,244597423605431251298635693903765219316,285804384960600707011213509676953446390,4736600849695190477954437376736152627192,889054835501189608576096919055490261534687640166082556,244597423605431246871092857040033720318,37451935249949212018399276176320704443754495]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 4914236597906248120009425637105462597420303660088410134011025938082192543426339924187857114424922631683888613046329117568485635876992731362513912265258511999311541666965642751066088560297773666725353962328042666817351055676424482380914549629524738855591966960508166711487811013618768007222100795146999819699972845178235240322341325941212024645398077603545468977318688991214587269795174009934323312757849199273046692895086573349022830087584661393514628815080594431906283188376186613874674359612278032845762492495874381026660248993015335952623745555549197915612263920872464828749738366975740329114127923096290026004555022812826638030620103865181743913691500147964981352931195669842668286720770436582060283720493785068640982761441636387827759204427789438345119820245883483820569670445747194047869454901301005411978341143309296189019224438816815440903223840919409313229725460538612878651486915796044062633710684750486466422820126124938460446453476031595180068268267197172027878686306295998653611718581411041218155873682219454897454978747555478690573277092006212449904604828417611595247194709251385368484898077005308558475228086354091123459804050568260439081751071904713045926975314044286806242890112004302806989050813274855187954121287642423746977935702545861054246063097360487627028993680489591034215308774484736823582922961018486610084169368640512500558170525914385470261806035423265319803634508122626556400135014349591326066655814686437222202753694567483316966250141256643875968092861492075690880846141603839697622294182231827605213960499162137406562309205691586103365421844385477030299754373779086986311100303768854672948547819101741806505586569543283342630986583426104104790524792895697879735598058679278529351881742098521832122006869266560437604169360193076484547672617499973110588257312724646265793790453138792962659213489612407597978303758014316206129817907813057055907217796063960030838902516399343538062580158182010249159087549664376040243734906440397665175672446642811363823690993235395529497069448909722886405109004946660032729766218458524230952121475828184718037021926865874092378225713211089248856348610684632597688709143401924196590454050687703906059428866709621525721492573682888998581711196066141365272656245352916742152270881760997530988933084011441732308820553558876185102563488604684641917186583646923384005270469433037578923305816547825055957757580398148792919128325925443325249396701414293679147421761698230149085078744234435604922859580969227382711155038312349727110795906844911839279098848382311088288871668747619287992268159000465651252128966032723733545937994589450685453248194540953875498997168521603750214936674569349289688779579047160356823873226913710808506194580264549429043572267024188537014225102618625083894269153682666221963292851638468541970088669970653597389482165928478802478653721556517112291225116589315328593056347530792321057945617471040686869343588036256740621594898415058614075973775703543773943000430138773803599431808291187747211981692396995074693933795645248062338752264316398988750728433581416071774948505360362807199332837146225850087744064599591345296456796961035206450051904816008979585913382112138693385987184978223492620185259920984527222315030326371383469344052064877782422287965186210335234866882022378484720532952914888291214138420519548142902932219876540891333664268584921721537836550986978927519851235719195441881345725071245172907014792674663936029801162435686140221871051567858708453546637757960201920161524187714953251739710776929024395794724244320583942294)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [126446512132,362234832528289651517136359332399622150,36961719940942537676195388372331602817165323,2221526136619016140598567471888444362074139,4480842665567651161519960793686439209099,2967419105087613117273942953059006972078269,174754417553949115548774891845488757754642878511457828743359,4736724327786591513478630894235364534464,554506273035526762797588609878534340,90989004122527888791344181804339065832623112825032,4762839094574145278049285136193348685635615188842108217899344897631820573134465968241473129179662141556013626273640412360579590349,4601143073355558255924246935057416071416,37212167762996407835445112244949167908137214,297767842768886324823196555219233155327,29858083936209868984800147666282752,2003742097826675095728249471397275492591874,26611551490636024402067829471455491,38803229741518044597930287319514127942461700,334986226591504509532409770008970537222,244597423605431251298833909461168728328,27585077433796806905670514036091148,6277847120231768024639878727851326128492172736886610176270,2931567749430542671314674821391,11107018054345552216776988637405097132108654864,90989004122527888791344183013264885447252287531282,218001829662727834747757170540064909587,367550365178822037176870511019734182164,572760915008339202055508137424529691,95651750322335136248224835500747074835492771061945972126691011057024013515804918491320905781041507482881933908866397101047677864360047388958,8424813521786187682050582816,2967431071953203042390838193906554774595873,2945653000470262980729182219030921609062690,3005542697048348150298736149938912814278947,2415508027308756684818763802231373031927899413653796,4823762012657854588928693650981648731154788506064489388925926810323851702416586713058046170014235703394560254411647503903783758117,4762839094574145278049285136193348552124202730482501231756653577351364272599651710649099633535811485460853097122382703462937897254,307796251955655624610592909365736883765180737831,37572784662474458889622217725735091779250475,37572784663285785039942471425247932521982252,38312214258677607995443701296972292076448045,6242850098655195998223457387682293290419366504439945766515493564267553062529330,2989183882505584794478062296932557248571701,244597423605431251003613889513977850166,233962301564917945434038917310013942071,27585315107403574456169878897961272,571981209106621925976810833837260130861669199391111193767363380808863455841114671453332232378548291183539400918050291283241273,575617016934968293271046368031440371580725425147414740473428949182872687692914383855370773035966725250201152584187919753914682,2521466940747445184898128752362395045237568123545928,38803182552382612203259091685887377311934793,36348613544293647046421249882335562,244597423595527730689204753122020731212,35536663515717579442617106156464461,78929697489089446493202874525394299325316730726734,169188148324306405511746269648184750425277542533762679679311,126764632968600562000,69017936546041208619382311561553,27423036036832064224478404014090579,26773998929514030035176186486008150,2836714115766487609950591877813553600768344,2967429076082324593615475382930757362559322,2814930727371564408624263551956179493169500,2891153977561854624440059464020895572535646,2923821084786264716932543426334345320835424,2880264941820384593609231476583078989769058,578212478047349197843922551044614499,244597423595527730689330853911587105124,528804409456555926625603736955890023,27585225975720745908779091045034345,1418091169582039409928548639903431852687848432649400615676258667,8533844848983805534306937197,220661827315511249523337508222084196719,323717199973948227302137829915133630325571203779517845420300485240523591644696239215329370546920429544795867770017770071484507662948870514,39143768241303996703086943908499962906260869958735509276338246413533345745658545457607675385085060618993525837658845951086960358566264,4823762012657864439881511591039719801790829547632373881566489759512090801569827131604095884178275510154882422402094389588805134717,4823762012657854588928693650981648731154788506064489388925926810323852505983712502411426857443627932885780526845737741918736066946,64987074407568190938702355212675,38645640123739208926596236335020738122740986200012290669477662283612236146331563383595617728319252700396321276700281247495932864473483,323717205519965445938899423645062207880640535033752396403993913194250947129527098640314180755351657830883676062825501908468945638624700813,319628721051660031845199102657689329251141610397751526346589734041951771007200767736945330603815524644454545381646503892930598350081862030,2568159390242981373401249270688964178328989750711265813395785409772007238164743746107001897020270973048473766153660448192683572801498689677713,313898260708782545712212296736509606110430079385,4777731363459241833175313984304845675876787250456062921921000413519574770658278522912629677349139393241978353702529832670023756186,69691375927707477293315879184799,169927331318535662058610930515632577991779709591266640880780006943241465610567053359671204485129601070080122975232388678937586083,8609073220688910203893560485921865504603777444,4824311515542883540041905410738676738239706972939849529824911831866146912530992681312876014230354130738270230809670530711723026853,2652179993442390039420953162214720216428067888289758183825169629476142114316090657167194630025279988894150372767821812375216191790860566899113,323717188881915608255321140782834353563909390621337040912813432282356699197626075931363374499508521589234986523765192206025458994450114989,2967427747260402916223941404964564476471727,323717222155306524087755168988070840364014814032650964777854428591557997386768077061966569407331540957419466454140394697322383161293908404,160052627692282950209184816284043284056771893406135,27098557110554701905088856520337848,21724336715918008493744698042469432423710337968223643015078204341383979940668116075743707289835577270790208735328102939300396588349684633628158400,2967430405716394486055687212578685037160898,281815159173340778526134768151724009950,39516258407693144792503858590687466398472639734763801295018101967259904872770962555616191129400446337002424863375348060423795331148273,21449920371958670109849767653397240720168347400221004184089559308293781728642364602741856898464903779514701800292542618504043623360307585418897906,1631361387635002802742304345586505555779840617553242611,39516261116287476048022127469334761584217043154939715200630711172213525137673975569047776538511446224572200623323516216581611319306751]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 685508398339975384222040097470392115641435789130528220175851581168164616616619320489759417995412562247343034794552645324921272961289501938431096908223945088303135028599698812716253381552455351757025469042466290978840290089247339096488306323646129426541681655513500079585268663619951424846657947206845986504805657957303792955637309961350198100340128400430384759163260778817730535257394113999226943111770178538472864616556573381881624415871549236300576270692594503636157357702159929544899535981659994382638472664029012904664718425634027912957305735243951779421248152887531674575081188569957865441833250345242091708337429974902263620557667933812013012554103122120037595420819396364937216229393656736960059200221551641279958093956636683849686996174070259714117511103164356642804546294669265837535799919475287719220462116445675310086130699153455212481649293197151985933089626152394094409090681225163038916071180550035199387790731665638900463279481953123030269776270419811822535697132166487225874536260503209494166283850510614593178557269579971494176579057523410727291597999983950426761776736715269428934777598906530758940510207637354981605324747061706766284917586448448279154009979098767838774153830768954480307190703448968971665858157969733362874679186458946175171578952514207959737484224224202378224319923478157590195037249487706925314544699975720495287747475984495237475044653743408703505981944590573584785035787802182580181545555203497061251629162658685640466752787210249385165652277139153695900065617699133914829691645899132077901057518845238921367417075951662996640744243298455014394158123762353256701869187405698420290384823391821844305738600752394887384488861200821250052688648838845955092063001977888351653400347297319305322445930107774499825205297254855965859940090136041153955860942727127319246795073775156441736990272116859184457648911668573810752305770175129445404703143390729098444042114670042178188480693698685741737876210693289962786652395002347519424306267109892075018181930388385502120760860910489858775966059046633321682434713860793731088312701746251243170385846599574157495996570860561252176129811101759906432872086946764397175744930215188686456219526895539568364012869977586374422365392519921045826585277820790018763927570852194542441289806183697928496746196016494514421236550731601990862341884111394923485958127925942991628819365980692049102682608593799216436073546959377020455422346153197011747893619230226284698488342142971690117818907256408013365934658971884165749342091138748537457327472071335272205814445023926796557438001516321558823923041881560982862916578986024005539107701510669147940695208480290632729950215035848581250944382643023110259107596307459207247945664451038712727972169583133584328996885704037546070259801784163233747443767961168711693709393340231451097129677890715902864850237976578177699140095238586462759218089742934570564298248891813175033396786975114471967575601528719840947263676652426442386656698363594089420837063336516391234439789364851081671441124195970461462259806240045257810274828168332954134092325782354508508870534085267501603208207533542051817225662878454415870075019648320277934364882996732546988825724658109644184233965944033595028918654941025900237174438532429514521092577404298988299534882311916)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4823762012657854588928693650981648731154788506064489388925926810323851702416541815727747364676588486196499210197283673656063535714,2967432401262328468137103725624361966479971,8207183557138646914501290685,2480176842902479855521278919797947007565889196370622,2472506591164683164654126553410762443638145026206399,38640094784350977387487460132701421761944702081029710097146039888368398549851690375590218577906421516884374615124108079443186066500288,3010979238090566973903397581733790868417217,2967423095124686850580085631982524537350850,3049090863185712081811295537766148908100291,8262797686615782008771685060,4716808445355342687607065369464410639078871255598332401895424912438815040640896393571063425724655693761185791773816201466261646021,39516258407693144792503858498947521758869779270330965482934624335397305308249355565525937724515515163708239099098182009646974272383686,13560244974684843428183712231067899646734812616684136934087,36961719940293262851749994996157522427095752,24309168112203766376270893918418161478978874057,37212286064125713933346910029256391810722506,2497266305541217140544584393114009225357581239823051,169927331318535662058610930515632577991779709591266640880780006943239657707178567914134571775312064084920288902392313167703288524,323717188881915608255321140782834398360991618401394009042911695567216518592896352724279932226514433161582852014916337036833214038745918294,323717188881915608194795962470896781079882683551843848660407356662031463433279636908229952858881269627215969952159979156246188332628945764,177965412741222360097261605167348402907914515552304734813257466700743231116834157683666703784186622068293679024865027778669955709398593086511086938985,297767842768954025997260547760104418154,135573318507,35537218121318102842192637165022060,334986145481679182101943687422565690222,196734181878692968323995854476166867869,177985475463107172868556248591176886635456238023317115209188456931070490104151449553777380548144193195041477079296605401154519693372526262927776394146,6565794988341259239619511898755193923256122555517639687054019560665793304430012109511506201033767881140680208395298440126354573849440989836591791374716221928733396806655]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 23528972473401445291434384354813225652152537676719648296456095747151432351410876543821336742052789121375918904205380689510917203434365328695536428862083903209264911537102130700683177634491357814848533590782871133939531727093650096578773370099662724988840929869631291413025441916549620234807790538956420312692548244926587167644248760826314786227986214239265987630501019116134378978859668145533337635107943068102758737573918893689061308757549426566228880654871797270803666657002771120148247168702149567663663936424070959104787663526319156791915765631223601899077227109975752014599209659987598822035655742955422139176851862688190103878891200688221498968360126451768031800445365853345660956293594003912520003972773966906881732232774525006774954512293943718358378746544072901786356286477962367507030614558859758791208108134941314490079191839663192464799517755415106142160954136115231116078333556929961315441588042348408460402705377671418047969655414288085520780074061334917742690917811401716252564042975843709654254940813004492662733216173228060837467619258309750647974882328996122903119460878496574198071567537859430780262697140478570387089780947657992427928007587715978260975161458219409273041810197126460498397739414905686501645667801904794620673391526580514548479854437291874587447096582596200671851433797618379496946315053116110547430320873169177787932585969237269387645004125016924482937130324364281855339069960053017918517304453443707086197960661256831649629976332184101347478421257581752700676464345365008580429741417995390372422395072597259605467044312766832230514377450438455868234547325686036836076194351700970854452111834820510293108673025176956581052109736398230308133010967342633664318042985888567672882278843393504701941270873285526877350834946091761369361539354878084662519445945421981543845652299009923510208060797394174682493975504262311459496757136177356761553323147296445311452309287174875517662036695073032915486985005608747342272738165791409050502205388149085827866131225591991482019489795769139842100574679126014201147303371185768895457547326979570094483962189177438804098697036404815317080280428595998286388636458931548269439591996481083902718423491452844961600341499522277630970741119908812625524707442392935251178978262502208253197295076903502079390768813907549822606806803628083280556015722614500150648794053004822736219132810516618421317318066277433166931307683341734461206190519360768492025289086022207806859267055405428344113912500243839223567085827985884662643723905497382172078522479635786266899598956068972041829304781407628613028011515382436037683112459367414847286771241440976466608420321015490679401452187666967751368329261844424227559857381493451007861380000837642682226110434271090605826570440843781900685755725033651089240613238357248080640689363904150054878844210299779299521396253715891374958483731160891290373759472280730)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2651891211320652662827590785292979024395542993806458593016923927399468445873415974826310244736394216736198759976851019097500285009837254880476,4823762012657854588928693650981648731154788506064489388925926810323851702416511883443196372950412810489152511054947814269247401229,168444725962263141399314386837831171944895715802450446356781897639508414686086162443479662771644085627752025108740988859396751895643533356385886645523,11135179763179881673450749974898174493773562451112594039961748090133,313496019321508636356971274734409334596643536766728598820203239641238778603801694427505370575852133020884629054828218909642883703343525151,38268557045338788196303952632026248545684219512929350676073195624566039294605736542102862007488466813419324192855280000818103529352489,313496035959558474040549557596637144116292453399086986181285457268273207140430230730168977031497822291107826700944074938462686098260864306,2003742097826665192208820650085011256945972,20655856812156855622554252545505714506072539207396338999,4671454717478858060005289450741376575611291051519361772112285150347893863524286125240508944281689298488851348131737374167683673401,4671454717529292627936674384133093746939474877189863838378480922082867679081720649108025373864299559295104040151969857995276397887,334986226650931677965757479439770070337,24309140885626566414948165253271219629915745603,271178820010007230717133407032022150468,39516260439448906974963308550422632797929752811737353076659413231720086319522081177041605855789803969666419699566034458369007498145093,766340952358654211037034535638271438936300060976098635,2439312173633945272344174482106995913534797,169927744478516155963985275462700098473679602344193493556542059848736704210783124831959444072686183174286303908778552058062155086,69691372300930018442830211558735,4808869743873659184698006923044481928530685015447014903993619436454148959717595161187399105416824054986942520578035513532698701136,1392048082768004349656967376590439206696383302403633099215192885618628534485751563300423684483391198786170482637544813692626474741073,2874856313349172352763096763861702377549138,4823762012657854588928693664422304902205783602335322934928543009692053870366176461936078247428198704509564833807440978956391656787,8589247504806682855256206676,39394261618982224070556981264948639624593205570763993205051304428157982850488060764198895751944060535646467497184659687346620720065878,1397595453581369205383484734083576886630437965591755747379478250703102789100334828362651611014734313216473426418337320869056198323543,94535371519145407033946400935176720666745507769881295075469675330036858842275526492327243118526016473890826543308926026987776660018856832345,38313243082525767351176026633343068502338906,11403657894035491632389876749028877981256772013290562348770862832754428061118425398787730121976252997097117215274461682926510534331313499,1408686809527141205648913444208515082977378788925386470058109910918376259359866977395701940221108410297523366024540498910324390473052,6344161390467802516865752403648247363190613603539907127363564177483326019326634260755398290365638009427552077691326812271023389433965564950191648093,6344161390467802516865752403648247363190613603539907127363564177483326019326634260755398290537283498507713633322591994522043246362081066391353535838,37402303550914047793279391184328410123073556321694342034096160473218090147072254475683021566168697894709667602940538394655580198382943,11676239053019425811550883239837289408629488655022701675621461310671876649878128134070164195327153911901363028230359095732623182875700576,39516259762444851965592996815812210733101953586366924489782774077212352495690189157390139765893413798024841538822903130612118096817505,1408686809527060494332706942188392887514017638115306125215734173724186020288900997325573837423173036039993937223549611174479597251938,6269202833337273482883342686900600217480475877969714669264786866036523980045075411525074294563522374968798836281894328026399943743703604475598056804,570911791224741243513593725497486694,8262794439988825035890601319,24309206231140994810961018652428933074285669736,1392042666984348039446539388155288734715543128219717328970768743722792149507006135915184093392636020113734958140591397185635647335787,1785870989814090243561679597899646721174892,2221506862569480368939064305894112898067823,11403630167338550424241280964887036550419737648919808590605105699872925908475389067799721057408469792208050133648662117418222554492022242,93418538330837405075384573664956087200793090713960355923372724822858975325901264711140433231152285632705897170641599816147622971144086334956,6269211983922954423316893101739154728756406819201344975773284074441915655303569551894166023510370697273828920812685572251438543562343505805097151985,3446545793127999862250542010315081558486250474946150647732262832750527753851635360479907721480641537540064539473313659943736097250029874044390551230338843127295]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2225209157888113835116374137372489454865015445813475691436679135994329964888453788335360853416083672623639698388772636029160023200617376065030726875212280422437713384383788653333219268054328955153136738989032487673215929962859053923961562445863812978031732771269504903998653963690185454841791746668931973323607731961160838838779749146729970826546072390581761001916117647087391213707727253372587455974549835647057078994340464213955067146731288556313769614944579979046258132297041227194985226423280720513952656010021541743246787028645429609053207727593399477578091713738555098299951493210774396667578691295659113899502024957298626034344486794523059543610693481452419025948070126869788574077018569349794419696245643163059452583795053220198770284534857261556818617278386595132504418038518398822682227669828191379232948036646683048202396208332676791411225875060542515469273851145050103131542362946832674740923968676885232462106255040440149987544513024030395659779782879411070190254725888682833717664129160607692460316545159588271114908582910154840792323289897562085274721510427246682888314055971921496103125335790037940456218605653619961889646858132092183876757346835501205625017043196654432315986348039633076775467057053160735693592242346674083370061226228651783675690243187193083952977974738240382174502455031403413776056311911133054101646378928797769571506665589337385229846475705935331258064707593660649536211996060665917446514342438513938148545887422955848947111668217884292084412556185170935214263369278337924472462437418301130028688380005425459610480967149738696849587142227189113962867638907842092207167753724556101752361762939229345919887469948632328905592415871520783263404607794303301088804728196163756595731620989730348960530223702078175014408151099585585840458861358513414779357575010777364057512180571427276327754784111714906976317440703447697775458344985648599150934121124322594661875467523886497754017104767278554242440232077869589585725975051484561082078227330648592340312470819752273972450092154995406074977883037467668876226667154026937991759022045956946346619306160977523639682697854936045603192075533369571212033017016126708452769316256813524646427425831330220120522586045218255587235272248832077720362799822182726036017399802027295490004850155432548790427627887637676907485940758401031098309816567510002918182206589361739745850721613433310537201677596575591576257595398686331022509915116164174284602233151737847326276005082163122093071874926395408592962037194037657080507009386826758744455548127642712037923314616816297977291633994489736447557014740466721895206414780049901892189682016852626237574370149224964008179188121747434062036370304928699266322804439504303612600826653916881263734235838871038956400942214145891566313254645296004028319187847011176256903850677603642095897067461727535982054767013595180149340120738568039710642393102851637285942391116110542423582285455672318855407198437442048577629554320298608508313231195412317)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [29858083936209869435160109865545643,20743082436344685309889029603959054930637171580965166123142090691313434778697359927065247346713418026947046618709814228922284,297767761579826788330816606235070050221,4671454717448582543494134842776641668174343202261883627450341262764409093579798818774334775078143861655254151076232581385631674286,177965412741222360097261605167550165809652054909382805856358346595301043733589300177149564289455365787374455793027385470915409786829156132930847879115,281815159173340778526170805745641304012,285803329859291806493873877949378670542,372869223916701303866141891129782579152,39516262470130100130451258122857312435332132723512505911478648267093373079727070636424276341320819672092159487091028633915197675909083,323717188875822242140191607921390931194839264802244993630873132911437158677083315985270741621152144513243771889600375974679732521883774962,323717188875822242140191607921390951353362196807226574744584287636880255518748279867302838545982803105516295310153054863792711273982046206,19982861622743777738224992282011657574985773055]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 8436438680715159574959810920337185721551845345863827162712745058420281739694418717769614926535535379385165772556306763012583774181103958682728061665779919600968397891165417959566186008693670278994562973671916918052555948203449538047230580883283148477135985685580523083950427361790974418628459696212396069075752847790582038834263709064642240006914265092804207049459048107656234304656181737768350922253765529260156167029564661343778053129038933003327841416169157655687663178572649039525180007258965952547605585919059981069247268481478502041004568820337429676025098874241773781848267881149312228965371586074792421621917031825923854712767024022276040542239126452432185343703666203119151915233286441576837266856566924260059902092650986416972972008699867925355310323576610387223260527924057384114924415239804676350272967920735684609963051683450264455321107673888426809675832274653654906882174796842389144592355437797038651312524388913055869210653010035418319957041636058297605026418840214844303581681444737027952217004205041390693801865165702955323094888044354736246396726091612361658400687248424913790616077611015234320535208908334278948929326359788799530497446411820452371185475558758712357297412204547285493804415647438710865319674783590083906093850868353049158402524493743165630220931396229584096812462583474434335428350412389497651764367302997984100489596560172279643014014801704656818978999199723371625929358671653709261600583776585623607804788969265628123751791878960729880641445676992933352796847360362188881660586649126211747586569666322150555686219463403744613788714668613992538990028274743954593220040084870250603262229068406041940398133277555102862298898870727909798037246897530025543440521524506353670550890877987543118893520016050506602012806784884850698739273637061423151060719469102564722202818603702759573778267667010468720391402207653786771989169349786403338554507933379200448206355803535848310687627865172494553422203083135438717132446557026196859031425442636462078160299264487562101535738749004688653759364293713155840880824848114142029764639191221508252455039446492568696562948033262935432709835542951304761395187296017685868868528839773535887255610538597286204230916196097259391232811471645757436300545078196389022806468221143477268834506684876797702714070868017838125457472573334249048607508596452831331424265294172768819655036123603843712534690889054789822032326703829202061706166345559938871977731923966597667934976609253752620849484995717592786552538473210322679116533603029305529559432748905749286987927390021636530851436203491693793878483003993535352301292138980413944249876703873192436667333960019758641143917276267642837940634406047634470771960543595566144748895774330252017284318055473456982765966223183147501656275108722821479517152411469361656936576429854119282799783185107433199387304395125972134268264)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [19982861622743777738224992282155772763061628928,300704163041675408019046110941440890557199134897,765283548991366391953533042834545924985409653072474935212986677945919745034388164520945818726560041022898149329962899011835721734166014031147186,11403613522520160555147126955308704450509095982797070372298161357387501203866908191279723350522148875200776195833874340588841993442013372,1411860555771038027583546764455640759940657902959827351728681397434753855334356385108444072050373722695561509667794046239161835392640765470322047481655488,38268559077094540288153022167558245131383356127818235617832697420443506731009549646673617373042941159522593654633402851045969127125187,11403613522520160555147126955308704450509095982797070372298161356283167865196074397722671914056145868162335656956324269787528184864026823,4671454717448591162682990304068969354214365108677403488643306677080867707268980997525972290092965108525997407151529007835504554184,35992595756868471630725904132329974140088522,765283548991366391953533042834545924985409653072474935212986677916276970189594778572511043216260557792408764924544429123441379783521116421730508,4717485366748095218378894150862031659984806352074032668239709586995415103137087480740524948965637814009611511427696284480718352600,21245066936534413871725238134523959824720393111893038238910161034804201306917984741631888194282950217105706511869789055350958666450424106011701471,4717485366667383902172392130739836196623655541993687825863972392805177840074510861834725052185963499198029559247769900896399503593,316585083893671599526676368056489886701494158950500685164361008522836209738848679396840363076021896164402965658923069764550521334723096812,271182389694265044307278292403639562477,39017177862751398117779743835695911339001468768112650090550506105662364602604445565195129113141089788334229429226107141667748122308846,362234832399535420818180432880251023610,765283548991366391953533042834545924985409653072474935214976153105704909550367347068358706559600699164490780401595154646479580930551432276455677,11403613522520160555147126955308704450509095982797070372298161357387501207162336459103633619652492835940520191832548644157792048948293897,7346998535852675909876815303982484091002699898344467553046542997631243,282479773240586896572037831284509421839,4671454717448582543494134842776641668174343202261883627450341262764409093579798818774334775078143861655254151076232581385631674640,765283548991366391953533042834545924985409653072474935212986677982979546964236264228127617265448052994554964248280607741096857497554293243359516,765283548991366391953533042834545924985409653072474935215473476342114696413432533953446362099182637461280086399835719999658978564891351615385885,93418401976485155267765264017888906858570514291073600490170102092543297902023756398169380932325847522967888257130387910771761064491282968862,765283548991366391953533042834545924985409653072474935215473476342114696192522729316505527399701155315288128119035618623372740427563965651988767,765283548991366391953533042834545924985409653072474935215473476342114696413432532307137869877202676938326981858818380021670191337726948034064672,93418401976485155267765264017888906858570514291073600489866537830671711084304479165317305866919654737809277163558130882827297244667919315233,765283548991366391953533042834545924985409653072474935212986678005205294723907549716791134984812910866611313845252888836659583686500505247396130,6269202833337273482883342686900600217480475877969714669264786865732974551321818271697138001281157852206975186050136712286442660985848897031035269411,765283548991366391953533042834545924985409653072474935213981506632876289015071658941072713532135425304284286492617918541960457208828071174582564,11403613522520160555147126955308704450509095982797070372298161357387501203869720430957844017412464902442815235742566246890359037926420773,93418401976485155267765264017888906858570514291073600489866537831576778587560814554111642369925550550605640289077169154130451761058679992614,765283548991366391953533042834545924985409653072474935213981506632885336486898979113609566961525724759455168877325584648360348132721437278581031,8151566181466953185988817192,4763516015966897808821113917590969573030137826958201498100938251907962527192454312373024524066976068724118982703422710966160306473,765283548991366391953533042834545924985409653072474935212986677945919745034051138856118530007576269798332922501357052795762212746531087797301546,93418401976485155267765264017888906858570514291073600490170116916645370446473631508320839824209654790746854445618231810767222232232807739691,765283548991366391953533042834545924985409653072474935212986677982973213590329347056488533929340171535944544422967879504462148616698215515926828,4809430484629446253830898845239551029362129755121640595297595102835724763764472076607005179914145699961066105035775229892935921965,536331471158091329864691399434285358,7989550346296547512709919023,24309178991265429505331059119978712312279052592,37897019306326588914510064853931816939030337225836861714452106103161125335782469098993910383983936187131989963043285276502318970417457,38141014239409220622153115700601650469862189079660963902720337981800941710072334387906091888097757907371213613562213285957389290418482,25122755451133814900920021185584944110155804691551505216848881915522333020522755666376086604554976221935058524492558486013984553025253684,24759336088986011455645359281640941842978984011207846186708136815932013376466056704712991079198094439154677263689425397047217252210946358,8153984328254087623691055417,38141014239409220622154017540953435621821698640210131008138850243899722504902686005598092375885536975900382898395278782671452641538362,93418401976485155267765264017888906858570514291073600489866537830671711084268273846255349961445660995052871723899723973422341481313691873595,93418401976485155267765264017888906858570514291073600489866537842432839160727708889765708800439176184075962313961939919326874715351324668220,89089556828844752159252322282001690060422479668092412554287595842810174,319674181751412210759074555306693815141672683963827758067538639358615691346637301113464631687736231123987724927705539082567096939734741311,20051239430799790080655603941615183222982861883746136384,765283548991366391953533042834545924985409653072474935214976153105704909550353860512605167443814449468185049169157027600236360909642198727897409,536331471158091329864704599747834178,1685959578875397827955920490572077707967697151466314395624649902262797355107371249401300282909906990671728476522413921969014899084821442240557380,7454838322521278418164168850984653613451651968527177467509707699761478,93418401976485155267765264017888906858570514291073600490170102092543297807655710719001922508518936361975097369537256042375979081138561986887,202828481290885522197272116958061695869261268548413149852467658452077752601006626319893611683807991636515640311292403104299659126952240984393,2497274244606489872300572214563183314908438669144394,93418401976485155267765264017888906858570514291073600489866537842432397435478249548719416137290577477385296572044310883139367573564902453579,93418401976485155267765264017888906858570514291073600490170102092543297821142270088642075362324447824588749129117323349359489242660962677068,93418401976485155267765264017888906858570514291073600490170102092543297902030338416398623851588503393213906506342483969001831912942168289613,1425322149861390251615604547277771408583439286137400347742749015148757261291430184542286055143653168968258779640759540700862037995854,765283548991366391953533042834545924985409653072474935215473476342114696413365125858049955922041131649182010828989673364199012924281172592275791,93418401976485155267765264017888906858570514291073600489866537830671932034562199942076987236302290406475052726878117850048208792636612522320,11403613522520160555147126955308704450509095982797070372335219350176436800685933229330526668531682874043586813017231868000591090135707985,536106195756114299248672129610264914,765283548991366391953533042834545924985409653072474935212986678005205294723853624885336223697346460095987764819512956807752698967754559761527123,313496019315415848696098572648008242022726150828197112041903841767359457402817395874852610894048981655523740776532683499452063618410066260,93418401976485155267765264017888906858570514291073600489866537831576778587560814554111642369925550561497334729927685060524291900362838880597,20562100337190324877845994487035012580326583087881620127985166915280568581981014308377155078110051911848034964371059810244140369557529258107187542,765283548991366391953533042834545924985409653072474935214976153105704909771223230165657164617252820770355726332040296482062258003983248509743447,765283548991366391953533042834545924985409653072474935212986677982979546522511011474363178850001112214327734076703230623206339336880739923898712,93418401976485155267765264017888906858570514291073600489866537831576778587597020274859075466226394262579551533617199924430163775680273297753,93418401976485155267765264017888906858570514291073600490170102092543297821142270088151637877496752637119042516312190178889829215617654305114,1682910996715609925983767497172750445269266742099541717133690121709275592884789406121768288912834384974272010671988772295077461069100538109473115,6394106317946006882020704155480810166452545985005586534691708534160670264294044820293156368163927246882223515702514818891254928998056621159556952461,93418401976485155267765264017888906858570514291073600489866537830671711151691177979816091938074545745673149774352125382969920694011910271376,93418401976485155267805621524839913104276121287070271388000295582375872247323591621942230392812005516779426475155827568864535068696889110938,2568159390231881893821167549423336385990583772508811947279685033864883558026809404360691833957474895917653801838813512125724961177907744584133,765283548991366391953533042834545924985409653072474935212986677982974118657846119570529916486817784265860840155629198788904974856274448692130254,21038361725188495352105440728058109149495324746180850093854689332870011288639508760663345801627209747768565630032832291598012657707829196765639128,93418401976485155267765265251305949696270419863967702421048374068171054548957826999312108003091429272539231818780241366892496870003963965915,28639154631043364466581955742913116456271881978434606123306833033277242561031266049442322231487634137325998589409003693596325276371075328338938945015599774486055477597261516201890263551]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 457254729265385119082157109597097372479699620867588515561486117385703387265075437252115268575931206502539431087335047710625891575987086527438589478888292460154557840768776213651665015864329820282903404564975727397484242863226399802546135285165368136735702357298124585209822621907387671247936931493274252835641761949971496659132276583717419669665361909781022746464708177553553898875053341291471331464926996993299959055513810778631376258389167532400499919026762040516409364576360842176528596046229724827355795071478350933308377229240313538960948340632560992765077120907427132454717838861464857003880409674374839674610848600811792136540739476605387451647973397585487680215134831464598626454995618031767998378810632353462278500623414904460230476894857781160637869028434165807238479862842867156833967191248045728536162227592172163229865193343894387911616428254816360342380321716751347958715382310075953757520840164055331778527876721302349677984607140901950065474105744259806469583479822457736215060391859078037746070953795674044531711986856492475725932433704797021249834894314437908391570505159349968303176241319915702990648673561731764692111544602802868169473571377724789385788357063365088363720685402545771021181063497145818278921391168838461566085004375593084267125292404073726998891398151295385444497234094906928968009153361768615743144718095567752735514457351350054479274355551242571929299161970615176283646885863739078257090639024733880556912054413640245384977802423730956312702426959689093597758663497150363634171556841165903003027131225968880548864673295494407417182112194029269880060506237833592205472899781192033751450540109500438087979574157904383158002148035444793396052125338686606658993953218665201215700185547472544813699457949107713428852668615368123599626507652158306011286291251486537171718965361862719942296859858094412870610081959857915912248593310143787925463621382465368980886975397011788106628265007425839050468787179665341139192349023082936711940407451821253470164031754624407818324153173557146699391801053727366336273994559059020721422801243321205346002970096288324121263277224121984621907660060822932151258620195773486583151712226597770070300316974215953485914120841951454282416386652273679938923367110084206836080576700651825716398868920328725893631228382969037348333335954647875841401820528939093339651252395257536284651942815252665685412912911056609028785722709586560840626270801484576309049968218094441793322562238444693945661704681578347210861437203153226379372849474709895506639269915316677460301135171860080272550912410902101150445865295487128735326730775741420040703961282102517628948570085976925086426827188237971972711249350082107806270196723099650840963789815145029507327148046429226757355427340560587649299479929090681435898573368767335332995728553184032564571952386282698537934379312926809480572710335344836943477555501745000161495475106087507143030118942599659213179062807225738670392807326580481007724901358657502292453062206314206165466635718109587969037449155029129852852425366438320187215577000009392938909442684797811428286156399676258312719277975216030963956127477850524343209457030391482972258333587829249077295932411346060911464521567623136191785)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [11676239057757874995839385197124618336608391468512706443109429090504239214403260942248592699899209016633299472171044092566638354726236796,1425772465854596630531102820667158056337578631655510377083985361303238313250136595161050080333786775250770411272427732291381940908291080626816416768701056,13612116371805652239720824989741653697720883538827486219283515428941704957205273873321828359435881565113429358023926232093855207805303749333972267659,38268557045338778105693572226171067659846815143731250998608081682355845197604680006169447301987899006123037670794022005215712908522268,765283548991366391953533042834545924985409653072474935212986677982974118657846117925025359165611742110891657598278693806169109222694585343521567,765286526713354219131190233727341104516755262118922541147184036733315951319882951393680244889300888643273749673904098125184827995580592344380205,93418401976485155267765264017888906858570514291073600489866537839718520343975356392886952696144749055890551062904479211201739961182485328695,38272799312110423488034482592338364184573630456714708762119008230390579659185283963527749953221378786492058814692469962855077210338104,20837155275656409911255397880262620644602361981495538627124850597938399757578825717893582848717128675871609153429072889983807421555815370094392127,21245665339448997833298188755916924124025980109803533212601920385706995624830014903982899843613287150557167963328343240008063235785856701308187470,2593465007256957743322532807118765151858640150122501612866445404050250406670006910885709784305400334143932265939479804008998632203639517721423,546034762331604668467948157996973867548404315584763155910440915594343028535089451129693555868789466253271445846068124469801815,553306377988297403056419226385334348986516767097370249322572052342361492238688875933770637183626334386594949178343381411148633,37212228904644310105152611895270385142313818,113142882069763141805438157203163495012609779825529977626479433655723770259864460227840191380589142669754654535233855459888132650466991255105585478218590,4671454717448581311730172364010898283578324067109518996002743727892628608115686702183564009523748641128001986103845525853218911148,2967419107278430314271948193896984103465901,765283548991366391953533042834545924985409653072474935215473476342114695750797476566155832328304568870587567393683212035841903628678847107543983,38268561107775733443640971740019803893409853859953003939881345737684891566365896646891362183823558752837167085663135321623138819748790,38268561107775733443640971739992924768785736039593388452651932455816793491214539118028909271588713567872919591770187523613558696948684,2568159390231881893821167562968978726704528970604263758477637164953185110142847142329478582739693080114306523888796179147840552102443475907542,28639154649409556412004920046181435487201250643273639590758719598188245643901384403043499343718157951639366202689390463115942166575448588877758118629063025650583472785911294841887765473,128979286193639648940546087694053998140123083375366270827982303328558889006516831102665098823677293528479600450780896442365230325775866363003832779479082818338001714603923800536558887012931473221202943]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 45678802536966913092870780788445556416450745464136568459542918836548535703339138671214101690948568340983974056712647805908526055499884605354800835854641854220557179353813493156115589247713205749890569976113583564462026201854099913979397211365918247629280969158359141300982549345409779093001026987606426564654403850431941325037418878239034232075058792623109988549905657557517069522766485719538418746874710699779206067583357771436266041808206018599878411513621844455218544939001603872874269721477711536969713522369731814715517136784419722432993512961205306778559298819285221691754137526041224480631859230665033782780974282014229604669107823617483979599524591564843368510879640236854116179079101963294309306526012019830281699964615711628020822254558041184693195593763094930884591034807586845099559979702567457671026308250497628168163061887729278506029437567036248380491069200648986865282238053095795367985841561704254575700710762802630176299316467301137538556202612168304082635752127457176436055276194409793508266431110953924191837029550984803952883985370441350538081756241669116600623690545367498517927770049721767193372462979902547375704473319239617473422923309533406132408189138045042302161081322997204430596190402558058662160089609516735039597014504800401599320403818408054965191840254305362874504591895022694385675643598213443549984033608013383389209126359273318952658606517263067420348272003879239626098238516179060325087690891926129325551320376667176003429630979508041420300467794418295128832374877071711518096082013466469725972014298199955487691629428202800992848458506349750692205181270398905891890013831715488207312345349119514061132261802051609965854839566934376871210762894366115534030868740812235370686983503685676310183214013257170804216662094202110885135034515279017299633148247408368591530669720562452864033683264339729168631905517872660585752018065742775939589857956697984198556687923775628994271710025851012206815233080904400922557814367836252093682335914912824390335440698237781725831285897528274190730952912933253506457949725063235104706684049817479787423871528964744399087915256862358060614346165840687768476210552396406550018977915766929233526583951567579767867464115712256651483684808215725408447707854723554063799469072766969401689036540287364386642144479958215066296733015183971322822274939984585721571196286841029669300636959686357594133645909954623526442210546575808762994191641168375363262922444857782509891550807344563216416354321978276737983460016266316560037166852018074405839292439816175901159962392375725088511110161924355387553454070815447312183164927812655288325330900916799800193825614878643866619280100426204333172920824470969831445704320500236483927227072668626929193658961421344440707416673189997436129781217055793950405521436623159823139592401960250098256518028039842368523217225878096595269659136713731309512687432031777081088446894679818164110160745843843610806843393353)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [568428033274374339757444289056583986522591524220178182213708393534263524713219497969521840372434821527483598153415790732358973,564792225446027972463208754862403745803535298463874635507642825160254292861419785567483299715016387460821846487278162261685566,2593465234455066619195488235691523149661768676731818256490263783098658832967459294108193297703692017583339966848679015901917975585918745163090,2618770851480142468696853493386951915529825054345507922077024145873331970422415356206717965325342409881903474800922779152851916276220593026397,1392042666323261786518787098435029377443528443605226217833455840921367174379384657245680833709098539954409990705444087992387132044649,169927083291413792299436434439925001120091688512408046336691504276437407675752673400797648969127672325103730743998238894598501747,37484379015278242631172371360724341,297767842154853556604282876861412816300,366887697935669181995280843995990734253,1392042666323261786518787098430546060170275997537305437163607759600906013905469773815274407226027910235205752900750083685985099560367,11403613522520160555161903910379760660017385010014013176491670248827839894162227947735423466905550378252816494054934349443138779376367096,51914863016730653731897142508947457211422219800337396269890114821120130758028096077542186257433564771519499580384527902051424555140533255988923827218502752308658789928777215]
def s19 := Replay.carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 851419540053399993016468422155997490200521964987136122427853723710293193894059009027543091327343934143318766244631707384070465165783880397161429152034198955012600563463145899446778808515005155222703987208887826599389816047823103183573504327113619106714315429468668853142772345299104169295682774933276001838911190995568135149969285632525679151343980364016219597878469347501896845308300813118519420974630153288868174325128674179152919983448757714834175213750422386316050476584861342960977366905264481290170270637736758821498523076087566405078901214678624570585892366728756101090331417289133393607948261154529216039356272212022279107303227871780212867829808259427686480221666821142684906344694851974972673287886730498424522095751492488845308573861780026258873773633352409274864700544067000438331345578083347949780775572881623991982705349404487504236824213850107452063821309529517405518993162066010726645499842999234642324470916562164891484727319911327446022259525740987469164135896068243019684449180389504449214511530980041025557927232365260540890229269045823723578414825825396404110597402485882054932104311326276202399191481229920971118943541250256565456861587752759208666530606957788415499133949822521362757856913811296359122355137427003993965699708477982493542104465298851703948088248788455114874448702260092818060873434738084237573868517778885776514578392869222362307271288127672772525624199434183603391247286611696417299296125168590876378256299110103610484271465536003100606785211994062681958399977568107699237003762500771432433881041013925943079366271850395606840141234866677069030664874631607074466686862211208708726113256664265605241381189735922113517918682453317465989996089265165733042220068339758218452991966222428425066237107670106894589111369411395101618148773126273094380457908264365225669610131806606221135722353633874810255290787518262613327821016971212753154130476230556722082900113715062814021438026495870152381290207307186880868783917194624566845804138154810851237053586011486764296461205444325740527909383786907366417054216237471009178574467582727845969111544771151790421783301268036593971047494704540318807881031753098436111831535889899788897512199510990704199619636252434937878764419635893675260245559825702779051804031229773208197522432190736084963427891708601779539600322318126404076590389858224123798090777059374661809281995259506028371904050191257863153893332190702041905370719645397858492590007412056058116204793833902416938317893565305677615348235480636827004655576639152052434443521240427106430000337932833960706290848685826076160381686735855532454956963258323671339122232394784845144956561436873574045643162204102630684912743209964580946474512564905053279950245805423552795918765402718220925043423396377199663096993397818965570585644910285980815899395535688078542436880382676691047413624658083944673319495671215968414207356)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2532110859325733666113561904988650142047456266868781321010697683844973896279478087268045584640969161104713398830510487250]
def s20 := Replay.carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 211 s19 13824 (Replay.Compact.unpack 211 13824 16566679042450852944092754102680649285190859446389339518539073901331272787022583564200775731663314069457763429284080557732879859884054665747205397435229204201316462344476507948328506729341945970955264101889027086511792687816819942906385982100695570193315392082603928049621065671712157614273986649204257572011245371492648696989871545838933565097818507917010750362526733295106824380440695282436370195144669266940690822262008920823508606343326684398822233076923403139409164307637811427006477614357006886306063241878394753507324689619837203067453162679254842266052568830509131241732565927316294478824769003035111075655752555577758811871863486626754473225007454478499446229638950499463202031744091584650540451809090100384899893221454655592714282453869892098979766660525468337507732627416240420944396545079849881895397543825156929975470585916460948605810972488736989399546522936569381771000786262500053113267833673439290115120090188456251913204041007582819871149756823854549184592237436761187702514686605457837136804583383064561092990499793094261398046608662035335840748647396337195467699316488786484509950895753347451584170746022666635886649260069298594755396175366589604)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3620269878370480917692427983296544883110002884615945057516582417883365114472 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 14034
  rw [show get s20 14034 = 3620269878370480917692427983296544883110002884615945057516582417883365114472 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3620269878370480917692427983296544883110002884615945057516582417883365114472)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b15 : f 15 = false)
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
    (b67 : f 67 = true)
    (b72 : f 72 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b78 : f 78 = false)
    (b79 : f 79 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = false)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3620269878370480917692427983296544883110002884615945057516582417883365114472 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3620269878370480917692427983296544883110002884615945057516582417883365114472 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=30 ∨ z.val=45 ∨ z.val=53 ∨ z.val=58 ∨ z.val=64 ∨ z.val=66 ∨ z.val=99 ∨ z.val=103 ∨ z.val=120 ∨ z.val=123 ∨ z.val=131 ∨ z.val=135 ∨ z.val=144 ∨ z.val=153 ∨ z.val=155 ∨ z.val=156 ∨ z.val=159 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=224 ∨ z.val=227 ∨ z.val=240 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b15,b22,b26,b29,b32,b33,b49,b51,b60,b61,b65,b67,b72,b76,b77,b78,b79,b86,b90,b102,b112,b113,b120,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun a => j16.mp (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j10.mpr trivial)
  have b72 : plus l z d 72 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j14.mp (eq.mp a))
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
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j15.mp (eq.mp a))
  have b125 : plus l z d 125 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 60 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 60 1) (portPin (p:=z) (d:=d) (t:=l) hp 60 1 ins (by decide))
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b15 b22 b26 b29 b32 b33 b49 b51 b60 b61 b65 b67 b72 b76 b77 b78 b79 b86 b90 b102 b112 b113 b120 b125
