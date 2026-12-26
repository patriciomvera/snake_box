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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4211067))) (.fork (leaf 4522433) (.fork (leaf 39729766433) (leaf 4243765)))) (.fork (.fork (leaf 466329117457) (.fork (leaf 16084282273381965851) (leaf 128108474212521))) (.fork (.fork (leaf 56007327) (leaf 871577492225609516479488327712)) (.fork (leaf 44562194537) (leaf 68723570810925))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 23 47 9 (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56628540203047) (.fork (leaf 57842559) (leaf 130303738880045))) (.fork (leaf 70927023824959) (.fork (leaf 62129454243881) (leaf 52615184480)))) (.fork (.fork (leaf 55597677) (.fork (leaf 42548682827) (leaf 68727329300533))) (.fork (.fork (leaf 4309325) (leaf 470490374939)) (.fork (leaf 97318524526761) (leaf 4210995))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 16 5 (by decide)),⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(incC true 26 52 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 107211444477955) (.fork (leaf 1129071441495734758279360872520) (leaf 69826572574799))) (.fork (leaf 54516201) (.fork (leaf 931005867666333557036501762136) (leaf 72018749857795)))) (.fork (.fork (leaf 138005018271867) (.fork (leaf 130303738617901) (leaf 68727732019293))) (.fork (.fork (leaf 125908377247941) (leaf 65427854876711)) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 10 5 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 41206341687) (.fork (leaf 4292977) (leaf 112706183602189))) (.fork (.fork (leaf 105014166282395) (leaf 57236277)) (.fork (leaf 59930162339885) (leaf 1010224360840220446634527490072)))) (.fork (.fork (leaf 56318661) (.fork (leaf 44532435656713) (leaf 4391265))) (.fork (.fork (leaf 689) (leaf 62127843434513)) (.fork (leaf 124806583574659) (leaf 4588029))))) :=
  ⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(monoC true 25 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 20 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66528037642281) (.fork (leaf 55794309) (leaf 4407735))) (.fork (leaf 53332555800657) (.fork (leaf 43219853397) (leaf 440421933773)))) (.fork (.fork (leaf 4489677) (.fork (leaf 138005018599635) (leaf 472101184289))) (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 68725987057693)) (.fork (leaf 38118957065) (leaf 4538825))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 4399639))) (.fork (.fork (leaf 125909316427875) (leaf 54860307)) (.fork (leaf 95119231787051) (leaf 836910939368709852820780105746)))) (.fork (.fork (leaf 139105066770555) (.fork (leaf 4407763) (leaf 57731273482311))) (.fork (.fork (leaf 452503003883) (leaf 69825498701911)) (.fork (leaf 601) (leaf 109412615250051))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (.fork (leaf 467537224469) (leaf 85218258280467))) (.fork (leaf 119310502125765) (.fork (leaf 67627146567755) (leaf 460020114175)))) (.fork (.fork (leaf 4506029) (.fork (leaf 4538837) (leaf 113812943986823))) (.fork (.fork (leaf 455724622579) (leaf 42817151055)) (.fork (leaf 1138971334737397541162416439372) (leaf 470893077275))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 67626072629275) (.fork (leaf 99509627953203) (leaf 107213323526147))) (.fork (.fork (leaf 4292893) (leaf 4243787)) (.fork (leaf 102815008776219) (leaf 28039358603267)))) (.fork (.fork (leaf 141304358510783) (.fork (leaf 129207850852451) (leaf 4563499))) (.fork (.fork (leaf 54696447) (leaf 4260137)) (.fork (leaf 58384681) (leaf 4374829))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 53, 113, 117] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 51809779796) (leaf 4588005))) (.fork (leaf 55450203) (.fork (leaf 42334217805837) (leaf 110511187370119)))) (.fork (.fork (leaf 114912723574861) (.fork (leaf 57285435) (leaf 4407727))) (.fork (.fork (leaf 62125695672337) (leaf 4456857)) (.fork (leaf 56367819) (leaf 106115691307167))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 15 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124801751244899) (.fork (leaf 62127843418129) (leaf 100616656707719))) (.fork (leaf 476933612333) (.fork (leaf 128108608430249) (leaf 106115288719541)))) (.fork (.fork (leaf 43756789853) (.fork (leaf 94018647187587) (leaf 53926305))) (.fork (.fork (leaf 139104664330421) (leaf 99513654485029)) (.fork (leaf 112707257344075) (leaf 1109271653573455062324326170688))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 30 61 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 48453926946) (.fork (leaf 129207851573347) (leaf 450892194535))) (.fork (leaf 4374827) (.fork (leaf 1049843277505555235159850156072) (leaf 4571561)))) (.fork (.fork (leaf 841863304062557166928214507540) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234))) (.fork (.fork (leaf 4571585) (leaf 49796268086)) (.fork (leaf 4506083) (leaf 134702591025205))))) :=
  ⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(incC true 13 26 4 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 40132468775) (.fork (leaf 138003407790235) (leaf 112706183635021))) (.fork (.fork (leaf 57056031) (leaf 747749031476021552104815771662)) (.fork (leaf 15940131898786537499) (leaf 18143082831881)))) (.fork (.fork (leaf 871577491081897872010833952800) (.fork (leaf 44964896879) (leaf 4440533))) (.fork (.fork (leaf 69827243728991) (leaf 66527500754985)) (.fork (leaf 55614063) (leaf 42682916941))))) :=
  ⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 16 6 (by decide)),(carry (bothC h 37 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 31339772813353) (.fork (leaf 53565813) (leaf 4227361))) (.fork (leaf 57465681) (.fork (leaf 67626206978075) (leaf 703197093815532109814848192524)))) (.fork (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 69826438291535) (leaf 16480603444543774819))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 130307497500845)) (.fork (leaf 56548065) (leaf 54663675))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 26 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(monoC true 11 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 732911281978543932467369525284) (.fork (leaf 4276601) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 4292909) (leaf 4243837)) (.fork (leaf 51407077454) (leaf 4473317)))) (.fork (.fork (leaf 453979579121) (.fork (leaf 623) (leaf 4358513))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 62125695672361)) (.fork (leaf 4210971) (leaf 1010214688548219814063071363096))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 461496689413) (.fork (leaf 106115691372719) (leaf 42686259806))) (.fork (leaf 113811198697607) (.fork (leaf 444985893593) (leaf 100617059377319)))) (.fork (.fork (leaf 58203051) (.fork (leaf 4334095) (leaf 457201197817))) (.fork (.fork (leaf 668530540958528860065840054278) (leaf 4522423)) (.fork (leaf 69826975162455) (leaf 57662313))))) :=
  ⟨⟨⟨(incC true 20 41 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 30 10 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68725718556701) (.fork (leaf 575) (leaf 4530727))) (.fork (.fork (leaf 464852542219) (leaf 48051224604)) (.fork (leaf 4292907) (leaf 137997233119323)))) (.fork (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 58384725) (leaf 4276565))) (.fork (.fork (leaf 140204578660475) (leaf 95115071037453)) (.fork (leaf 117111747322053) (leaf 50601672770))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 4972718) (leaf 65424633258023))) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 57105189) (leaf 68727060930605)))) (.fork (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (.fork (leaf 4325729) (leaf 45636067449)) (.fork (leaf 69823216672815) (leaf 443643552467))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58022805) (.fork (leaf 4235779) (leaf 4489725))) (.fork (leaf 4211071) (.fork (leaf 66527500738601) (leaf 53823291506)))) (.fork (.fork (leaf 53332690018337) (.fork (leaf 641) (leaf 128106594902153))) (.fork (.fork (leaf 69827109511271) (leaf 57613155)) (.fork (leaf 22541129293829) (leaf 53332555767837))))) :=
  ⟨⟨⟨(monoC true 29 10 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 4374813) (leaf 4456905))) (.fork (leaf 16228415060087103611) (.fork (leaf 464449839883) (leaf 129207986053219)))) (.fork (.fork (leaf 448207512287) (.fork (leaf 4358441) (leaf 137997098901619))) (.fork (.fork (leaf 4588027) (leaf 1158785629363652716749034520660)) (.fork (leaf 52212482138) (leaf 56630687948871))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 11 22 6 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 631) (.fork (leaf 437334549187) (leaf 121509793800269))) (.fork (.fork (leaf 68727597867061) (leaf 4407711)) (.fork (leaf 4506031) (leaf 76425118900227)))) (.fork (.fork (leaf 18143888236565) (.fork (leaf 69826572574823) (leaf 16516663028424859803))) (.fork (.fork (leaf 138004481728715) (leaf 4538777)) (.fork (leaf 105015642808479) (leaf 124801482776611))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 931005867408065628105368862776) (.fork (leaf 100617059360903) (leaf 58399683))) (.fork (leaf 11545476112387) (.fork (leaf 747768376060085868192602570766) (leaf 655)))) (.fork (.fork (leaf 53959077) (.fork (leaf 4211023) (leaf 473577759523))) (.fork (.fork (leaf 99517816021045) (leaf 861672762837928402911926845516)) (.fork (leaf 583) (leaf 56908557))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 7 4 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 48856629288) (leaf 55073325))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 4497955)) (.fork (leaf 4424105) (leaf 58384761)))) (.fork (.fork (leaf 4555177) (.fork (leaf 140204713140347) (leaf 4243835))) (.fork (.fork (leaf 4555201) (leaf 4473315)) (.fork (leaf 101716973494325) (leaf 593))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4276533) (.fork (leaf 138003407855771) (leaf 91818818592899))) (.fork (leaf 4432411) (.fork (leaf 70926889525345) (leaf 16079778123998781467)))) (.fork (.fork (leaf 101716973658265) (.fork (leaf 871577492225609516479488393248) (leaf 665))) (.fork (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172)) (.fork (leaf 66527500755017) (leaf 52883652708))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 455456154355) (.fork (leaf 635) (leaf 713101822022495500225963294736))) (.fork (.fork (leaf 121509793341517) (leaf 68727329169461)) (.fork (leaf 4342093) (leaf 57449295)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767))) (.fork (.fork (leaf 56531679) (leaf 54532587)) (.fork (leaf 4227449) (leaf 72019286728707))))) :=
  ⟨⟨⟨(incC true 16 32 5 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 7 (by decide)),(monoC true 10 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004481663099) (.fork (leaf 4227373) (leaf 940910596906454227163330347068))) (.fork (leaf 4210967) (.fork (leaf 55401045) (leaf 24740152582149)))) (.fork (.fork (leaf 615) (.fork (leaf 767577834835439090877182820374) (leaf 4309361))) (.fork (.fork (leaf 122606352326811) (leaf 68726792233005)) (.fork (leaf 16516627844052246619) (leaf 1010224360840251973481320841240))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139100905971885) (.fork (leaf 124801482793059) (leaf 5014110))) (.fork (.fork (leaf 787387293610801321311109234718) (leaf 96217938911367)) (.fork (leaf 54303183) (leaf 4407759)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 58186665) (leaf 4301323))) (.fork (.fork (leaf 4325759) (leaf 127008023044231)) (.fork (leaf 54494462076) (leaf 457066963705))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),⟨(monoC true 30 9 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 668530540958600925356459376646) (.fork (leaf 4456887) (leaf 645))) (.fork (leaf 29140078370853) (.fork (leaf 66528440279095) (leaf 138005018599603)))) (.fork (.fork (leaf 57645927) (.fork (leaf 40134925950981) (leaf 4407731))) (.fork (.fork (leaf 68725718556749) (leaf 569)) (.fork (leaf 99509627953173) (leaf 4497955))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 27 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4587977) (.fork (leaf 464718308107) (leaf 46732801122309))) (.fork (.fork (leaf 129208120270947) (leaf 54876693)) (.fork (leaf 4210987) (leaf 137997233119347)))) (.fork (.fork (leaf 140204578857083) (.fork (leaf 70926889607285) (leaf 134705812644067))) (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 40669405231) (leaf 965653078595662189055595044870))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 121509793849421) (.fork (leaf 911196408632676376074215096368) (leaf 57088803))) (.fork (leaf 67627146567723) (.fork (leaf 56171187) (leaf 4260193)))) (.fork (.fork (leaf 45501833335) (.fork (leaf 443509318355) (leaf 58006419))) (.fork (.fork (leaf 4440573) (leaf 61026049810447)) (.fork (leaf 1084509830362490931464203714614) (leaf 639))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),⟨(monoC true 19 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),⟨(incC true 8 16 4 (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4530727) (leaf 4325661))) (.fork (.fork (leaf 16480616639220310139) (leaf 120407194820635)) (.fork (leaf 46843117578) (leaf 448073278175)))) (.fork (.fork (leaf 4276521) (.fork (leaf 58384685) (leaf 4358525))) (.fork (.fork (leaf 51944013910) (leaf 87421443301511)) (.fork (leaf 454248047345) (leaf 4210999))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(incC true 11 22 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),⟨(endC h 21 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 110512261111943) (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892))) (.fork (leaf 16228362279233740827) (.fork (leaf 138004616012003) (leaf 4473241)))) (.fork (.fork (leaf 461765157637) (.fork (leaf 140200686117039) (leaf 124802288115811))) (.fork (.fork (leaf 445254361817) (leaf 114912858317001)) (.fork (leaf 931005867666333555936184696888) (leaf 62128917192777))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 20 41 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 127005875314855) (.fork (leaf 58383297) (leaf 66526426882133))) (.fork (.fork (leaf 96214716899343) (leaf 70927023743073)) (.fork (leaf 55958169) (leaf 4210959)))) (.fork (.fork (leaf 101717107974313) (.fork (leaf 53332287299617) (leaf 653))) (.fork (.fork (leaf 53942691) (leaf 56628003282983)) (.fork (leaf 134705544077493) (leaf 653673446877058986333161201670))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel)),⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99513654485013) (.fork (leaf 4596271) (leaf 56892171))) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 129207851311203) (leaf 55056939)))) (.fork (.fork (leaf 137996964552795) (.fork (leaf 1049843277800734667185996464168) (leaf 58384743))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 841863303177095435342177665044)) (.fork (leaf 139105067163771) (leaf 95115071070253))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),(endC h 50 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4325755) (.fork (leaf 452368769771) (leaf 599))) (.fork (leaf 91819355463811) (.fork (leaf 911196409186092209084383756336) (leaf 112707257376845)))) (.fork (.fork (leaf 4210991) (.fork (leaf 67627280851043) (leaf 15935627749403353115))) (.fork (.fork (leaf 56138415) (leaf 26939175854089)) (.fork (leaf 871577492225609516479488393296) (leaf 671))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel)),⟨(incC true 14 28 4 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 473980461859) (.fork (leaf 4473301) (leaf 118211393167559))) (.fork (leaf 455590388467) (.fork (leaf 1084509830362490931463398277174) (leaf 5218380)))) (.fork (.fork (leaf 53582199) (.fork (leaf 106113677910169) (leaf 470758843163))) (.fork (.fork (leaf 106114751766697) (leaf 67626341195803)) (.fork (leaf 136903762026697) (leaf 4227357))))) :=
  ⟨⟨⟨(incC true 28 56 11 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 16 32 6 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 5 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 69826438291503) (leaf 16476099295160590435))) (.fork (.fork (leaf 139104127393965) (leaf 87421577486363)) (.fork (leaf 463241732871) (leaf 125909315919971)))) (.fork (.fork (leaf 54680061) (.fork (leaf 4301323) (leaf 58384669))) (.fork (.fork (leaf 97318390243373) (leaf 4407803)) (.fork (leaf 4309293) (leaf 4268551))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 21 42 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 11 4 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4211047) (.fork (leaf 56630151028807) (leaf 55433817))) (.fork (leaf 24740957888517) (.fork (leaf 435857973953) (leaf 121510062301261)))) (.fork (.fork (leaf 4391281) (.fork (leaf 57269049) (leaf 141304224751809))) (.fork (.fork (leaf 119311441764553) (leaf 4243739)) (.fork (leaf 4506089) (leaf 56351433))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel)),⟨(incC true 3 7 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115691372703) (.fork (leaf 5218911) (leaf 4211007))) (.fork (.fork (leaf 54335955) (leaf 62128917192781)) (.fork (leaf 96218610196615) (leaf 476799378221)))) (.fork (.fork (leaf 141304358985919) (.fork (leaf 70927023808625) (leaf 55827081))) (.fork (.fork (leaf 43488321625) (leaf 472369652513)) (.fork (leaf 68725718491165) (leaf 99513654550581))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩⟩,⟨⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1168690358751333830316596461656) (.fork (leaf 1109271653573446052925511303232) (leaf 55024167))) (.fork (leaf 4309291) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 61029808365607) (leaf 117110136316053))) (.fork (.fork (leaf 452771472107) (leaf 14844413698051)) (.fork (leaf 139103053717709) (leaf 53002939))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4227441) (.fork (leaf 88521357615255) (leaf 467805692693))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 66526963769417)) (.fork (leaf 26941189365777) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 460288582399) (leaf 138001260044443)) (.fork (leaf 681) (leaf 62128917192783))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 19 38 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 55777923) (leaf 43085619283))) (.fork (leaf 66524279119913) (.fork (leaf 140202699579551) (leaf 53746059)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 69827109511255) (leaf 138005152948451))) (.fork (.fork (leaf 40133315338245) (leaf 68725987057741)) (.fork (leaf 4555265) (leaf 99513654485043))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 4473289) (leaf 16223910910703919227))) (.fork (leaf 56711925) (.fork (leaf 47245819920) (leaf 133606032564323)))) (.fork (.fork (leaf 137997098901611) (.fork (leaf 58384695) (leaf 141304224768245))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 66528037642343)) (.fork (leaf 128108608643239) (leaf 100615582834823))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩⟩,⟨(monoC true 22 7 (by decide)),⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),⟨(endC h 26 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42414448713) (.fork (leaf 66528306044981) (leaf 4243789))) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 80823165411331) (leaf 62129856897103)))) (.fork (.fork (leaf 16512158879041675419) (.fork (leaf 138004481728683) (leaf 56498907))) (.fork (.fork (leaf 4227345) (leaf 124802288148579)) (.fork (leaf 54483429) (leaf 931005867666333557036501631032))))) :=
  ⟨⟨⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62128917192721) (.fork (leaf 478410187567) (leaf 37933755179011))) (.fork (.fork (leaf 66526963769431) (leaf 70926889590897)) (.fork (leaf 55990941) (leaf 106115288703145)))) (.fork (.fork (leaf 871577492225609515379708264480) (.fork (leaf 4260175) (leaf 57826173))) (.fork (.fork (leaf 134702322065461) (leaf 4587993)) (.fork (leaf 91818415939715) (leaf 466194883345))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel)),⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456897) (.fork (leaf 1193447346517305449837751713954) (leaf 451160662759))) (.fork (leaf 139105066262651) (.fork (leaf 4456873) (leaf 58384765)))) (.fork (.fork (leaf 470624609051) (.fork (leaf 4276531) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706)) (.fork (leaf 139104127590573) (leaf 463107498759))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨(incC true 26 52 8 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4342033) (.fork (leaf 4260217) (leaf 58384657))) (.fork (.fork (leaf 72020360470531) (leaf 138004481400955)) (.fork (leaf 4243757) (leaf 886434585716887172541300916262)))) (.fork (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 4555189))) (.fork (.fork (leaf 41743278143) (leaf 767577834835439091427274178582)) (.fork (leaf 53188935) (leaf 53328528777233))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 15 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4334095) (.fork (leaf 57252663) (leaf 16512123694669062235))) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 56335047) (leaf 124801751228515)))) (.fork (.fork (leaf 5014111) (.fork (leaf 787387293610801321311109300254) (leaf 54319569))) (.fork (.fork (leaf 62127843418185) (leaf 125906229502117)) (.fork (leaf 476665144109) (leaf 141304358985967))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),⟨(monoC true 25 7 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 96210421866511) (.fork (leaf 54628696190) (leaf 55810695))) (.fork (.fork (leaf 4473271) (leaf 440556167885)) (.fork (leaf 29140078338053) (leaf 827006209981051255601953849358)))) (.fork (.fork (leaf 472235418401) (.fork (leaf 4440499) (leaf 51132995575837))) (.fork (.fork (leaf 38521659407) (leaf 99513654517813)) (.fork (leaf 1134023806189564056888371396682) (leaf 133606166782051))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel)),⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 27 55 9 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54893079) (.fork (leaf 4243755) (leaf 137997233119339))) (.fork (leaf 4211027) (.fork (leaf 4506027) (leaf 4243797)))) (.fork (.fork (leaf 140204578791547) (.fork (leaf 4473299) (leaf 688339999733882083300511727622))) (.fork (.fork (leaf 124808731320451) (leaf 65428391780451)) (.fork (leaf 50467438656) (leaf 116008879808643))))) :=
  ⟨⟨⟨(monoC true 12 6 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 69825498701903))) (.fork (leaf 4972590) (.fork (leaf 4407687) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 467671458581) (.fork (leaf 26941189365801) (leaf 62129722662957))) (.fork (.fork (leaf 460154348287) (leaf 138001528610971)) (.fork (leaf 679) (leaf 1143923699357457876775989264462))))) :=
  ⟨⟨⟨(incC true 14 28 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 24 49 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 96210421899279) (leaf 945862961526514563876414799934))) (.fork (leaf 118210990497927) (.fork (leaf 53689057392) (leaf 455858856691)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (.fork (leaf 4342045) (leaf 4424137)) (.fork (leaf 16476112489837125755) (leaf 56695539))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54712833) (.fork (leaf 4309289) (leaf 137997233135739))) (.fork (.fork (leaf 58384687) (leaf 1158785629216065251710269030484)) (.fork (leaf 4391293) (leaf 42280214599)))) (.fork (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 70926620958809) (leaf 16223858129850556443))) (.fork (.fork (leaf 4522393) (leaf 140200686117023)) (.fork (leaf 931005867666333557035696324664) (leaf 127004935774343))))) :=
  ⟨⟨⟨(monoC true 11 6 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 22 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 478275953455) (.fork (leaf 7147429601283) (leaf 55974555))) (.fork (leaf 4260111) (.fork (leaf 101717107974297) (leaf 43891023967)))) (.fork (.fork (leaf 57809787) (.fork (leaf 39058595863) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 4473305) (leaf 466060649233)) (.fork (leaf 1109252612881106658073752371264) (leaf 133605898084451))))) :=
  ⟨⟨⟨(incC true 31 62 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 28 8 (by decide)),⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 451026428647) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699)) (.fork (leaf 65427989127267) (leaf 50064736314)))) (.fork (.fork (leaf 4276489) (.fork (leaf 40266702889) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 57072417) (leaf 66526963769429)) (.fork (leaf 70926621089889) (leaf 136904835670185))))) :=
  ⟨⟨⟨(incC true 13 26 5 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel)),⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 88520954912905) (.fork (leaf 56154801) (leaf 44531361898505))) (.fork (leaf 443375084243) (.fork (leaf 62127843434573) (leaf 57990033)))) (.fork (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4522453) (leaf 53286355050))) (.fork (.fork (leaf 55630449) (leaf 66524279136309)) (.fork (leaf 67626072694811) (leaf 1267728283084220674327277469824))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel)),⟨(monoC true 19 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 8 16 3 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 119311307448473) (.fork (leaf 4243741) (leaf 61029808201775))) (.fork (.fork (leaf 4211019) (leaf 14844950634499)) (.fork (leaf 127008827564131) (leaf 447939044063)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4325753) (leaf 103915728511021))) (.fork (.fork (leaf 4358445) (leaf 114912724066501)) (.fork (leaf 454113813233) (leaf 42334217674757))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 767577834835439091427274276902) (.fork (leaf 92919001325703) (leaf 67627817787491))) (.fork (leaf 4424089) (.fork (leaf 461630923525) (leaf 673482905652448238364382052364)))) (.fork (.fork (leaf 445120127705) (.fork (leaf 53331750395921) (leaf 58219437))) (.fork (.fork (leaf 4366867) (leaf 70927023808609)) (.fork (leaf 457335431929) (leaf 649))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),⟨(incC true 20 41 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 9 19 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 30239724216359) (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493))) (.fork (.fork (leaf 4563499) (leaf 4407755)) (.fork (leaf 112706183602251) (leaf 56875785)))) (.fork (.fork (leaf 133606435217507) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 58384737)) (.fork (leaf 97318390292525) (leaf 4342101))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005018534011) (.fork (leaf 97318389293101) (leaf 125908377215173))) (.fork (leaf 4440501) (.fork (leaf 69825364418639) (leaf 4260209)))) (.fork (.fork (leaf 112707257475149) (.fork (leaf 1064700371882249584611597336622) (leaf 62125695688749))) (.fork (.fork (leaf 1208304440598833875863278780520) (leaf 1010224360840251973481320742936)) (.fork (leaf 26940249612297) (leaf 106115557138605))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4366867) (.fork (leaf 46173003905) (leaf 53331750412305))) (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 4268551) (leaf 118211393151111)))) (.fork (.fork (leaf 66528037642313) (.fork (leaf 643) (leaf 140202699514015))) (.fork (.fork (leaf 53762445) (leaf 54429248413699)) (.fork (leaf 4440525) (leaf 69827109511223))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 57629541) (leaf 53332555702301))) (.fork (leaf 99509896421429) (.fork (leaf 4465183) (leaf 4506057)))) (.fork (.fork (leaf 464584073995) (.fork (leaf 29139004465157) (leaf 47380054034))) (.fork (.fork (leaf 125909316690019) (leaf 54843921)) (.fork (leaf 737863646672391243276268879882) (leaf 137997098901595))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 22 44 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (.fork (leaf 34637770743847) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 70927023824991) (leaf 62129454243913)) (.fork (leaf 118207768879239) (leaf 633)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 437468783299) (leaf 112713163448397))) (.fork (.fork (leaf 66528305913909) (leaf 4292941)) (.fork (leaf 57432909) (leaf 99517815234611))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel)),⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 119311441666201) (.fork (leaf 89619258433539) (leaf 51129505521691))) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 62129856897071) (leaf 56515293)))) (.fork (.fork (leaf 4260113) (.fork (leaf 54499815) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 7129) (leaf 70926889590881)) (.fork (leaf 85218258296859) (leaf 136904835899561))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel)),⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 871577492225609516479219892256) (leaf 33538661785629))) (.fork (.fork (leaf 473711993635) (leaf 4243805)) (.fork (leaf 138003542139035) (leaf 56924943)))) (.fork (.fork (leaf 4489665) (.fork (leaf 49259331630) (leaf 4407779))) (.fork (.fork (leaf 95115071037483) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4473257))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4211067))) (.fork (leaf 4522433) (.fork (leaf 39729766433) (leaf 4243765)))) (.fork (.fork (leaf 466329117457) (.fork (leaf 16084282273381965851) (leaf 128108474212521))) (.fork (.fork (leaf 56007327) (leaf 871577492225609516479488327712)) (.fork (leaf 44562194537) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 56628540203047) (.fork (leaf 57842559) (leaf 130303738880045))) (.fork (leaf 70927023824959) (.fork (leaf 62129454243881) (leaf 52615184480)))) (.fork (.fork (leaf 55597677) (.fork (leaf 42548682827) (leaf 68727329300533))) (.fork (.fork (leaf 4309325) (leaf 470490374939)) (.fork (leaf 97318524526761) (leaf 4210995)))))) (.fork (.fork (.fork (.fork (leaf 107211444477955) (.fork (leaf 1129071441495734758279360872520) (leaf 69826572574799))) (.fork (leaf 54516201) (.fork (leaf 931005867666333557036501762136) (leaf 72018749857795)))) (.fork (.fork (leaf 138005018271867) (.fork (leaf 130303738617901) (leaf 68727732019293))) (.fork (.fork (leaf 125908377247941) (leaf 65427854876711)) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))))) (.fork (.fork (.fork (leaf 41206341687) (.fork (leaf 4292977) (leaf 112706183602189))) (.fork (.fork (leaf 105014166282395) (leaf 57236277)) (.fork (leaf 59930162339885) (leaf 1010224360840220446634527490072)))) (.fork (.fork (leaf 56318661) (.fork (leaf 44532435656713) (leaf 4391265))) (.fork (.fork (leaf 689) (leaf 62127843434513)) (.fork (leaf 124806583574659) (leaf 4588029))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528037642281) (.fork (leaf 55794309) (leaf 4407735))) (.fork (leaf 53332555800657) (.fork (leaf 43219853397) (leaf 440421933773)))) (.fork (.fork (leaf 4489677) (.fork (leaf 138005018599635) (leaf 472101184289))) (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 68725987057693)) (.fork (leaf 38118957065) (leaf 4538825))))) (.fork (.fork (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 4399639))) (.fork (.fork (leaf 125909316427875) (leaf 54860307)) (.fork (leaf 95119231787051) (leaf 836910939368709852820780105746)))) (.fork (.fork (leaf 139105066770555) (.fork (leaf 4407763) (leaf 57731273482311))) (.fork (.fork (leaf 452503003883) (leaf 69825498701911)) (.fork (leaf 601) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (.fork (leaf 467537224469) (leaf 85218258280467))) (.fork (leaf 119310502125765) (.fork (leaf 67627146567755) (leaf 460020114175)))) (.fork (.fork (leaf 4506029) (.fork (leaf 4538837) (leaf 113812943986823))) (.fork (.fork (leaf 455724622579) (leaf 42817151055)) (.fork (leaf 1138971334737397541162416439372) (leaf 470893077275))))) (.fork (.fork (.fork (leaf 67626072629275) (.fork (leaf 99509627953203) (leaf 107213323526147))) (.fork (.fork (leaf 4292893) (leaf 4243787)) (.fork (leaf 102815008776219) (leaf 28039358603267)))) (.fork (.fork (leaf 141304358510783) (.fork (leaf 129207850852451) (leaf 4563499))) (.fork (.fork (leaf 54696447) (leaf 4260137)) (.fork (leaf 58384681) (leaf 4374829)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 51809779796) (leaf 4588005))) (.fork (leaf 55450203) (.fork (leaf 42334217805837) (leaf 110511187370119)))) (.fork (.fork (leaf 114912723574861) (.fork (leaf 57285435) (leaf 4407727))) (.fork (.fork (leaf 62125695672337) (leaf 4456857)) (.fork (leaf 56367819) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 124801751244899) (.fork (leaf 62127843418129) (leaf 100616656707719))) (.fork (leaf 476933612333) (.fork (leaf 128108608430249) (leaf 106115288719541)))) (.fork (.fork (leaf 43756789853) (.fork (leaf 94018647187587) (leaf 53926305))) (.fork (.fork (leaf 139104664330421) (leaf 99513654485029)) (.fork (leaf 112707257344075) (leaf 1109271653573455062324326170688)))))) (.fork (.fork (.fork (.fork (leaf 48453926946) (.fork (leaf 129207851573347) (leaf 450892194535))) (.fork (leaf 4374827) (.fork (leaf 1049843277505555235159850156072) (leaf 4571561)))) (.fork (.fork (leaf 841863304062557166928214507540) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234))) (.fork (.fork (leaf 4571585) (leaf 49796268086)) (.fork (leaf 4506083) (leaf 134702591025205))))) (.fork (.fork (.fork (leaf 40132468775) (.fork (leaf 138003407790235) (leaf 112706183635021))) (.fork (.fork (leaf 57056031) (leaf 747749031476021552104815771662)) (.fork (leaf 15940131898786537499) (leaf 18143082831881)))) (.fork (.fork (leaf 871577491081897872010833952800) (.fork (leaf 44964896879) (leaf 4440533))) (.fork (.fork (leaf 69827243728991) (leaf 66527500754985)) (.fork (leaf 55614063) (leaf 42682916941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 31339772813353) (.fork (leaf 53565813) (leaf 4227361))) (.fork (leaf 57465681) (.fork (leaf 67626206978075) (leaf 703197093815532109814848192524)))) (.fork (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 69826438291535) (leaf 16480603444543774819))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 130307497500845)) (.fork (leaf 56548065) (leaf 54663675))))) (.fork (.fork (.fork (leaf 732911281978543932467369525284) (.fork (leaf 4276601) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 4292909) (leaf 4243837)) (.fork (leaf 51407077454) (leaf 4473317)))) (.fork (.fork (leaf 453979579121) (.fork (leaf 623) (leaf 4358513))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 62125695672361)) (.fork (leaf 4210971) (leaf 1010214688548219814063071363096)))))) (.fork (.fork (.fork (.fork (leaf 461496689413) (.fork (leaf 106115691372719) (leaf 42686259806))) (.fork (leaf 113811198697607) (.fork (leaf 444985893593) (leaf 100617059377319)))) (.fork (.fork (leaf 58203051) (.fork (leaf 4334095) (leaf 457201197817))) (.fork (.fork (leaf 668530540958528860065840054278) (leaf 4522423)) (.fork (leaf 69826975162455) (leaf 57662313))))) (.fork (.fork (.fork (leaf 68725718556701) (.fork (leaf 575) (leaf 4530727))) (.fork (.fork (leaf 464852542219) (leaf 48051224604)) (.fork (leaf 4292907) (leaf 137997233119323)))) (.fork (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 58384725) (leaf 4276565))) (.fork (.fork (leaf 140204578660475) (leaf 95115071037453)) (.fork (leaf 117111747322053) (leaf 50601672770))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 4972718) (leaf 65424633258023))) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 57105189) (leaf 68727060930605)))) (.fork (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (.fork (leaf 4325729) (leaf 45636067449)) (.fork (leaf 69823216672815) (leaf 443643552467))))) (.fork (.fork (.fork (leaf 58022805) (.fork (leaf 4235779) (leaf 4489725))) (.fork (leaf 4211071) (.fork (leaf 66527500738601) (leaf 53823291506)))) (.fork (.fork (leaf 53332690018337) (.fork (leaf 641) (leaf 128106594902153))) (.fork (.fork (leaf 69827109511271) (leaf 57613155)) (.fork (leaf 22541129293829) (leaf 53332555767837)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 4374813) (leaf 4456905))) (.fork (leaf 16228415060087103611) (.fork (leaf 464449839883) (leaf 129207986053219)))) (.fork (.fork (leaf 448207512287) (.fork (leaf 4358441) (leaf 137997098901619))) (.fork (.fork (leaf 4588027) (leaf 1158785629363652716749034520660)) (.fork (leaf 52212482138) (leaf 56630687948871))))) (.fork (.fork (.fork (leaf 631) (.fork (leaf 437334549187) (leaf 121509793800269))) (.fork (.fork (leaf 68727597867061) (leaf 4407711)) (.fork (leaf 4506031) (leaf 76425118900227)))) (.fork (.fork (leaf 18143888236565) (.fork (leaf 69826572574823) (leaf 16516663028424859803))) (.fork (.fork (leaf 138004481728715) (leaf 4538777)) (.fork (leaf 105015642808479) (leaf 124801482776611))))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867408065628105368862776) (.fork (leaf 100617059360903) (leaf 58399683))) (.fork (leaf 11545476112387) (.fork (leaf 747768376060085868192602570766) (leaf 655)))) (.fork (.fork (leaf 53959077) (.fork (leaf 4211023) (leaf 473577759523))) (.fork (.fork (leaf 99517816021045) (leaf 861672762837928402911926845516)) (.fork (leaf 583) (leaf 56908557))))) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 48856629288) (leaf 55073325))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 4497955)) (.fork (leaf 4424105) (leaf 58384761)))) (.fork (.fork (leaf 4555177) (.fork (leaf 140204713140347) (leaf 4243835))) (.fork (.fork (leaf 4555201) (leaf 4473315)) (.fork (leaf 101716973494325) (leaf 593)))))) (.fork (.fork (.fork (.fork (leaf 4276533) (.fork (leaf 138003407855771) (leaf 91818818592899))) (.fork (leaf 4432411) (.fork (leaf 70926889525345) (leaf 16079778123998781467)))) (.fork (.fork (leaf 101716973658265) (.fork (leaf 871577492225609516479488393248) (leaf 665))) (.fork (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172)) (.fork (leaf 66527500755017) (leaf 52883652708))))) (.fork (.fork (.fork (leaf 455456154355) (.fork (leaf 635) (leaf 713101822022495500225963294736))) (.fork (.fork (leaf 121509793341517) (leaf 68727329169461)) (.fork (leaf 4342093) (leaf 57449295)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767))) (.fork (.fork (leaf 56531679) (leaf 54532587)) (.fork (leaf 4227449) (leaf 72019286728707)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004481663099) (.fork (leaf 4227373) (leaf 940910596906454227163330347068))) (.fork (leaf 4210967) (.fork (leaf 55401045) (leaf 24740152582149)))) (.fork (.fork (leaf 615) (.fork (leaf 767577834835439090877182820374) (leaf 4309361))) (.fork (.fork (leaf 122606352326811) (leaf 68726792233005)) (.fork (leaf 16516627844052246619) (leaf 1010224360840251973481320841240))))) (.fork (.fork (.fork (leaf 139100905971885) (.fork (leaf 124801482793059) (leaf 5014110))) (.fork (.fork (leaf 787387293610801321311109234718) (leaf 96217938911367)) (.fork (leaf 54303183) (leaf 4407759)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 58186665) (leaf 4301323))) (.fork (.fork (leaf 4325759) (leaf 127008023044231)) (.fork (leaf 54494462076) (leaf 457066963705)))))) (.fork (.fork (.fork (.fork (leaf 668530540958600925356459376646) (.fork (leaf 4456887) (leaf 645))) (.fork (leaf 29140078370853) (.fork (leaf 66528440279095) (leaf 138005018599603)))) (.fork (.fork (leaf 57645927) (.fork (leaf 40134925950981) (leaf 4407731))) (.fork (.fork (leaf 68725718556749) (leaf 569)) (.fork (leaf 99509627953173) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4587977) (.fork (leaf 464718308107) (leaf 46732801122309))) (.fork (.fork (leaf 129208120270947) (leaf 54876693)) (.fork (leaf 4210987) (leaf 137997233119347)))) (.fork (.fork (leaf 140204578857083) (.fork (leaf 70926889607285) (leaf 134705812644067))) (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 40669405231) (leaf 965653078595662189055595044870))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121509793849421) (.fork (leaf 911196408632676376074215096368) (leaf 57088803))) (.fork (leaf 67627146567723) (.fork (leaf 56171187) (leaf 4260193)))) (.fork (.fork (leaf 45501833335) (.fork (leaf 443509318355) (leaf 58006419))) (.fork (.fork (leaf 4440573) (leaf 61026049810447)) (.fork (leaf 1084509830362490931464203714614) (leaf 639))))) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4530727) (leaf 4325661))) (.fork (.fork (leaf 16480616639220310139) (leaf 120407194820635)) (.fork (leaf 46843117578) (leaf 448073278175)))) (.fork (.fork (leaf 4276521) (.fork (leaf 58384685) (leaf 4358525))) (.fork (.fork (leaf 51944013910) (leaf 87421443301511)) (.fork (leaf 454248047345) (leaf 4210999)))))) (.fork (.fork (.fork (.fork (leaf 110512261111943) (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892))) (.fork (leaf 16228362279233740827) (.fork (leaf 138004616012003) (leaf 4473241)))) (.fork (.fork (leaf 461765157637) (.fork (leaf 140200686117039) (leaf 124802288115811))) (.fork (.fork (leaf 445254361817) (leaf 114912858317001)) (.fork (leaf 931005867666333555936184696888) (leaf 62128917192777))))) (.fork (.fork (.fork (leaf 127005875314855) (.fork (leaf 58383297) (leaf 66526426882133))) (.fork (.fork (leaf 96214716899343) (leaf 70927023743073)) (.fork (leaf 55958169) (leaf 4210959)))) (.fork (.fork (leaf 101717107974313) (.fork (leaf 53332287299617) (leaf 653))) (.fork (.fork (leaf 53942691) (leaf 56628003282983)) (.fork (leaf 134705544077493) (leaf 653673446877058986333161201670)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99513654485013) (.fork (leaf 4596271) (leaf 56892171))) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 129207851311203) (leaf 55056939)))) (.fork (.fork (leaf 137996964552795) (.fork (leaf 1049843277800734667185996464168) (leaf 58384743))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 841863303177095435342177665044)) (.fork (leaf 139105067163771) (leaf 95115071070253))))) (.fork (.fork (.fork (leaf 4325755) (.fork (leaf 452368769771) (leaf 599))) (.fork (leaf 91819355463811) (.fork (leaf 911196409186092209084383756336) (leaf 112707257376845)))) (.fork (.fork (leaf 4210991) (.fork (leaf 67627280851043) (leaf 15935627749403353115))) (.fork (.fork (leaf 56138415) (leaf 26939175854089)) (.fork (leaf 871577492225609516479488393296) (leaf 671)))))) (.fork (.fork (.fork (.fork (leaf 473980461859) (.fork (leaf 4473301) (leaf 118211393167559))) (.fork (leaf 455590388467) (.fork (leaf 1084509830362490931463398277174) (leaf 5218380)))) (.fork (.fork (leaf 53582199) (.fork (leaf 106113677910169) (leaf 470758843163))) (.fork (.fork (leaf 106114751766697) (leaf 67626341195803)) (.fork (leaf 136903762026697) (leaf 4227357))))) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 69826438291503) (leaf 16476099295160590435))) (.fork (.fork (leaf 139104127393965) (leaf 87421577486363)) (.fork (leaf 463241732871) (leaf 125909315919971)))) (.fork (.fork (leaf 54680061) (.fork (leaf 4301323) (leaf 58384669))) (.fork (.fork (leaf 97318390243373) (leaf 4407803)) (.fork (leaf 4309293) (leaf 4268551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211047) (.fork (leaf 56630151028807) (leaf 55433817))) (.fork (leaf 24740957888517) (.fork (leaf 435857973953) (leaf 121510062301261)))) (.fork (.fork (leaf 4391281) (.fork (leaf 57269049) (leaf 141304224751809))) (.fork (.fork (leaf 119311441764553) (leaf 4243739)) (.fork (leaf 4506089) (leaf 56351433))))) (.fork (.fork (.fork (leaf 106115691372703) (.fork (leaf 5218911) (leaf 4211007))) (.fork (.fork (leaf 54335955) (leaf 62128917192781)) (.fork (leaf 96218610196615) (leaf 476799378221)))) (.fork (.fork (leaf 141304358985919) (.fork (leaf 70927023808625) (leaf 55827081))) (.fork (.fork (leaf 43488321625) (leaf 472369652513)) (.fork (leaf 68725718491165) (leaf 99513654550581)))))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830316596461656) (.fork (leaf 1109271653573446052925511303232) (leaf 55024167))) (.fork (leaf 4309291) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 61029808365607) (leaf 117110136316053))) (.fork (.fork (leaf 452771472107) (leaf 14844413698051)) (.fork (leaf 139103053717709) (leaf 53002939))))) (.fork (.fork (.fork (leaf 4227441) (.fork (leaf 88521357615255) (leaf 467805692693))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 66526963769417)) (.fork (leaf 26941189365777) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 460288582399) (leaf 138001260044443)) (.fork (leaf 681) (leaf 62128917192783)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 55777923) (leaf 43085619283))) (.fork (leaf 66524279119913) (.fork (leaf 140202699579551) (leaf 53746059)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 69827109511255) (leaf 138005152948451))) (.fork (.fork (leaf 40133315338245) (leaf 68725987057741)) (.fork (leaf 4555265) (leaf 99513654485043))))) (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 4473289) (leaf 16223910910703919227))) (.fork (leaf 56711925) (.fork (leaf 47245819920) (leaf 133606032564323)))) (.fork (.fork (leaf 137997098901611) (.fork (leaf 58384695) (leaf 141304224768245))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 66528037642343)) (.fork (leaf 128108608643239) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (leaf 42414448713) (.fork (leaf 66528306044981) (leaf 4243789))) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 80823165411331) (leaf 62129856897103)))) (.fork (.fork (leaf 16512158879041675419) (.fork (leaf 138004481728683) (leaf 56498907))) (.fork (.fork (leaf 4227345) (leaf 124802288148579)) (.fork (leaf 54483429) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (leaf 62128917192721) (.fork (leaf 478410187567) (leaf 37933755179011))) (.fork (.fork (leaf 66526963769431) (leaf 70926889590897)) (.fork (leaf 55990941) (leaf 106115288703145)))) (.fork (.fork (leaf 871577492225609515379708264480) (.fork (leaf 4260175) (leaf 57826173))) (.fork (.fork (leaf 134702322065461) (leaf 4587993)) (.fork (leaf 91818415939715) (leaf 466194883345))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456897) (.fork (leaf 1193447346517305449837751713954) (leaf 451160662759))) (.fork (leaf 139105066262651) (.fork (leaf 4456873) (leaf 58384765)))) (.fork (.fork (leaf 470624609051) (.fork (leaf 4276531) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706)) (.fork (leaf 139104127590573) (leaf 463107498759))))) (.fork (.fork (.fork (leaf 4342033) (.fork (leaf 4260217) (leaf 58384657))) (.fork (.fork (leaf 72020360470531) (leaf 138004481400955)) (.fork (leaf 4243757) (leaf 886434585716887172541300916262)))) (.fork (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 4555189))) (.fork (.fork (leaf 41743278143) (leaf 767577834835439091427274178582)) (.fork (leaf 53188935) (leaf 53328528777233)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (.fork (leaf 57252663) (leaf 16512123694669062235))) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 56335047) (leaf 124801751228515)))) (.fork (.fork (leaf 5014111) (.fork (leaf 787387293610801321311109300254) (leaf 54319569))) (.fork (.fork (leaf 62127843418185) (leaf 125906229502117)) (.fork (leaf 476665144109) (leaf 141304358985967))))) (.fork (.fork (.fork (leaf 96210421866511) (.fork (leaf 54628696190) (leaf 55810695))) (.fork (.fork (leaf 4473271) (leaf 440556167885)) (.fork (leaf 29140078338053) (leaf 827006209981051255601953849358)))) (.fork (.fork (leaf 472235418401) (.fork (leaf 4440499) (leaf 51132995575837))) (.fork (.fork (leaf 38521659407) (leaf 99513654517813)) (.fork (leaf 1134023806189564056888371396682) (leaf 133606166782051))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54893079) (.fork (leaf 4243755) (leaf 137997233119339))) (.fork (leaf 4211027) (.fork (leaf 4506027) (leaf 4243797)))) (.fork (.fork (leaf 140204578791547) (.fork (leaf 4473299) (leaf 688339999733882083300511727622))) (.fork (.fork (leaf 124808731320451) (leaf 65428391780451)) (.fork (leaf 50467438656) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 69825498701903))) (.fork (leaf 4972590) (.fork (leaf 4407687) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 467671458581) (.fork (leaf 26941189365801) (leaf 62129722662957))) (.fork (.fork (leaf 460154348287) (leaf 138001528610971)) (.fork (leaf 679) (leaf 1143923699357457876775989264462)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 96210421899279) (leaf 945862961526514563876414799934))) (.fork (leaf 118210990497927) (.fork (leaf 53689057392) (leaf 455858856691)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (.fork (leaf 4342045) (leaf 4424137)) (.fork (leaf 16476112489837125755) (leaf 56695539))))) (.fork (.fork (.fork (leaf 54712833) (.fork (leaf 4309289) (leaf 137997233135739))) (.fork (.fork (leaf 58384687) (leaf 1158785629216065251710269030484)) (.fork (leaf 4391293) (leaf 42280214599)))) (.fork (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 70926620958809) (leaf 16223858129850556443))) (.fork (.fork (leaf 4522393) (leaf 140200686117023)) (.fork (leaf 931005867666333557035696324664) (leaf 127004935774343))))))) (.fork (.fork (.fork (.fork (.fork (leaf 478275953455) (.fork (leaf 7147429601283) (leaf 55974555))) (.fork (leaf 4260111) (.fork (leaf 101717107974297) (leaf 43891023967)))) (.fork (.fork (leaf 57809787) (.fork (leaf 39058595863) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 4473305) (leaf 466060649233)) (.fork (leaf 1109252612881106658073752371264) (leaf 133605898084451))))) (.fork (.fork (.fork (leaf 451026428647) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699)) (.fork (leaf 65427989127267) (leaf 50064736314)))) (.fork (.fork (leaf 4276489) (.fork (leaf 40266702889) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 57072417) (leaf 66526963769429)) (.fork (leaf 70926621089889) (leaf 136904835670185)))))) (.fork (.fork (.fork (.fork (leaf 88520954912905) (.fork (leaf 56154801) (leaf 44531361898505))) (.fork (leaf 443375084243) (.fork (leaf 62127843434573) (leaf 57990033)))) (.fork (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4522453) (leaf 53286355050))) (.fork (.fork (leaf 55630449) (leaf 66524279136309)) (.fork (leaf 67626072694811) (leaf 1267728283084220674327277469824))))) (.fork (.fork (.fork (leaf 119311307448473) (.fork (leaf 4243741) (leaf 61029808201775))) (.fork (.fork (leaf 4211019) (leaf 14844950634499)) (.fork (leaf 127008827564131) (leaf 447939044063)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4325753) (leaf 103915728511021))) (.fork (.fork (leaf 4358445) (leaf 114912724066501)) (.fork (leaf 454113813233) (leaf 42334217674757)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 767577834835439091427274276902) (.fork (leaf 92919001325703) (leaf 67627817787491))) (.fork (leaf 4424089) (.fork (leaf 461630923525) (leaf 673482905652448238364382052364)))) (.fork (.fork (leaf 445120127705) (.fork (leaf 53331750395921) (leaf 58219437))) (.fork (.fork (leaf 4366867) (leaf 70927023808609)) (.fork (leaf 457335431929) (leaf 649))))) (.fork (.fork (.fork (leaf 30239724216359) (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493))) (.fork (.fork (leaf 4563499) (leaf 4407755)) (.fork (leaf 112706183602251) (leaf 56875785)))) (.fork (.fork (leaf 133606435217507) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 58384737)) (.fork (leaf 97318390292525) (leaf 4342101)))))) (.fork (.fork (.fork (.fork (leaf 138005018534011) (.fork (leaf 97318389293101) (leaf 125908377215173))) (.fork (leaf 4440501) (.fork (leaf 69825364418639) (leaf 4260209)))) (.fork (.fork (leaf 112707257475149) (.fork (leaf 1064700371882249584611597336622) (leaf 62125695688749))) (.fork (.fork (leaf 1208304440598833875863278780520) (leaf 1010224360840251973481320742936)) (.fork (leaf 26940249612297) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 4366867) (.fork (leaf 46173003905) (leaf 53331750412305))) (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 4268551) (leaf 118211393151111)))) (.fork (.fork (leaf 66528037642313) (.fork (leaf 643) (leaf 140202699514015))) (.fork (.fork (leaf 53762445) (leaf 54429248413699)) (.fork (leaf 4440525) (leaf 69827109511223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 57629541) (leaf 53332555702301))) (.fork (leaf 99509896421429) (.fork (leaf 4465183) (leaf 4506057)))) (.fork (.fork (leaf 464584073995) (.fork (leaf 29139004465157) (leaf 47380054034))) (.fork (.fork (leaf 125909316690019) (leaf 54843921)) (.fork (leaf 737863646672391243276268879882) (leaf 137997098901595))))) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (.fork (leaf 34637770743847) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 70927023824991) (leaf 62129454243913)) (.fork (leaf 118207768879239) (leaf 633)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 437468783299) (leaf 112713163448397))) (.fork (.fork (leaf 66528305913909) (leaf 4292941)) (.fork (leaf 57432909) (leaf 99517815234611)))))) (.fork (.fork (.fork (.fork (leaf 119311441666201) (.fork (leaf 89619258433539) (leaf 51129505521691))) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 62129856897071) (leaf 56515293)))) (.fork (.fork (leaf 4260113) (.fork (leaf 54499815) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 7129) (leaf 70926889590881)) (.fork (leaf 85218258296859) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 871577492225609516479219892256) (leaf 33538661785629))) (.fork (.fork (leaf 473711993635) (leaf 4243805)) (.fork (leaf 138003542139035) (leaf 56924943)))) (.fork (.fork (leaf 4489665) (.fork (leaf 49259331630) (leaf 4407779))) (.fork (.fork (leaf 95115071037483) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [118368613908542942973958,120129755602808163110929,984185451737702101558333458,120139825651574157971476,984185451792022408108281878,120139825651606370488344,127596536662731886634,127596536630518583345,116292382422731106390066,8451416384296620163979120693,8451416384296690532723298359,559878120757257931113495510918467671,147384471650,122368679916897112170,8313575523995877288760840308,3347527697054273456135469600886,36775956599,38386765944,40534511737,43219193978,44830003323,45366939772,49125494909,51273240702,53420986495,53957922944,54494859393,55568732290,56105668739,56642605188,57179541637,58253414534,59327287431,59864223880,62548906121,64159715466,66307461259,66844397708,68992143501,170744811662,7933077041267435314578821263,1901354979472,1907260625041,127989809984170758291,70363060031578063471875343061149,15624128417435806,15575371702440095,1038482444534174224814242,8451416384314775299976958142,303476245283290184458277059,1761687081160,8204768656978469449680130250,146312696011,170726461644,148996395213,64907355517319433304240132390916302,115702014128147984322767,147384996048,144700641490,2275064072654846713770461000619386356819918759701680352,37971087502987729356439623719227620,118260847290719539437,103009051139467647226094,121467608145554378996,1546346762942753162776418475827936876466423,281815159004974887521045105129060307193,244597424051107799771622916636940865799,4586566354429101257452281882572462297370,252573684006177816238196290913606439195,8153984033592630577723019550,4482700129461215894136961126892461297952,125910552866,281815158975264327168581929053797486883,150606221605,7923106419746847741335381119274,1840079802667,959924146214113622600290605,974875963039274552627502,981369216953220314796336,987862470867166076965170,991109097824138958049587,7356828727185507732824659269435200897831558848760349331765,1906829233628789268760224428599329563179497323753771321,4479511246942883287180971623146208727356,89162127092199144606650601701643293897115918668098,15324652449206598,1797660381513,15320253865824586,37808897559263344393583656522289486,66777521439370740430017735266639,2463368815891396524965253886115029513221703662145874,1031704150026294503215445,69236481321630906087779769586008,145237709145,1798198038875,1798735696225,311057201673539447808240220712296157539,122729011869162672492,567164715057864448183450861143331182,125106960857369153908,1846523040117,1852427899255,1025170976152472486154622,121503641340619854207,1834710438272,15126698479161731,306806014093868873628156406454549713856738529670,110979053482423726641543,15478992077164938,1028742545615871454318989,1025495918658898573234574,1022249291701925692150159,15223485031092626,25151980588367353846827924534792596,14634074856264085,14682453367886230,8451718616184010128357429656,134473048839004391865198345694923741438059707109787,20743052159596410192788860657480965740592833438237229203042583626418313226604529131858911680856067413647084274479764680577511,281811021314183953288591506789509632488,165333134916631357438408335803191534024847324623743403004394,337644682622688423273093138116352283121,91179424960177299764347730679570161083774405285014139293910657147179512,121467801659600867833,1101603216089123978159704847960623535298879574400045564,50131909146325583605942085080470720550286394222832798871836987110064739375441351167]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 673919408389501795931808939112739367779618197315966013015923913753279155739232211720752182392314533368624513354053969130490634270357061358444651760420709650412356533478739009749228416632503706007556105169127702092058726098380184045534530843611153669528509443648897589879128581010818082578249425725244278952447143471149417029499793605453187834262998983872236881772714546166360551539810373775360174999607671846840699307700505183306941457994749467741229345714060154087896281041943081768683383403949768919910389240846689238853003932235855681906330522939868483234465677701857819586631130660556976596106060520692887994598310856086428750523627650678195520740079262570153653408031925260999825562335989810788383242901898128255080084882425144747145115060000873724757080434393521425735226597742614021089776395706690109919437728645798300798195843204149583605215346294057871235708317309422961171422201658056493481924280688453659363241100943230521795738340917583042694530040348374079378456987783201338442083752090783388006666533330633899441856119422019779088533624083326388644610801191604869549880334453178883302860909285292424851971084931081829994747782706966741124932767691430535095130423558204692402174381081059264502844278512124652681972165164213118557648347921638170864151012165785545038184254938851357298970913052049704781316744236350029652526525213801253649809063809462733930017638037448881521458566346963122850208507592069518656863778718690881599836837897355029533607999440104456391187837053925390160672512853024143688604999079200091392018647574999155684256330943850334037350154722607516373996540441636631578238401693402333880914840592260028306588125277240514501845761993289604992785485008814672476230775395267342935282781144928959618644471726718307700978004557894837212875453567024675535035207339077756012285741395805227216226625992067199339543956670249114267216112476580633020431518881304446949117083530524244972733408152904421905906036080340843283624235418397199591093072916160140498427667900003116876477893030338109808620928842774755624793405687901114520415659567656337812559513702909774827943093217602838875657411071559383581786212836302056480541580693999469885839367876714722141659468138858472178687714549004743151461101808423739267335155580931946305424586555517691682887707280049892736870765948871342905244685230410031675014580440962913303732902991779776362440773535916841829362080710040853620113180368606735954566316069087467661441013238051258503182709779868038524676290011686476361180630027252317703830593269698483741623431525260064782197611128928166297756185848930298503677502444981642136388174959397509586503020000436356291593586744693458191646049896142393112739320188341508353876822954736539760400916157170375117767117626930347798392779570307166119648567696903329623948384674527939928681837568655987456924570784244868162277206091721475708151889601681235668344578871629348332722808977459713266623537532086148034788555043334325671379416716406828522331313196812475963087373047220331544112369014581734885231832136165382917274492873843911791594287413835933212585742041059027030981547250378107789228237041754738131130442568365444383608107749002934257299445507659542825138331729122213380686645705679653457307577057097891219732552159726634)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [15474204284391963,15421421283807772,148459786793,90882677945258400215863650415757043863914721474203512487433321524073002,123125328636371276331,160702828759445231709515636518265313858624540599905508033663574,1392042666323261786516983307639042188727824319119021846550457531694795705816345125786237569742973964232430589800876963863902038364859,15131114779873980,69235813989854400959545846600406,567185007398778506051506683612304087,412094234064215766092853796186501831172830451718394189166116427936975579212227104838362,38682367038498999303421315741032926048948990,126764729727234609919,779715480163821961848913371475798953349708419718439396020399081174150419208,38682501290526603175637321275183071092642574,4721985020816235739213540194724495856415,1031664230066418248323880,1544543071196068588884867125147094755274978732817126188,576414187769016089404685779075404594,1038455442166899510088504,90882677945258400221852518750129751296983870997466661231228419102053177,3268289863133344097525284803386,730416145139295392617681729139864373028979547398476603,70581075013579181215741166588734,70581075010332554258768285504319,57003381317803621266705598980817587093056845648773,57004139461467950948881932758473788029012697027464,1051739546661867618931596,567179788214572678761046820105851796,147386045333,36707424001001085249352314232383174139286455,4615343940339763719919879951288,15227883614475193,93418401976485156176959316883458146725886087758282612411333386126354397006553730076942165231739443054157595442962367563309560160443221251010,21265856197914095537522028699470039752834773965780128726,122688934872,225985959985051634747715398348646781914,1051739511868956834993118,465487007996747841508577504632874462407737085380012928372142708186203122770560459313163229959481972129570160510374894,68480489809510574106834746552625879391438042486187791650842154590863321579731889402830326478516475589154091337535745037300,68480467640921067594909691495369098631174689993071245170029277257884548882697009202237350620001493500180415243265780061183]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2919654660139558436945918477982772513271620427532765239693331362154904458752350645058002339627283363206021302831042227979380210988557405522730591417631693931106586594866102820351695369918440553547597915558477344721940607662657206912277323075023015255566482886385456486519064742490645949661939638639035829735214979796486831217629042475066114798997385661250037504529217584466265384691533019094831483817111920950097465166698735059989594419252724671520643632344271854366013189550716549232662390412092111287309643365655454487397503569941745158098992469121790887547484085192143499391466793848192996590818668281932189207916532740597533316508881147929065291298866181561510340891052227334487366712231889728301838436890526436715742299106700268099089513060373022122307601106499888033369863951687101844103207290926511606722730201315976043811006366559902966208515215578814816015552270859649044210541689649291224662356504483117583248247025699417880332468408597774878543837765935986158687853315932253789048901219459949810811446404756527764802536286560177180809287529210249459029021228570772624200902027759002347403039760212718929245537596494545703278834008217456241232454735503293325351639785855557011781841044837930769595516210742999388996910008676539768760918754354218659449935938580494573740409962513214747869384926001861793237717186784474456063040364827533369216083749695952796513907249742928604582086941910035211964475361662862369456891772432589565266959312338155786651342594524768334981064393419471368365180493198254702088759674315126722548578205294421442157517792531912345201852092258459222739494239556807984827760532591187577948584576863935160528425491973079125075477566565638747509889760469872041915975255329591724780803689107433324102846461083392981152438034354218379310098539619715203508393422370439449068130788063967425314323422686571506165335140630635052580172908435294351997522475319380089814810287914431144593973740881686956809675798861709460209617849646536252278619028477967144812524017862010106192569712159284039767456643964911854997726455231997300680055415193064987530293731420593365943613465468878499411909609853178627363881636104225628186499218352852933673501792261618247826865454498048121326825560127744590654000058745129314976599410385062733390720859467053162353835742194512099680797124249187982164714369378957257147027393174889561838792513561278180947411887662587085638782264860791012741938235113350902820062774901190824819431888331633495774150204808486480187429764469110911742175485226025696898555971389968216939872842455955917637758794521339823380879631537671474139053585934575127715104113398976887567800514380711798244105677854085651034017613008361088011203229986721708273084826932409987663518166773612582001568175145812911310929603944369821704276138606106842988517628673604427865770829214023833077890216520867393618463339814370009949732575721330171689689968535388029508)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [125106912478857532470,89398875192,37440999681248359627212899617362448564196421,21332293111556207734601726883917981499227096578043286601,77466545242665020852533411524153708139746655867981,308768338320569638685837463156680318141639791694,11403613522520160555147127256179033610058336822223026966941364383348323763346367461723062564680794415515566134000945503536505318711334103,126332331384838100206,15175076990784751,15570967213479153,576414167305527414603870466802521334,576414167304315092601760240004044025,2526479550425874612289507124983806653972608562321521711793550574378362334044485829342537202489040675011767230832684875220265456282274032096657,303081509091134938580820626119015536019,1031664230066418248324515,51806890572784310427004891623566606403043879474156999680978747505331301878492468669,563594357363085862583400853043746243,244597423605448176703030321461914473924,17228848493038744660099527828258672720603938039553456474163299961731651025,605596502395342859349655892801334785621373491425577478751914563036,229579516026061895519168188801417394868982202234223313043908351033483956899155536776827984049018357,8536047980341835442569942520,69927305056879083593766737876474,17228524963805309381613947990110598286922858575863014852749538621558724095]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 13088884244269622134562490886803539479623845923143105017621106556411089745786590479957305316418988803224219749883763488004182320972692884483268686427203955574392172448526652415455945981968104070847335635810719541390279390972599962215400494352130925714865512960409413880089502176177313364705941796401736209892506473625266442882167458131098333551977911463424462444071626860895610501864074955002367225611181880839937325228147995618126051069833878135000711756446879424639617248976726997973304213910689968535010933242601180355395156086541641369433722647553873650143186882564669321175109122930834013303804140635736776429649078773779988343358539049362709792685468260977294685129174265585870138117912142042415010647385418805077712291651638300459802931813707875874918868300773793228951515679617131583254121432018694276579657526999935785418007178517987878879660778708604656620925707241106183817121948809228424931068486007874658923415095200943850701888784110690399014878178415483423866060927931920490685936001714962742368258674467806099312323002195334486044095823291581381229147880044513022091445915356770162394798181013146612633234124341996908400282071891042054137247912676076936913357459107905787170800435691786741472064083400048005266220650909025060368089087198289701588883761645833818427853648587318779676858138587204386165286532057990429236090029924026763723540464674687550829288239560172811076695745676050726467553637531604028167211172492386585925152500374315030524433701006106085048997647180658770551960691131353172755256544787463752765213153181367077368781048618712178836827714691666554988124007194233275454423444042939275370406854787025829406795750798072988876208213433861270269710328854424690909724244083988904893387192462228363729976807058993168673256984740723147318121605660243264542827662225701991717770474558660797317939178127347418739145116768858230479249777060363140585562460812889863680895208402437702017001289025409061640824288682096123331027164565260832998367567914439606384654740117954252011692934586688157497680933713222200504813865554824426528014862506953696501666247804955888692358221582642959710395961513292930012153042875891351154723476147391760875262780787296253059576123581704905133853504233835870554286758125920820057213098060626196721599264783043188742928371141665915044338414018473106545289001885429810664060676344988874188071442341200465010058458346101889166386311001864072740579227334821761582410724048874609402914951032275872855963430863217084924333875882645715230655195302147695871128713927123791192033480726043402601660104808921032991790322472109237081510838247923708526900170246437121639327623543692018474987314000895114721172414915933556728846215217601634628400573232339942328440010451327501332047668240045643734063404637046683228303821258817746915281)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [156517474458303209121830243986759581312872513083220066260217737759836896073372,199394179373058743697148950166381139614,233962301555045857633859777429498762961,308408148245346022007996475217749835690015693642763880834173654098921183355039774089665185850668289865067468486602864417052507956249204503,36707427988685072604099932943804354980321053,148458739486,114098476831,1393964740100260887103775631151765384992550,69927305056287634861903425378088,302758918641572932101807937937879040707545634604,730416145005420137376698494945947303714536061382432557,311059716959742275538589418610991175502,122296565148254541730,51235545172137670892993278238598263665382028036626215571376101256068267136238941482547013944998962909960869527960818324523836002755535633155830902514623092200118362648451071]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 6004341104687278232840835726831461469988550762464033965812847733128577713464060009764557721809822723164465254716292278373261395380622391922687260549708508116694882410838370340133922802429417677774021274435477046479331565394895563098472239166864139339919067843069839062816497591566053503264584947198938022638594939146406183439196746736123067404039715569937234442325429634695285899288964857471613343800119564880762134384606547166950882590576682850329761699398151512931125845027489930759014055982037956637598219063551755410398526148664165592463913670496381732995762952059514163264544707631213724345330506821068939634868040035595090615224157215962421173587952632804117183567186238221017068658072466929511027765529117762022961192637163873801096970713656683444508703283511800600151468200627984263106017886817022356462550256913956635338900690508626666558005409102163890538424737661579833543747347068255448443375105053289009180213547811449374135419277038034436113673212585195485694383355649218849423960475021836763528111301949398825785285291857881691460548451957015890212453334361091520090480620624746780726552382809939793181868652427379515687766299068582311538647958469716115801727306082464020999194621415822776438482333244665313035489640166075714882647600333905807408187991261107997421155710260368743334715314058510184031687835737353302741902412674599860080948058032503548614897096531709058992489794231039749953327129198552404662769669750736997287165041760765782533320584149682548837478746389083156434186164947499480673696201429382855463824321193482532544722252474596131936345218248806497225319336470337357720063068389578282016213334998830656968334343549574004098230959702128898163734150371512968758421405157353119643748989208197455042405645325877188048257534773918671347903911442038572953783437750299674762860868954170030221660874167285509267292397379348155402288023687735866407007080389284267441815400266786415843483093520137443856081069387055376517785449322641213604466597053961282931447357186335429694126015546701583511054691385413752234661418704636455022665245765872453955363290074937463869662063687422486585242103429284979467286453994684994116694515978252313583312350960909178528576480256010682350478957199881046981462518442512391839814815366818663414974964067475107565878865227812029107981317255578577400965049279107774944896264498231771577939460560205993166235310546203718236357497758164748254394541507077268127506953732825699933352212284546382027583002133821322672443297664976673544891538224449368967114108569540490742769651027086778533078689691022069795657055893618720853082974857276853881519713417919514830474944798753840934855202396756819408044015598599695892460973913397308677143691358797870190634510689090454597858965195469098196)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [302758885974465707691715445453916727257797335050,572681748346290966598018158214354964,69451935860136988395560926025752,127161046494980151340,4691412762077711676392349616762386487342,1051739115552189626390715,8615850366254026133736364222,125143235944992741649,8398524109233535368553404789,8345329897430965788102203766,8015285767888661174575798647,126372767029025151352,8371927150906203168004217209,8121673306050084797419723130,8148270264377416997968910715,1392042666323261786516983270911707086243786126236380983843959086175417423617748320745644684486953066421037544046792629607302707648981,305740289611161949215212099532488088023,52651709655859675020773603903938779053780026240048041705879217989780177377474025969,19322383304432904974099893587598576388446033112893078378999,235654364512766323687016240450944589444211426991031028400654063792477972767985669162647057048541695]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 40466455928846103194176570511894204684999825010661115914597181857007948224892232441445951539803969944793659028807764091088347558588139171357271743385224936896670343836755527704833316407417927797313685514217840551292716874089378685559685691346344146316428931738791549707326051323785311656731885456434647754272989125770097301085542499889640380018918690839986460487919526074539215285834949270895307526617761290034067366087237544801356674277894317920167035103960126550548208724015332559820296405860374270663453786745991280991906705035111254758519029354369432441483431029797544011639528219855171582981801181075151344367705494489023669163676022312074693120598519338598913282500253470462052046793303429296858831265658699485158537874149115040495117612330485548821713372542396137039640205712007342687280042097619537261467404167677594386852909077879054611346183639005780699587695123734174434108621786019161066966728637773238399613236660897708703234577616942643874528086728987871743402627166920768960158366093562409957594540060231714580798722327247808568956750403895928519809402655883423862727104866364841762996529640727929443927742618092876541106811969804307229578424025138794951068865860049225330705642959323211848275751914770607308210306500479308486781755446507434121836981412935561431413862934620563056164667039784703626157762009079271584228006690466132297071842390162826272018407576575166690196975695478855674737467033438395917833407505507805102466030717264828189405170713464505307302961147667125225271883515729914336335863786151572412955880244505323045537258410300226684694335471703578372433364826346053013851089520406295676920187960990979843648096583360076530876589416651736455618977510954838242268557375314145228423127166422906811827889988067552425706330290395213458799108369689566611076272848950761782254151293309578738963358412549811626730156431362510242952009632715077338456900977445803288370295858075373486283058855732863467626546641740930660369847243542223127246486312653860623947334879012655554267294144106978538683448732170311936843745000319202179623912123737736921568181593607162238394978358051867611933987802512233889314446058709306649596497525450887544128759102743539049096877385767812576455372843955439446873534972647041940682028535786628643213514531933568249224953685370304619539732620083485170139909776686739158911578198354126083623259079917566306572070486476740952761004556143945517871318202017092359041803757309028764815304164271044492721907607983803518959576387870689047331392795499835738935659754350473831358112670506690447501101845686807866417618293991013407902228575037622656626676900656077388404873003762691732138282461615904500845505717085064911981608832833368882915092705766999544542211698562675628101758846522908811084880461767968194299375545155130829380858599963483841256540)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [38682441475266792854423040603865357403101712,4692738435204877347167925724912043530774,1051738754028333201693216,128386126751916300835,578199019353066613240411481311615531,578199019349436439635096395136178734,4692738435204877347167925724912848837167,8775354693970262656056729704309161585383432815853088163696184876890108328428951156328024328227355523710641655721597599,8451413137669663191098038952,2003742097826675105400984320001599952296617,11503453819813587651416110800063825804966090418271508534609748171484,1458260478077286005385437383645790765856017116456630395412961120397193192381223739005579136493830302943386788893799299335194540574651577588996101445426051,15527370857257861,2554350682866120707906098876110803011554641745910674,121503834854666345364,126764681347112180629,123918058929422539671,69233814506534471240789254839202,124314230557874658213,2003742097826665201880670036959400759303078,567163407788337223271637043863460779,8451413137669733559842216876,37159860451947081145861280668916654,121936281575574477743,150607010737,127161042247548443570,2603972876948478525307845899362831593364893601700807,3367337155829698736964179205064,3194457385946121152226471856358437451620142162682430236674478782427104347214754168371021716442,68800059097207241285037682957276,4736606528769869814110629977566932474852,2439272292007333915841851488161085662436326,91502356859388080941145095043104783643158537673725025543438007510604793,2538206373546804693489734838057806571624054399343615]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 101160653280257151459523947824973993045410740151943770261585884369126037235765991954994621505300770626715806720128189362472207030682909959953046258232522998167302892595549250337666201578862101847756838680852812164171843290382175078098993832494074228552308284101762003425476868958057326772679188357703108223150403449740107208986416145696308375383647268820540563831501367582189371251419185892410115488641144117491161052255825814447913107478782323615039568329725253070373679916980095319600643777694007359900417747837921125424009468063781309151390258954453166378281828935020945833587155966313250421783312665242816701952012619869924592905533783796129361689820259860035485119152643707561619293342968919424985162137747531259293047574436173943468743785907182220688058900463026741357865127475985430316738060404499201151618024676904876707472785247927219729580150888056424248039589397491792218587132070236037451700400844183866793696374531578449301324446825536261942614072991171850435337550943610189345513182924818863408273792462218866354284786944244022230915263240757127354677866900856406917357365296168861901644255517714625195288496183501905755519134643890211683675437040401585040563593528359002334172425716553714536462240852347665906819097990308766426571803931707340498361931068023746955866431807162836655627431015600384453763545688226790292686138003757207273108196762193977477088830565905603893792939703049983295775207893848695263373424391137880738361076676965326669080203383674019112320311971470536184347011685108823234571220957022273395251593641833002679668296372940491288784403412637025025684559985296289283913919673380691403742374404176601211751294840582268386151454905508785214901273170963757456282125264650157123419435198133848097200912370718468650279712469904776620686204954982353549387406999602058597234895856082699993408336375606031541145761030735373304279932123406744453201308876237532570296516519877745699315450664827044356797573495206745408676019155627744278536122406709276648061330985345483664564896584980324993838966156330203926209559573036044824554516704278039702875104470284411245246869979430405155979324026253006221418568640673836739635668509141014991327272862427175835036679227429367932449847636855498324766946197680695095673964037112819909405078407551348721128277573485210496332939293297040339132367125650570253795000900403594126578819956188885752104203671745442867341969753720769904965054662947424906330484620755986602363499768209074231944520888406935915991239763907662590086547807199542750696090549201090208630964952148064053462001258058222611955423846604890958246965617714535535230105321835609819692485717138742240365510524005950401082579784824954679195854445045903022180555093388688857350034363128231631014301679754801525907503605075456291756898087734303549633808697398960666973154426223494218150654236218703977017897247479289028225997760599045264379540)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [169927083291413792299436434437464243926243423612839475566889536886645425130094743881080303593645327107246375519083201313665817917,69235813985132034476676201389375,20402609475,174755438230887978426080964625106250420276018610168987524425,1870148246858,41945271053836209382297112546188620,67233245373428931195303618518351,567179817954143118950470444983328080,69235813985132070505473220353361,69907439983678096490954147077459,127957468826480992336143928830107358010958148405071506229828955,91502356859790158743184349493153305342591468599410451290391501816831345,3268289863133308068728265842034,70581075010332608579074835455350,1024875792218496114367869,1344005682906954889535208962346770114150218598298951043,21171883760108170570431993446772132991469456329023813537134594316265648283394868950555025657760855072224875942012325562032378471419514984796888495,576414167304310370235277370358832562,20792928152339222979494403941371923968527877498113990067,1050768556892453578113044062039788561678460143109252976932495207217856461105622944308347737917771000622773507825092,578199019349431717268613525490965959,1687921508681881252429291856719276756114888,3438761997731651399852190423626099148116184272298321051872668028523384801760875071566409810274700666229400674490110251829356647976282762730553874421076664392669756008533764683701759]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 311445242904030955080908061937435037541126282700768339277767450526445171285493125519201824718025729085275051312613682619311016808970527358463533324443084138180631676210800943453179954360743454307486827907896740471085569453397943365357644958719436953962425514714978151007869448163448715328270976717979294682839295891981678908499980283810339527995956287917465475712011056420256571128948121164545996181537984553360777273838275468818817166356258894042583946697211277774996946260277038129125889680768862663306744090905042337028995313972507105220090421325187065132016783794188698084946506608283493081532555608825727011908647754781072895402599708757265271691526258519030195680590171834415069452646164382528467765050610204514107721399644371371893326740541048176844857528140003182357275541831120855062928379670523257338765578688966054037701164831196399731949573409469115321774423544515529874541498851629147098842139907739704661254247791505386305265269701056391980406089525770233240745362932809310684961450201873268915113306112684866520682099298869082002764095308740504753919878658269311354986965617115729055066726720636683586016135679157244922820717478775343465553385846385493223416431295332538199129007929167697890859985399510275072785650711796788147543677448885671498462857280022363722386316527963003668946436960809438727073718320664819923440032355383539629311844372076618284609234622222945369772036463839578765941371049897917186518662381637345312999811598094558199727343054834886734858798599780257646526224439157500247067027001834434309626018735432710199807745139537770470027728681510586092334203643407298367709191146600013928695896663914836706534840441619375586357780660670498856967817227732281381143724144740841380199141251830223724869812418811228812685817984733474430489619868092164758432954277415105831301616976566275436137388632141867654477406427017462305801343347191763507940964643163565647156861978470194459363338980406799472143684778857620456037830095628907326180215742668614929924114996698123969321815209303401744378917840463696557682673466336674325278533017618288157477409909212308968426727063119063263272945059367287075320859853553693910553187206388032742207272143335081136986284603858968067629545520087453556653113664206878232989147489123671691125481114499527362728848870906740906643926308567817452373088932168728188641033139182053254361666171728523882830901555096072776241218768220663142458063317519410499601622492067130011829629886112971067011846327629211386736413818039430171759069162038599206674298806813631679491380180895367499805484786900988473991937680900673041935190506220292126178826470531935854162962595668517003229338786489047906829101528074013971230668365113139007351401558304152712164717932329230103442159630552883636011886942416134063607982743252269232887274646143293)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [57004986998691803668888944674686235299125120900760,225985960004830868458990729612585737881,308362720825077546577337142479756835406618591057725399607426647930396582833791285230706487265001435368216139055506324982812205423928647359,225985959965216787201858560815813762752,1024875792218496114368199,4355858894011617780503027506495912892866331,4355858894012657621121807555175727964266271,572682221933314116438563186411675427,44945948246466170469821955954420368553192850857767,20696295652132875268401006487338849171662226038603123678709217739547315160097093961677929599197072937943751275756958595979400607565567586283397038,1071213151815507886620058764044862692949749527000313468249516203433051593987914378040500213801661465240044491775947,8939110688509751148083098428950229536841304707127866441756309204484228135272694096898719691520608422736456281025093674996814495067843910948748536908897889800083840982828550927868333066332855003772472705261567]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 779973102064056974182430171569133495302386421211684497846671606195815156765369681630512178997432698519364444032360665143725183975418000967841626520440921091900619874206017010157740266962786340140360027203637067395625646186814167751075087390361415938914430461847341072327810139590990272753341271512904942163196124393550303318554787051613964593814878586813301746686658938945420666272641334814263018259839296316166893175549896804020144254268168625257389562453794722498118250427520936388343976566241504888726905101725221539033734988338913361694694083678393384540078631642411589941814899145806187038752882305858417298264655560878659616080932246255445863385832975006454345284208614178048208007855970016316449110962246059191521895395743264434646623001454439367947668840293417089234838996001964974575606659003303355269347843826976338394358221563660577954659319860850949472677688229839592394475590532420196743565427141646222350451730505464538816696743767358091284717066901657411923893087203187858713225074454415753652291276758536008305450675958567580539694763885334639409027551195432567586032271463033755306215220195801194253431877952854576033062802208426430398567346110016114819650756831650677997121640550644527489609662413167032258597505855933872214219172709114629066525815760860445229549164407932746104085441327729953757070806567416043535886429788523699671100413245944420156578187939163772178103640566202989994567856992377213716480942294661260975902848834923121068609939098945183267360077055625676559631977669264316526945125641002416746599840877251249853073810603557259696889496994774996715438678051943561098929253963654461577007484853619677155186774598537654731369494271928146835340208389158459882620597086623523240414407382726148880101758164294188675360187389064343357148196394420827397252091855951680326879043293442626397211850312444835933163960696779411922971211106255988009571824094349992312133828261198774696732735428159014619389086023188994285579973305846622750313618266473271661016163694165471408926168548163043077988481877747723672790141731539115631241553081224812568984752918144235959047895944558103721269972285769430555665487761608910649713820943313707834393631966493551635365926956763710180273168120085926786078138110117522840469964861727219893458222847038164654050303310975483834437471806073681020412421384046785837257547217942660118053242207940094542680938913049079454356337530979372792881546788872521347582055400958929782948349282170694997884355519291420547300218839187884481162234317065280076563103473845720598868015758639209863728159279071815987080499854012481951673510315755174199642447172310757550303720897229017190741856062618640872842280372107868663384034775268516745667287042617903229258250562361755060)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [37641933694467473947428850400360941822096995978726245069265948233690989115453037747888975496215994199037551428050193164157394700312637,15623750214066241,271179793743935201531046476141237641289,21727545691441644215071907933897486574417400470343684867818713673857598586863297348458830491221443674913386504088015822622031100817897309870334036,145237975126,567179788214567956376512165334589530,120674974606304747612,69235813991036703948119510982753,170730659938,38507006639033168183617315625813583937569164346243499840719137862842750963488392942277447510920485747403937485870151078568034637553772,1458264375629132490146693978612241194786260783512754266915166474458244735833451849858075891990781896507209716508340980472174972336461566170014659645644947,140939796628,18930034508934531170465072468765333110368351722234559471770,70525661661023181162414181553553287766111602090145,4736615763168766612058005986942802567331,19322975963078809724734500626296294841442391484702372503730,4692738435204877347167925724912848838835,287934734822155387854571509874017708218511732777141,287936162069858064728390949739498662776686474698938,578199039156478248738720929056661694,120540930274,38052217102712429733446032191791331,14730843690868970,297762730898501753850008625134205673786,68800059097207817745789986382140,78929697505426987951793208888932010937920818782530,37696894725716731285032002394765422208557382,2504683176903579057889618163733852709919296049521065,765283548991366391954524737770872181478440928155274165284459825751126782548335711141359205552621004599954360082166516979107864659264816201966031,425749889713101681511868834911668992016228800261765518614504230144689859822925226615258,6440516667351718903276739502680762990987851600263703413350717484891026929716797488274248046903599443928652661334013781139853875145619256725933093657446573678223685689855]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 20432525911731671130336769704416242288982402155111408977632740095389688119793731119490125790406353174093292086396887165289423810646284059424439814978656695767139775813735547533031515816386401242284173980954045218968225237351295248804667235077266242217066497810914355481150909588749476078874680727487219891946093408846008009343554875124451971003645631942552869527868854625326258340839517407162929779526667687688873095091352700620940777260051930076968742378898829180022484518692391179497887338296467148181428204802879989495917560986978359382686352944025356880092672240672590144426494618387038476363850688563372890831772951405873830008228470162060175590104445734560827378800974098832059086373316109121271018930167739801082460577735748479454866421527706360493205106506401761349023883416486626923776254070647830293102948209536135114880706925743152209422708813319383028153308506645776736258507742609848504678923615706586302365782921070947833283293238127692544987886222871305255659232235553478056103261681168813623804358704165852664722962609729682944401612188593856834589447249813446614511369603621383471064417514881464307177187456728654997253436341410706369324683582462755492082448920176492442962162188901982466489592372340045597686834992409004725721816541409589746022521722445412656571341097856481565492195797933231580582466030704262123398668545146064247051477776594567420693178197044204624488105811129501496670156211417656531712006164323712035666264969218037393147477199427938111754574939923931676334514595961471997509464207486952791343986767003591290799899409881475544749625136593941560394670494993851711239933383872800973874661285224468101489454434139091128846560392924323951019097163193437121602286251137028955217070971662993947440492787432491651799397902149515238467434356420818296602947691484588671833950184430773067944066096887479157713179221421081000357591012284617873228718921034972085043231680172956118091853622786586127871588499426145125005300305219165048773541310533878227399113636623205367808599296959377859883419468874576403869671252356276568655861557918442404259638409343488031460241931072230350776145898477335584230836265792888304826422614118117808543632785131386249878186817901547926136761669560804805391845987726440143724751782860903760240397327510350843994538041645895710438350919747323014454767843390998527219610516932294380867507642062522262265436106147169147142064902979481468584391718301731568041807685139183842206767222127965509085890111875159370053384586466260641847496652084333889079962330496361666393424270198909227205935359638960841520974843257926886740711772460042148163435845122667746857485533530878032907893326872331580372360455291627136217941131983900705425820522219907851740453512625669711530184123664618192051263020468211014863239217347667100476989858678664807710134661284827685741275351589739687861720581568)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [145237189172,69235815202176403069772645081699,69235818830280045900932190642790,4498792517521652513444419076240152011421,11403613522520160555150822096100297377636447491797440749861596090091218114024916477078632024467893649016246738026608546009556284629689053,93418401976485155267795534611253636117597777852804634622866202582532209170030268158833531847583450484708259947428638116585006721151606563718,281815078043705989663732045959830709149,16260191900040212660942904624980427776853194094480398765600144683426293999916959255137877279786033936280276096506696544156753387969102898394491775174574438477500836911856626318058860572102994535423]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 686461347460826273772852695552960862710677444482499500182298230761550525456250225491190624950488716211980122960821740407966858077252143601855100880262685590840162202136149736523553518875833552723845523603673816820874631831082392566365816850540544667775775620310968861620694925415596898488935099654088412424625937576901675602164554675721729406732122976252659889547839644794040076143339293587193734977875268450663106211701540174370245847139699800008632043733962356336310468852709956896344304711254502462215461837145691325187924232391082154283227728739218684369349315239236644693691763512075673345538040211376205212316803393694862344148449292987130148428113624882990349114992329017572410637684107822376415388074363955072414767998472877413157781701999925363996014718176164851847476077604008157747505071090214192185907201557049815395292688709085236305372575717399832198454993876689049740183713144171739223776799830046578297292930027685827367411143183254257465892680201863942580468544575141232567066575257249980034083729208701104587639133430019950773929594886373084863352400451352479381422511335914562956327842830242388057582600741533250887395043548531149599801767584143770753095432071572320492807425902362721708517642244582000065523015473934820996887402726211065769047789586861516836594431784367665162175777856370603597153522408552443101013974068073837518484943174210101659527303232132891962695743144074953305603215897667258644462096576314840075336968540634867344339988012823235009718967068155368270901001799824638642655283020354069525056104074971112793002320058133282905854827286137934705452726790654801113598554253179623090128199874041924976756664522434147697511826662998456226611232126128844222366330285368154978705692087873917568345312321968719225088904904677701208746109738882074429187165366699042728718269525595772084916288002452018823891835835677302786291697281417188522587461427338760324958690254354600706070362514478417104625059535169043544531106510903051000516284397821073428908070683089063324190908065567262897557939216801279172673690638964660166355755585635136167567541431646943818257655094768099441585476130076820968436636049384381034736574175680090630138014737050779460227032034763947861288373180937800719950762089155730765203726115587308887517164322846539046623100735362631632064953213515841883937549876757553011177580859808984767196993881238107009037884675004715765242997534015537638203503311752442389906090017464679457137121355798308771473352764472412985462285692431228718172958949135367250046674419872729290501538460327549997535373547628755226002055465091267225393417980888037261532272716284242835679871733284981255817999115915414530515982355590814824679563376544333721124504713409146762343264257030026377154580204657780924608876902880986392232514115021156240830964659469813276)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [121900248380509004822,1392042666323261786517434337902868332231011656713554779035839366466213148684682187143387698299302094643033322889094966305508819051557,46710268966,1038482426519775446148144,297762730957926503398663511738679305265,244597423575720690355786573903256003635,1798197322808,1845984666723,1845986108517,1857798710374,140938355818,42269611266746657269405941041079404,271180036934751020713509114522490381423,30506536735829361033118341839627381,36843219267795362675362925625846765180789893,30506011840789485154589468643828872,64987088914678026340640730752137,3070233959825051595828614079626,8451637450077511537241465998,4833217762395335503453115131026,25151445798269497118827035401331860,128386078372599276696,124314375698778891452,147385459901,120541914302,4338039321449963725856814867647,4337971620718603565688125334720,123918058931033351362,297767842154853557047076794422966363332,303467979844908465599128777,69235813991036703948121926902986,38682441475266792854423040459743572257481932,36347989608005851935649620457170125,2931588308253025844315112645839,27585869709377320450984302746445010,30506536735829361033118351235917011,34400759437766595860423767918650581,244597424051106592026448963721682658518,297762730957922875883280830919040050391,24015403004543931401038843736171736,297767842154857184562459473043582362842,1208811252490964544870084550594089490261218,2614616411533125878225601504483,4516285764802221305012859184356,3307908780684086572792720860390,5070913132336882697309109888232,3723869935610413541557664490729,3367337155829698736967937303786,4674761435005335321266385855723,3723878398533908756920509670638,4516285765982939033117445465327,4516285765982939033117443499248,4516266421989107470946063885553,4516285765982812925730270487794,4635142516864261006841076131059,3723878398533872701730916672756,4338039321449963725853593117941,2852291226636452418628463633654,27585315112239720600590357585601783,1810548303098,1834173506811,1869611312380,1881960850685,1894310388990,45435113311025921607346067968173311,4736716620114328340358944851130610754816,42513000181990477314493308056511745,38803245693227757678421519636638503999546626,2918428407213271075427887035313955492242691,350936555694264008684753275828303766788,44218069622222537542325996582741254,139865728266,139865793803,346276550036751212157670131024632620301,2836760639152245844196677129530331121493263,42269433000960491897992718200415505,42269690494910352269497032258495763,42269789607494636109080268566766869,138791331094,138790020375,138790282520,138791593241,138791986458,138792117531,41944914447302065171209562179839261,343623854507069263137482427995545347359,343625801717446971383782336996761871649,43893095480028267547037878207063331,43893333193531506056603218662597925,142548968742,356910374003030539140900587506875376936,43567685481380364176538565123384618,44542568424457712653901311507506476,148458939693,148460840238,44867027501375695995801217406477616,44867086978116139380684467528082738,148998497587,140937307444,140940977461,42594209048568778996280188279072055,142012097848,142014457145,4482841781572202090898263411151803000122,125503519517135873340,125539552712201348414,126296249811261007168,126332283006326482241,69235813992955435547764557423940,558093268712135992523297119877670214,8615846824533484254498006343,123125280256248849737,20317609429279804616348885200364273627894977852724061516,36843219267795729181776880734129774940726608,554523564621892117937061686239765842,554523564621893003380777224298440020,124710789224084612439,125539504332078916953,4586521565243464228630873813984763258204,125503519518209746269,125539552713275221342,4601143073207005451210001295472451396961,4586521565253371375722615702271308932452,127125013299914679654,127989761602974459239,8533633080181671171888522601,119053577583770805611,119089610778836280685,66314175143901789397270967461232,120711007801370223987,120674974607915558261,4451598676104722037035680516110096115064,8100778310805555430850569595,4453598765664926688139461968050586985853,4480842665706300445919923415261466699135,298786750894781312776087301023970678516867605891,3049092192575986951805936803254530429003141,2967424424514961720574726897470906058253704,34401264526975211570229864595400074,34401264526975211570229864594417036,281815159004980933183323050757121484174,34401264526975211516177872167642512,34401264523347696187571036261459345,34400789154372610601545474997757331,297767842154864438560189097180766676372,22554891218279445370613413905016214,3149471794041146863020470642071,3149471794041146863022618125720,26773998937976215624573411356124569,26773998937976510772478590708950426,21905774882800077508576728058013084,34401254644007079032566122948044191,3049100169323353699370675084865398802064801,348271771372936963457483504523099317667,362234994638955640049776236956856427942,2967432401262328468139465179081774431315369,343620122504025238450773837215376680367,356911753345538916631358250414921557426,3010985219048204716938492022647257755362741,348937034487164901942389065456498058680,1050912258384876745963869375187956325688762,1051739150345100409546173,7991961705168306560635381182,34400878286055439148925267734701503,528804409456555926211287964400592321,15239491496530299519360579201758857465803141894900738365862958890669915206218693060043,69691375927705657841269740217806,8207183557138646914501289423,4391781955832163595749869744951503463891,1807661689774316348168214275873845123884502,1051738321682768973374942,69451851455214804730135746553313,8615833542823685997053453803,568949567110239497726448377653208557,8615847119681389467405231600,244597423605440923148112684264401118706,308643179329031394618292318006298218475689190899,1051739150345117590463989,8534839054684247048303486457,536331471165347983835383557687191035,104664517549140846507665607831056818354871584518591917190358526,34482057423933892470326353610352127]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 401709200665631505175728831630784178708506684672429048191031922449761135967491598922341801570159157945345552017696527983820960966591363821804005011302411679885161633539038841728136263732489421024399928441800595384244295716571295457974147423302329303844074215403096009524695114847948900343728594764334272718777473068423048775275345455617069399768960543871735603226128554068044301231907809807938431721684774043590481063635678354540823568952783540061280945405357188742478637165584034400788129253355978425677892379016328972549887506179592419353892939673089379608705351649912960150390051617021066423720171844900703447934938128070249682717545731552157755989720861415653833188785553280629202758806397605886440472160339418068602243777872477859982068010639852998293606859693178984031980418180402755803164479485163218172056825825449811029640418949457295759833564829022088417577250298005124586653288010397405462584158929415338786456733888786495464734710912762557657044410284717291640390250694115527867720792643896269045635933072354949909860366456417503482519074879904722842406371683399267286299188817733329439868787572741694057155380378563362574011552905385268710651346792434602076548213577787476550276932627803302864640878798351347891771772476641308583298159720170069940508043293504634436030268122783909536616884736003340073774880556174224420184622113908619674568358678714977201863974628986475518656248216450204905656046776021230256057739334039369276101868782258272453106617348283173694445264735951649693611538886790705812574148052453558021065236589564666006518514268463940214028152108922186333984467784347617555086794433908639881303718003858637602186385420547734375277530191508478259119041612685072417286233040428363116884161524233724305610477866524763671355463974493086202453515441127255185942219348228231222899652130320188936283277701200426982140840452261075761806259842996119524845182151138451731730880353484815008915860967096388087182966269975134442985827658762658642700922679127613841445452903759270919774564220107727241794446986693588379436826857717153007687081887966097392936712723986353091193825618748789402007039350232772811963906279199210119240339270544340657096778899385847654510220803803434703899884697498517075659639772531403233092274558050808151718131059251277399468230438245722327503686612827840719707395240080159011142435950430789965757525640784652210940560785738745049135740084547601476549271347401360070952658996187636765233501869958732166854514298033717749299607727735181289262271593832924114079982206388132118788748194317852022457059061048891099446738778097128952023981779177518550994373374273881641165851387422708135778297611844785451251254409000678018193949589904710838660273577195928658018344103976825826585618174572973837282812354751559409450248598186578658002016462804008848351210028505359542436457281149886287782707046201888198862655797665100619115828793340034655388965046015505719167994288048042251878849450598061378738439232393356406569628592249786367664770793555420702199246022382463285742646490346667143182619012952349376825281444582234497212821416917038359971812863672167656417524360674525961228034996461606586136105920930500059523374698610792880806928992520089326575768585588281008718158694322886289803659105538086375038654627286641070715646145091739761794236965549203838222890197545870320979449053444455589310942444757185547805932369215557175340490954735802793874715130501973907096016577434189787587485982561745199330869056924261740817991076524689043395992450578388883729054232109660192365290855898840938882000664493357336213448856283228393399322079254318883559038543328404067710511035034129503361632024717722361)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [72352404875991699720210804913829025882222205543937,985574056089770304439594369315493324269063,4391782442619897603703216143368710104584,1048517509072986083403276,559878120758468183801602772959045138,298786750894781799593531869921193022049281189395,559878120776602071095822210579637780,8425041082045989695397930517,565394975812547989158280073147688472,8424816769656296485252343321,8478009210553350222332929564,1041729107541934894622239,4736716620163874957330856627724289189409,38803245693227757678421519348375142499001890,297767842154853557047076814216054711851,38803245692984348953718776250015560152557103,4736724327756878534389210805982197098035,234621398390818278833750337961083676213,244597423595527730689204753122289231417,850799781170250514038094627032127917639120005792132854401387243071,297762730888598233683335595109912684096,2836760638908837119493196089317221006222915,77833928138352648089725849784424674094278505145926,24665990914442893041162545829457291687306372679,111085747517962432178375463102555456231118549840726582411830856,300704261041003239255646219454236814948515817035,64551319513739737081937863485004,536106195756114299248672129610262102,38313239084455918447399136768179058344863321,128285187791122649653792648338102822491,233962301564917945434038917296321767006,281811021314186371730580589602096260708,4199311454657918706149969077862,359572968685790736892893469039371953768,2967429076082324603288062675563905038329449,35536663516926800410136914683995755,34400957517845468795921689612592757,2314082280026759870725047651201911092258424,4516256749549478838175248721538,34400957528725801172453352184948355,8615833542823565050775152261,281812644075321763204773898692937885322,646592081830620745672399137192118480239391419050763924,6101535240999477123354075722644039354787181838289545839909660454893032099817141,2836658285512980501242336083551006860060352,24015403003335005581428613681817282,173086936721102477088211796243438059633017740728018968028871,173086936721102477088211796243438059633017740785194110461643,281815159094112616011870430549858428624,271177359656683338692977124710313371384,13560244974684843428190358614485260698858672764759021037332,34400957516636542976307060436870934,244597423605431246871092857040033720092,48615614181659172022633423147729233161625283216920149221189410,36961719940942537676195388372331602817165094,2967430406040942752696154964602677319804720,577745123977866449919271924361997419575657558409226035,93181925448411100613831180164102135845070233348015,89890959818077196777534282937009072379996227512241,4480842665567651161519960793686439208882,362234426592839871549865009257445631972,4685670065001446817602034379913704358314418651584912409323966961805930279709878243712287671615988581272494352921778375250420017125,8615837084598515163938793446,4516285765982884989921915054056,554506273035526762797588609878534122,367550121552175152984178522314863159276,36997412994933269703086823033677805,4762839094574145278049285136193348685635615188842108217899344897631820774001721500615257571924923684201338941549014635209684002802,559878120757253355600389289494292471,306805534832075578707385449288218823109794179071]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 176417665277451424804992093492543754631381569574499952173843772315315460949909339642544854194424096788502408652136666791405223392486577606858399880263705082480108172690914913638251332399545580670772133339204022369230216387955006611951975299708173029302614732707897631997356085499546788710014309702261949913035627719600645394306555361447682951282580386976735241772775211189251532552207478349469971345983916680033230247275678442364946224460943954177980366739199432392363493482014390429428188777119421960932027994983565059348599414752725680240742259682255818944719224060189515679780400189146828468373431425829760447739603336659505094276283559845591913161795254514158005207779256784583993330822713339258595789853380284407205479291003140306024793809092916191958387870499376503065555938259363216727751260094595316352796813219561122167584539169773576046821847383951619389415794899141103784725321661340099377836395014547152258564709588177318083696366721190850458114048509730016593577549280087248642430934572639728490646398286574387501263970101314064013070748847085971892903347364327398372163617188832477337181782094302480880944781503904668843262336992258688759884252386375339128139855352404367366145000704050792878780225602127320077141075114338222450867692058195757660232857328789019329595813611776992096298681708039829002440100039773608498179871249308833327322249607318912904112110254741917536287825572422418388087720650163395691408287001238400023005487279964497303648354596942518046179535444424688714348329297157173270522545303804183029075680535257935834318418126189636343772016464308106529569386004560467664287114546834807750408877174346563474805796933580876326357736318400378747381423041170742722326113173843037608719031598825761251455349567897120212547517258613388368283615627082921364099746385123252316792699807219926805934768093598065660670257752227881995072851007275079637784364309742551984461121180700011688120609023307883008566075993643920989834703226887142344520684708312724084431683544645748573033501006519293893318492740804640841612408366105740353919305742342834670790040362193313119538750254853399743325767180369780701088740088867670111589812072010048268441619206152558414697191655886201359252034964600598082126632453668475201182808598487351625379681753883015097335629515894694191086435204314284380881564336786710940951804721955801650549370312775818432423103681150427764732731272540050038889486253495083783940136280008350079438118228576833945911285811919711293215369007674344693237445980167008768294077007855849934998218770029343416741255569619005477789054058317256551196992982067352268083255822791083852215421820654135839803247913387837654182502922125774743323054898914769305293881978648418492873534317502780330387343370329037143746562950782646956280478698642758950122912923241795960708912231842569292583292951133486841027507338355965807998496044478883195557720900309156890812252771437985290658146226818071085226766473621196550151866026695662769218551687609226788935508458712888092213052361533053532494647443002481580533656124598878188553481557365846779952150106420226369864805588057155435443435348742646264741061717987562431261123495449373641103233826882232784564539143885566809350)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [4601143073355558255924246935057416071197,37212167762996407835445112244949167908136995,29858083936209868984800147666282534,2003742097826675095728249471397275492591656,249909548930010603202969160271988959274,244597423595537402833829644264231381036,317876188793358558665590423113121884988660688945,2931567749430542671314674821173,2439314162932590058354257566241443509446710,162052959838264197606868201504797179191132640232088420591672,8424813521786187682050582585,3049098840014228273622048099690179145345082,2415508027308756684818763802231373031927899413653563,4823762012657854588928693650981648731154788506064489388925926810325497206973907919100201139196793053899542990277281083767132366908,4762839094574145278049285136193348552124202730482501231756653577353009777156972916691254602718368835965835832988016283326286506045,307796251955655624610592909365736883765180737598,37572784662474458889622217725735091779250242,244597423605431251003613889513977849924,34401264547526950503678560564979781,776760111149190651515670528511436191537661114507012568554138249287,571981209106621925976810833837260130861669199391111193767363380809064323096647045237774977640090936508854676292273140387653704,575617016934968293271046368031440371580725425147414740473428949183073554948446757639813518297509370575516427958410768858327113,29858083932584272730123701480499274,2521466940747445184898128752362395045237568123545688,38803182552382612203259091685887377311934553,4199325962653197797241613723738,36347989610424589054654002088650843,4199335635830786269336103495772,36348613544293647046421249882335325,34400957528725801154438953674451038,30506536734620435123429530490546271,244597423605440923148112684264132618336,244597423595527730689204753122020730977,9501211930951250987515362374830701215941929058,78929697489089446493202874525394299325316730726500,362233209648263652449639572424784390245,126764632968600561767,69017936546041208619382311561320,362234994638950804198923845641690589290,26773998929514030035176186486007916,2858492186519260925880787717427088135923824,3010985219048204716938787332682023693625457,2923821084786264716932543426334345320835189,1339479681550923615211037370300354762123385,528804409456555926625603736955889786,233962301564949377948124805230182115452,11355677373493124332100017926587062201871740279256940842817652893823,323717199973948227302137829915133630325571203779517845420300485240523591646341743772650576589075398727353218275000505937118087526297479298,39143768241303996703086943908499962906260869958735509276338246413533347391163102778813717540054243176344030820394711584666823707175048,4823762012657864439881511591039719801790829547632373881566489759512091002437082663977880326923537052800207737677468612437909547149,4823762012657854588928693650981648731154788506064489388925926810325498010541033708453581826626185283390763262711371321782084675730,12848960475441717924639210811975569468245895325683843967123,38645640123739208926596236335020738122740986200012290669477662283612237791836120704801659883288435257746826259436146881075796213082267,323717205519965445938899423645062207880640535033752396403993913194250947131172603197635386797506627013441026567808237774102525501973309597,39516259085523539924378431489050935307544408802080529134358805529745466108233101506837028932885917384635853752416047677451600102795423,319628721051660031845199102657689329251141610397751526346589734041951771008846272294266536645970493827011895886629239758564178213430470816,2568159390242981373401249270688964178328989750711265813395785409772007238178223719440577216917604480591983581490479020403953859042050494802083,313898260708782545712212296736509606110430079147,69691375927707477293315879184560,169927331318535662058610930515632577991779709591266640880780006944886970167888259401826173667686951575062858840865968542286194868,8609073220688910203893560485921865504603777205,4824311515542883540041905410738676738239706972939849529824911831866147113398248213686660456975615673383595546085044753560827439286,2652179993442390039420953162214720216428067888289758183825169629476142224744032205816215228981373785326557611985565367101401074391248147687610,323717188875822737962452339915725414498005199887808682267636825003435500062917441324064228834278074096499146532380016714367971554695948478,57094629551820310053200108944748426260308170997176271025875915585850812611,39516258407693144792503858388841666405620027441680297074081192430186476411343033497239658013783344727728578419410430070837515275839696,160052627692282950209184816284043284056771893405910,21724336715918008493744698042469432423710337968223643015078204341383980845293813242276484036483897651164488838999858139617303146612059695449483486,3609974257230173848827029964329683891127072949500935670244523891029067489423048286969733810256905297058717175430696500277246983288902853675734175158479742205377022646619416591182066,2967430405716394486055687212578685037160692,24309140885626566414948165253199162035877816565,281815159173340778526134768151724009855,39516258407693144792503858590687466398472639734763801295018101967259906518275519876822233284369628894352929846111213694003658679757213,1170708931991789931374772894963832277117344,39516258407693144792503858388841666405620027441680297074081192430186473119529885874339039918974122695069866200483418929093639590226422,8469995876445333386446078820900771902846168057401110368322210391904378982056091368247208140395388895583696181246175743]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 248061536066496432541864240917945852644580627122011490205213551160103109515579420926847328654603324357740937363051841035114795108338919710222311525248257827135630198767782771838071749824730675253569961683422636394184107659289743703179213278347122045955647620082370312764579729033213923989950040093768162493005267047306667396577910085296839542887184814747809667139411631205157730681907220216479501324160678927447006166477150040693443610444883464476101825878736483858131691832581826583750294272452919952058363459115758591054288902661798764131038167558083571057388224525010523564309606439792655521825182584690186904227167260600565713050721924243649480411501089982007935588232558863730620175448198028896325998293541396726764979373213853775517318574579014393198190133320712379174451553608131161044160305956275855047886596671991927413482499802155992946665591941837150968778290124434835476632205047324521844742243164659005260597752552735183513990358851942353906323543544211520378169938335118729397569839513761409106782550503306259798916494649556432483408369268225170737631362855880501759922248972089378570625349883291800335595390685312491252580776814037426137210598554238143412349283117439644603022175843123168024036396916852496234579460855193734599445006551765282521467541062363114481725218597466479232887467417127537570220111229251935886766780446756503030499214356709028016215959774114092997992442239826699331485518413627193046903236379952351542177270841807289787989509052429999799440656351103850383064511333941136914819302468165952927299577231597303603492689206966317459519874796060455234591203914730341489453901991908074502387685717648903979432563328232912669070777111949802962230274627185483725256801230873972908210020821741307675522052838459991315498311524441253083071021937590483738329985006625777057449107043406113947538984848516266643146999721505126159091876096878040951037043859436198455470615185483564469462450868988129588508593886207677721679779948701166879835914508249680529291278837100536588148693549704550827065022034833083343579466124451419360210472452265708183254046499387415944245552378298342504905264511438219420925904997187605678573870117506778347198865108308276335321224411097478136079757735470314185362045359852341182170523088575076240603896715546291288237593855791279420390089284215318932789934619978196370290932236863939464671200007136133331661489784457483090879077556198778119055625161473636609943151102224535446028276999746911760601537309549412618738462694591367278595942357691800663764217552229533331330923754331671027160597325454636425607341732937019104939512931736551966998401816791030834290910225807041893374904455324969683864953292222141791639236347649710067444194259127390974632092620719003722126078007865948425625085373236273519947984306184670015195855223701528941658482193633685459892553331787865725482763346715006140543340564172665687368416928463564634096888295598504700892353863560436734978018583856507847082531539877892707953200285457758838495270630429165266078977069244112658978544869289424959704839098175676833726816806442599609005881641540718089150902990930023880224260055670886658536742847464)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2967432401262328468137103725624361966479962,4823762012657854588928693650981648731154788506064489388925926810325497206973863021769902333859145836701481946062917253519412144736,8207183557138646914501290602,2472506591164683164654126553410762443638145026206315,38640094784350977387487460132701421761944702081029710097146039888368400195356247696796260732875604074234879597859973713023049415109228,3010979238090566973903397581733790868417133,8262797686615782008771684974,4716808445355342687607065369464410639078871255598332401895424912440460545198217599613218394907213044266168527639449781329610254959,13560244974684843428183712231067899646734812616684136934001,48615614181659171978015593214880724070325289702023460867385970,36961719940293262851749994996157522427095667,37212286064125713933346910029256391810722420,2497266305541217140544584393114009225357581239822965,169927331318535662058610930515632577991779709591266640880780006944885162264499773956289540957869414589903024768025893031051897462,39516258407693144792503858388841666405620027441680297074081192871925228880679183693108193185337574208666051579576159404681536360000218,196734181878692968323995854476166867675,346284257679301406187936085876218964834,4823762012657854588928693650981648731154788506064489388925926810325497206973833089485351342132970160994135246920581394132596009828,38268557045338788196303952632026248545684219512929350676073195624566040940110293863308904162457649370769829175591145634397966877961070,2003742097826665192208820650085011256945520,2568159435720309695792400340663338584269256419508046106181295136548908069930972033480302226553381857805788173129418545457598713814193241434994,4671454717448582543494134842776641668174343202261883627450341262764409294447054351148119217823405404300579466351606804234736085875,4671454717478858060005289450741376575611291051519361772112285150347894064391541657614293387026950841134176663407111597016788085620,38803199170247925010986973952662101699308411,762068185670483504466610386711744789556507252553877690095168840726148393856,39516260439448906974963308550422632797929752811737353076659413231720086319722948432573979640232549231209065024881309832591856602557314,6058998177059072523669917802225708641892310419715014572902036473849141331602314,16414655265396122443637822035443348663552093067,38803245693227757678422256947869334532696973,36348613544293942338454814940212110,23417018484317302098922030930371318319526554511,4823762012657854588928693664422304902205783602335322934928543009692054071233431994309862690173460247154890149082815201805496069008,39516260439366164006807562142573486158659498370653319845206742624692718856882586638905331675329910549835938548071579618458886104787857,8589247504806682855256206226,39394261618982224070556981264948639624593205570763993205051304428157982850688928019731269536386805797189112822499935061569469824478099,69691377136633296910143003405204,6344161390467802516865752403648247363190613603539907127363564177483333430020345448991905398908678565453654686970345413267121914719342071390488603541,39516259762444851965592996815812210733101953586366924489782774077212352495891056412922513550336159059567486864138178504834967201229719,570911791224741243513593725497486233,8262794439988825035890600858,1392042666984348039446539388155288734715543128219717328970768743722792149707873391447557877835381281656380283455866771408484751747997,1392044698161444143584140742784062078908659380971656322095350479487138109726401479218580140230763704260796912259164720413972466084779,11196297258387998780161905753198096955075472317,169927331318535662058610930515632577991779709591266640880780006944885162264430931383164706106810348219542756972668019984547556292,36649317944220249349569537296933796024600817042027134757244279876571009331737023895320946373359965107407268834754505617362027693583333,36649317944220249349569537296933796024600817042027134757244279876571009331737023895320946373359963777854754496180205986771811392662516,28024865509598677467357025316311659267786223738617010296338572364798642297160488665675598572543]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 891405170265959004256210594257188495849034275220369671418986478747971399938900681244894510811472461958592253922697303556100451468932027873606742181457014499847108126927466250908022916172541581178511858328388456918897034007028007231005123591568077796878955481481039515248225042282652843899694035783155364117892782651702165163057320781598148828125833574925198801842425201805977491645707723907092598563196459655245467593644511729750384599840875645109629737876207635477898897395743389513801672925809314360269532821986827950629652374554816392340577305737518629422747492812394853304053476323943971159404310163931761740843409718480451950345081846160344185288695642019606674964609762905855276422027195166628793302872786333145277892247067776596403476887219454719490780493235714432831150372654390319457363845554880599212421348949599587457138601549909444724512892364684265732924145221803144010906149392123257582492545558539282889819315871939722796412979817173286202933560967396838782917321945873615820616320848681076651910678080563396304949514661292850905005486249412604246081567359380860673022826564277639506433940275292608625115645929463427730491885622115977866916083043485190276804899980731509218680539869443916631736113915791595345811376376884234211827732130622440944992216339322306725763604731887004766770705237507174964490590946092916746446915760212693673622231212836003541924338417241421373428695142821389919924221187573666133585102865899408617549577538741971371049336811699510255052291683612173971635416595051304347285868261414186872400243432164040174161067225780025439472551608969441825650044912953084514370000837273494621544821489220170438099870310286105271034364831448498425950450601610418970118065309669006348731780349498374148085435756094211864695063756613228375434413928356602932686023432947035434089504792276032280956540568204268334723387006355470445362460050494215799896189224823252577470970045538289896258797090122164712086947527131881813094752937329873981614433417918575909715862029178250842297447711329847485478736781965195326944097743167032906765859885584734392451255869765063801396370514000328880185395532343975205441216081356440328084254879990503155881550993506825379016405073683641637510574382506557796475890477793044014747344690035574296370414893333580646867945564078049586838293944375330702752486062979239253882870823030647863493564488990114374385963972222891572934923253401963878246932555552656594694847039550394213437297108529913595933818475472894397949310252056876504070819982702811759834238695964283956231826703935883000437551154683448581003512999036645207155839395351265281062189437307420229346802455778287939876383124289393423822256352574271275294800556506514887107496463773555923473112393620479318939273584314878005973818086952712028504932646962226006277913155012234074848147570281408754905414118111843270019130280893838883416198623263192084402689568156183677006569898426459412263463414335421919503920626241358319843173683097100446376661)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [281815159173340778526170805745641303092,372869223916701303866141891129782578230,19982861622743777738224992282155772763061627979,300704163041675408019046110941440890557199134036,4722653366777495269352516043917138963800,285803329829580036330057194135986023771,38313239084455918447399136768179058344373596,2568159390231886632518439507132483518650172627584590741847276271762732134934852239522085081812227690754708042526301983540138292867570663009638,11403613522520160555147126955308704450509095982797070372298162260908865031728851144370992294430425971834090857273230828049903246685351274,2568159390231881893821167549423336385990583772508811947279685004222108823701804924576128796870565929244532583826502073016573583175995447422315,2447294617098357572639134100013986646539153315048815,4671454717448591162682990304068969354214365108677403488643306677080867908136236529899756732838226651171322722426903230684608966000,1860289492745812516055065121201045443457115265719866699217042025359443205956939125,11403613522520160555147126955308704450509095982797070372335217540704159624576414838423350278012816880687671914839295305439049147580788088,35992595756868471630725904132329974140087674,4717485366667383902172392130739836196623655541993687825863972392806823344631832067876880021368520849703012295113403480759748111744,316585083893671599526676368056489886701494158950500685164361008522836209740494183954161569118176865346960316163905805630184101198071704963,4671454717448582543494134842776641668174343202261883627450341262764409294447054351148119217823405404300579466351606804234736086415,11403613522520160555147126955308704450509095982797070372298162262013198370397475177413881568527218881753821652412477448756862728917855634,6269202833337273482883342686900600217480475877969714669264787363177627766869697151827328522934017247124439120093774860707628786573036700866822909331,765283548991366391953533042834545924985409653072474935215473476349525390124620770460554905139738663563889365418436716098184263941397791912340884,93418401976485155267765264017888906858570514291073600490170102093447923599190289174916029252706221803071560012330704817330023439553104293269,765283548991366391953533042834545924985409653072474935215473476349516342652793451933723304647586203068578274717917448456224472693697875516960150,765283548991366391953533042834545924985409653072474935215473476349525389903710965823614070440257181417897407137636614721898025804070405948943767,93418401976485155267765264017888906858570514291073600489866545254936685166829670341962601378994708542383423474895358538639541005131070942616,765283548991366391953533042834545924985409653072474935212986738713608176777941015949976066498779897400929306494347009625054518624822787037048217,765283548991366391953533042834545924985409653072474935215473476349516342652793451933723500807015433902352144586336923695799975892305515018038682,765283548991366391953533042834545924985409653072474935215473476349516342652793451933723500848920339866358628798219898276416668491038618573450651,93418401976485155267765264017888906858570514291073600490170102093448475819777872421470901512270285236021307817858816398804013581921345973660,11403613522520160555147126955308704450509095982797070372335217540704159626222722913851440453312805849405515067994230362733002564942540189,765283548991366391953533042834545924985409653072474935212986738728429564199966970160790283168149135013006805500993537852972094997075244013956510,93418401976485155267765264017888906858570514291073600490170102093448254802133448812229802281350912669854372742684101997906784937760442658207,1392042666323261786516983270911707086243786130712533004434546734252063475122392334219185504194273671770668725974829164766925873589664,93418401976485155267765264017888906858570514291073600489866545242270489775797321662654682925951653159884658890073267679415828267498976947617,765283548991366391953533042834545924985409653072474935213981506640296030198087215620718110002081750862064447895926580746885633509227877575536034,11403613522520160555147126955308704450509095982797070372335217540704159626222722913785590304522769851781620632123372712747006830460382627,8151566181466953185988816292,11403613522520160555147126955308704450509095982797070372335217540704092232938073266470927805604929034264783529268582960009195674319039909,4809430484629446253830898845239551029362129755121640595297595102835724964631727608980789622659407242606391420311149452742040333734,20051239430799735635476896591461029083045659605619027367,547204605563700181110692641332112808,7991968493083681950412156329,7989550346296547512709918122,37897019306326588914510064853931816939030337225836861714452106103161126981287026420199952538953118744482494945779150910082182319025579,38141014239409220622153115700601650469862189079660963902720337981800943355576891709112134043066940464721718596298078919537252639026604,6269202833337273482883342686900600217480475877969714669281084646302680070863538157475745701485523939345550041843095431180954559403401578453598842285,24665990914441919475595630612341086096374738350,169927083291413792299436434437464243926243424159244751517447266890240683864289498282958957094292712392140902086544986091118767535,25122755451133814900920021185584944110155804691551505216848881915522333020522956533631618978339418967196601169817873761388207402129665457,25440764037155768229729285623146649825860648557732159495930456604206846413020142853741080589847945589132470959983557889492218863599857075,8153984328254087623691054516,38141014239409220622154017540953435621821698640210131008138850243899724150407243326804134530854719533250887881131144416251315990146485,93418401976485155267765264017888906858570514291073600489866545241365422272504780954798390517471763604331890324895822498707717987753988828598,39022723879970034879373473764273466408332723002663633783978460164355623595442974186243912965968851093724062400231106982944387287330231,93418401976485155267765264017888906858570514291073600489866545241365422339922748574687168875974049572154572820539226086409564082654366772664,1392042666323261786516983270911707086243786130712533004432737482857713953719807754551734299966724712036328541439236134908812907883961,20051239430799790080655603941615183222982861883746135482,765283548991366391953533042834545924985409653072474935214976153113115603261542097019713710484370475570794328187758023698761646286148639024852411,536331471158091329864704599747833276,1685959578875397827955920490572077707967697151466314395624649902262797355107371249401501150165439364456171221783956567294330174459044291344969150,765283549309374982714514161503930206671885231861186548075181498991124299685844443554992178712219772313490704444524837771934625828775413598498240,7454838322521278418164168850984653613451651968527177467509707699760578,93418401976485155267765264017888906858570514291073600490170102093447923504822243495748570828899310642078769124737572948934241456200383311299,11403613522520160555147126955308704450509095982797070372298162261019346896459633992023276358983917883875132409498733605742704326707621316,2497274244606489872300572214563183314908438669143493,1392042666323261786516983270911707086243786130712533004432737482857730409568898995673518791627583446659974595850779807136016022744518,93418401976485155267765264017888906858570514291073600490170102093447923518308802865388723682704822104692420884317640255917751617722784001479,1392042666323261786516983270911707086243786130712533004434546734252063475122392358164428330223787083619841025198410158809724657708488,93418401976485155267765264017888906858570514291073600490170102093446819171483575072803486775126779964099090087833625880827224970870432837065,313496019315415848696098572648008242022726150828197112041903841767359470882790729450172508227556525165339077595104894769738304170215189962,2568159390231881893821167549423336385990583772508811947279685004222108823701804924576128796870565929244532583826502073016573583175995447422411,93418401976485155267765264017888906858570514291073600490170131738032903089120286044458811507797168166888408772700142447315431036316203199948,11403613522520160555147126955308704450509095982797070372335219350176450280659266608458069331301207097307902352201110257715823171225103822,93418401976485155267765264017888906858570514291073600490170102093447923518308802864898286197877126917222714271512507085448091590679475629519,313496019315415766064102473867300350733657118253143272044928369077457760073822783027289667183615773955800923572291898587177641219293556176,2967419107278430314271948121839390065536465,11403613522520160555147126955308704450509095982797070372335217540704092224709746544964123676462099199494364169359650710247711817343282643,38268557045338778105693572005977278739073630757761179615254476618909893531017109138696009712006428748720129897841951819077300550479321,38268557045338778105693572005977278739073630757761179615254476618909893531017697655897645299576948836450619685898914191734712316308959,1425772465854596630531102820667158056337578631655510377083985361303735636486546381803205462581933596090870867423225080008822404885184240123828950144232934,2593465007256957743322532807118765151858640150122501612866445359584278115015852709064318460092406348941076558078225982024033286713942906875373,38268557045338778105693572005977278739073630757761179615254476618909893531017722163853677740783925864078467941234061594539267861884403,313496019315415270241841741872965867430491183167579583408164672462109888252600805957678770645828087495209449988269135017015452003823889919]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 10542229035511836275243231497351364735208942423703436646391238768786227398706561125992314303194413914295517192668249369224472986492984515127322220721821498537468791665107487138213151754407185177443378421912036596394142762220490234385671905766375140945301831414906859348491713321845727188164156045167938180725891472663741957981135493887460314847298166756377748700980608571624163784925746022630331123930729415540739437789142570403299201280716753834295553004312614384216881827418498475443842308601961154637537871785107900262443730561983320247112391972850197320860842521694132791318117893040123287774823970536982201355987236584686512199816625334020893939172240889106430090209997599347553483574929536409003580098640770664958789599244198664262329056706469797691438212013974810583528693944983077840148161072623194613518361327223400932754475701872835398628028517114869404467651231759697665842857707788434779208212004353787069597613680929160217918279830672806738578489575389399397265829453403711724737239176981307677925707309863976505019493358700227842413463768881528001932794594927936245792237149880174390506912865774942433961269339248852612891951649453054192674671882264764998937371472895739845586956796138994058109359776353167499897452666591169042459720533018368303134032422667255436741175989585978652873824983773314967464435363663713363668207523098155125155850067382943138009018374532977950576047163094217928192747637264490039581136999655776678076702651521978694414379733359450557235471119657593162887084672347209719884170184764801607990065989191777838664714290015843160085412409541022196494698931243112739048476678083739670774069054698428285779899686512159605225903400079186464188955484279667103093675198803518891991715833391887774838170458707170357328117108100083925931413080456423390272820665241827279990886471088330592365162883513998375916900808428786522954919801664018412579040927154208952401722779755234340023017139102971474592508045923408581739983619718618215689861984858927589240833663822044550876969575312885098487934415861461429618092498603045119736060635743173414116114819194645929374878766374824798822578713654472013086369031733344985416281331214504920857567616662488532165712345872253665499572400840112854217218737107113157364103608126930648482406262841412980623242600995051033523304499321108547566422562525444694047718571992517482013803866202043373346418647434582741480634765480840170895968748221710393006017234036730206830201539036486878894872641790988822516192402315998198246358893955396629005453855934642007009696860192139081642101962949383609134394491738202418643562544484066265032314314747980047181287504011284081692173058904846672267779087430853470033069327348837212535257847304279276720783202936719960661066635972943141360236898007473166343021432804817879616038599468223496602795381776723735322214768305341808561126378849003852441985137679586849591622751095766689459571508024759807629764388606332727086975548736827855675401830464609292611604366151503034519539454578717892774782261155415950431788637040149777551530895533710951401261491113418740052508348917177007069051069738725049021282831443403388465775099369694263866691299426479860)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [4671454717448581311730172364010898283578324067109518996002743727894274112673007908225718978706305991632984721969479105716567518728,21245665339448997833298188755916924124025980109803533212601920385714399985940467091661465043892693266897760077844738422945267168985515434809863696,1397595452920182103019820185242551650775890529413570798637439155896674190163193713053824867693328391208547152940502791096774959410708,93418401976485155267765264017888906858570514291073600489866545250412231532211866916173337302525187191839680502869000554104930159587697471006,21455435135853857284085183361478639081317971583400593223566134783088769443831948610162629942951087343272250754846829181471642927303738147469372960,38272799312110423488034482592338364184573630456714708762119008230390581304689841284733792108190561343842563797428335596434940558945833,21245665339448997833298188755916924124025980109803533212601920385714406318541203140490008386653843176659777242346944236106588521162363141605142075,546034762331604668467948157996973867548404315584763155910440915594543895790621824914136301130332111578586721220290973574213187,553306377988297403056419226385334348986516767097370249322572052342562359494221249718213382445168979711910224552566230515560005,304842328739024134570701087602343925304860454475,281815078301197519606194828370069696077,1392042666323261786516983270911707086243786130712533004430928010499658004198910544117905331070968145690817334547486707886695227961142,4671455213351529961381954558104605074314665043895677301349112848610448625087780323035829043251035088210644606332892589908455174099,2568159390231881893821167562968978726704528970604263758477637164953185110156327115663053902637026587657816339225614751359110838342995281031150,2568159390231881893821167549423336385990583772508811947279684996809604977560896646966210664183311382657401872674220986973133603179611662954480,21038435037140437540674023996471616265466106804488828980966544378557276838630202884736941066149332222113182040745803299021565219075910943557922802,2967432401262328450003216431404924345888755,313497111754721962521583199448460576152788569299894877782366910082290700172978060389419082019613544229677118636110045247346278794549899256,776265842225902642810514851450980746728201263550672416743520357668038096970027518845992882385633291951991682139406260166294466105589076806916535126958865313664446463]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 41142295550791592723229633416659377694351305998394438523477107969744842980311287566993891225605256139287481070265396395286448085581800530642611851858854734355247391226307713348503088740679260149123244978014010614430575314825118720871932887238663292376141228251340518466907739669172687386800926235536712341366154642879405136221334057695423867239347088206571444411894393553120587637631119659721490238929623963282895847516968806311856586513255734126171760091766954945392535603416235044986736172154010125833019877411288558051166073104315196553417498413364148689021198908737082245782031826438964708149890472250184624869096696649510501663920825424883835237856289751376194040177754616900285898261423958183260598750613845226922689901460282324173255729962370620928224536633517755398500103506880649747083232832879369274362459946359205743956058624979346549040284152761001049077774896940886982851745768303021024291605068834344513941184860241915778439994435527147070394820124070195236506675635990489584876467638060559066363195166086031530239547677866980809229778660823107248191426303127765564578529940216972825959443556360486537219743056768168453141663072530386140291121108988959033835982787552251358420751183305884821602900024659369662255334633146291580387499534666952852993501151855711068700247349555786660050886484122807381157929847533753825271635783333476970597325480095679535644645180047329087507758625445854895374652032221302936501912918010753734130672289999046160132948811280622841254897284254107287313867040515897873905092791876574267825176925715794778078005295662301252183732489153112921223035916213228403938811837640116220961437023037238498546344447168861873811594536999699202344459290144654984719153334729862306156985692713397494380698759492519499422231037643901001215951175762908551831216184633041620067800913729573258550690575512135427527594656066189637476499179298688726371587425818463295388469711801035998331323074972715360425624636508793099847094822128008051145646347898828006816200841561394733281612510492606127077158290377537047801658011896391366297461210704960381810318331646156856107686583788175482742295297146277995260332769170915703405795983642190337293930880904987385923094027263199955745447450608261780526173497807380100619848428631107050558155362701020027709612327861501360083533598560221591324987929566807026728394394609541242198000985805512148677163155815912393574617783572163602208337403541944021741951303379160985393553911561896981765490491501821070023911617173467543504533072577073497860537079708423525384835815738112591445861306896224235196566289501410112349531320748707965913236015857816042726938730049035519650085672858729994691175229172297465607128936875737596276474578174826687540360768091177622089707789736987622123244610075091267576834365619789865848384590446678393449655585123863673506610031464501901875897081977003877366177508145914798445970261382052184208)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2532110859325733666113561904988650142047456266868781321010697884712229428653262530013307127286294476380087621679614898589]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 414 s16 12288 (Replay.Compact.unpack 414 12288 16533649905213679108195448540822363138840046341260049477061803935885770342151207186382335958554223563544113446029737973339939670789840233782941258863402717623552213465905830428669624747565109125756712291936551037889653871790915004219172190016040163984040080447794441976268197728056479859912086780154080820007272155297138210006910687705596816569837076004361382503421489808913566415118237545054148151753174604552840761920303762725144548416259400504108309458062960196559276084979471130025910432979420824613338930842842074234104829353895810829351055522625156792457884223204146484732037437532997121785725623434216756520223405010893111308453129194064291488839337803008430784399860431159699447769234511634152632723681157148437443165852147029468820477690514543986830720305109188012409975779751423480444293175316446340383834127596507426729507479662549716898104649747435882202141889431861016271286965654500584435415231476602812062445108486474598755055676208564129297718839958956651976246137129241536991196619441878707488347354261364347041051451348355156964737829100483659059317702217497626623264650115109135013197432845833302954076405740650472119219777343681319022811891536769401936252428783138468256082799652830354477610840915221859106603273783514483632076383931204035256476494975199528884030795527516150608737602862020491472568295902474089291649694354793272656584235235380257060161087609134823720053042057122210391610286083806824090797101640364862588703347862639033283285826712265281610586836245803242369755517359220156436404876571397147640097368520330799410905416768804959818765311333472405071936626367762615135882521998034215298443860463611562662081096662361928145409329767095958289955329280602677630097690430351309001084282396469813359464921340624603179207855282632986902433410888589209702327871132553912806800564648071597744615175145295224907374505530218682526988659928488768971264631447207447788760472985495872923359703795179950150259789956409825343277036195712797062311305997068898566140090260593443116124054871134410347765561923358583207969818478560795989263966828338944741057524168233894926412921001581719391065663736255771753615761278762059860615704154165623538833497559757462919186870563643172128198545880640499252834472996698076626657308034159299316369225402712037635513563709622251327039498700320509655658382197940602235104817759531068806488846395857266725495989686699644448757826136096856274880480983072)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3620269878370480917692427983296544883111332112611729973389486224943645459048 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12701
  rw [show get s17 12701 = 3620269878370480917692427983296544883111332112611729973389486224943645459048 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3620269878370480917692427983296544883111332112611729973389486224943645459048)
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
    (b60 : f 60 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3620269878370480917692427983296544883111332112611729973389486224943645459048 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3620269878370480917692427983296544883111332112611729973389486224943645459048 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=30 ∨ z.val=45 ∨ z.val=53 ∨ z.val=58 ∨ z.val=64 ∨ z.val=66 ∨ z.val=99 ∨ z.val=103 ∨ z.val=121 ∨ z.val=123 ∨ z.val=131 ∨ z.val=135 ∨ z.val=144 ∨ z.val=153 ∨ z.val=155 ∨ z.val=156 ∨ z.val=159 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=224 ∨ z.val=227 ∨ z.val=240 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b15,b22,b26,b29,b32,b33,b49,b51,b60,b61,b65,b67,b72,b76,b77,b78,b79,b86,b90,b102,b112,b113,b120,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have b60 : plus l z d 60 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 60 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 59 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j17.mpr trivial)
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
