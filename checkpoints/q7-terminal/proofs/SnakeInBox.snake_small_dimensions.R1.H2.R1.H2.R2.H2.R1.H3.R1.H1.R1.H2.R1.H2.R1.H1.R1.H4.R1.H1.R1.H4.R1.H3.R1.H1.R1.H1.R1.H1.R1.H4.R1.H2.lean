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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 95111044505637) (leaf 4211067)) (.fork (leaf 49393565744) (leaf 39729766433)))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 66526426882121)) (.fork (leaf 4407807) (leaf 70926889590849))) (.fork (.fork (leaf 51157071) (leaf 85214231748627)) (.fork (leaf 16084282273381965851) (leaf 128108474212521))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (bothC h 15 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56007327) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (.fork (leaf 442166977231) (leaf 57842559)) (.fork (leaf 72022508068867) (leaf 55597677)))) (.fork (.fork (.fork (leaf 4342111) (leaf 53418339)) (.fork (leaf 397467017943) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 470490374939) (leaf 97318524526761)) (.fork (leaf 1129071441495734758279360872520) (leaf 69826572574799))))) :=
  ⟨⟨⟨(monoC true 18 8 (by decide)),⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 28 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(monoC true 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(monoC true 4 4 (by decide))⟩,⟨(incC false 9 18 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16404059292234702979) (.fork (leaf 139104396091565) (leaf 140200551768223))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1188499817268455153417691201632)) (.fork (leaf 54516201) (leaf 132505178595529)))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 49616787)) (.fork (leaf 72018749857795) (leaf 138005018271867))) (.fork (.fork (leaf 130303738617901) (leaf 65426780774423)) (.fork (leaf 125908377247941) (leaf 51004375112))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(monoC false 15 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (missingC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 41233498071043) (leaf 41206341687))) (.fork (.fork (leaf 434381398715) (leaf 4292977)) (.fork (leaf 112706183602189) (leaf 141303419363561)))) (.fork (.fork (.fork (leaf 105014166282395) (leaf 57236277)) (.fork (leaf 59930162339885) (leaf 56318661))) (.fork (.fork (leaf 689) (leaf 787387293610796814962434359326)) (.fork (leaf 124806583574659) (leaf 475457037097))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(monoC true 25 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4260183) (.fork (leaf 415991325449) (leaf 54225993848))) (.fork (.fork (leaf 135804115935383) (leaf 55794309)) (.fork (leaf 43219853397) (leaf 1183547452574598831010953281630)))) (.fork (.fork (.fork (leaf 440421933773) (leaf 138005018599635)) (.fork (leaf 472101184289) (leaf 38118957065))) (.fork (.fork (leaf 99509627953189) (leaf 4473219)) (.fork (leaf 34636831121435) (leaf 4538825))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),⟨(incC false 21 43 8 (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 8 (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 46732801187861))) (.fork (.fork (leaf 4399639) (leaf 125909316427875)) (.fork (leaf 54860307) (leaf 95119231787051)))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 1247920940039696207939779362936)) (.fork (leaf 58384713) (leaf 139105066770555))) (.fork (.fork (leaf 95115071037477) (leaf 4407763)) (.fork (leaf 124807926014083) (leaf 57731273482311))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 50198970428) (.fork (leaf 452503003883) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 467537224469) (leaf 70926621089857)) (.fork (leaf 85218258280467) (leaf 460020114175)))) (.fork (.fork (.fork (leaf 673) (leaf 54139323)) (.fork (leaf 44535523155985) (leaf 4424189))) (.fork (.fork (leaf 4538837) (leaf 69827243663423)) (.fork (leaf 53420589164) (leaf 455724622579))))) :=
  ⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 53 (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42817151055) (.fork (leaf 123710025097375) (leaf 53598585))) (.fork (.fork (leaf 48682785) (leaf 4506097)) (.fork (leaf 470893077275) (leaf 132503030833321)))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 99509627953203)) (.fork (leaf 136903762026649) (leaf 107213323526147))) (.fork (.fork (leaf 4292893) (leaf 102815008776219)) (.fork (leaf 4227393) (leaf 4563499))))) :=
  ⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(monoC true 5 4 (by decide))⟩⟩,⟨⟨(monoC false 10 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54696447) (.fork (leaf 132505178579145) (leaf 97318390046765))) (.fork (.fork (leaf 4374829) (leaf 1158785629363652716748094996564)) (.fork (leaf 51809779796) (leaf 4588005)))) (.fork (.fork (.fork (leaf 55450203) (leaf 42334217805837)) (.fork (leaf 435992208065) (leaf 114912723574861))) (.fork (.fork (leaf 122606218076303) (leaf 57285435)) (.fork (leaf 4407727) (leaf 851768032564776548909739212824))))) :=
  ⟨⟨⟨(monoC true 11 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62125695672337) (.fork (leaf 4325659) (leaf 56367819))) (.fork (.fork (leaf 106115691307167) (leaf 124801751244899)) (.fork (leaf 54352341) (leaf 62127843418129)))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 476933612333)) (.fork (leaf 140204578889951) (leaf 70927023808577))) (.fork (.fork (leaf 50976825) (leaf 15976165094388424707)) (.fork (leaf 43756789853) (leaf 139104664330421))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 22 9 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99513654485029) (.fork (leaf 4571523) (leaf 112707257344075))) (.fork (.fork (leaf 48453926946) (leaf 129207851573347)) (.fork (leaf 450892194535) (leaf 4374827)))) (.fork (.fork (.fork (leaf 49993665) (leaf 1049843277505555235159850156072)) (.fork (leaf 58384741) (leaf 4571561))) (.fork (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)) (.fork (leaf 49796268086) (leaf 55220799))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC false 17 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134702591025205) (.fork (leaf 40132468775) (leaf 138003407790235))) (.fork (.fork (leaf 52617515) (leaf 112706183635021)) (.fork (leaf 4407791) (leaf 57056031)))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 15940131898786537499)) (.fork (leaf 136905372803241) (leaf 18143082831881))) (.fork (.fork (leaf 136901614280873) (leaf 44964896879)) (.fork (leaf 44535523156041) (leaf 846815668756404478286534066198))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 20 false (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(monoC true 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440533) (.fork (leaf 69827243728991) (leaf 55614063))) (.fork (.fork (leaf 53565813) (leaf 4424177)) (.fork (leaf 57465681) (leaf 132503030849709)))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 123709622493337)) (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 69826438291535) (leaf 16480603444543774819)) (.fork (leaf 130307497500845) (leaf 56548065))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 7194383321030331514884) (.fork (leaf 792339658304644129070137147440) (leaf 4489697))) (.fork (.fork (leaf 54663675) (leaf 4276601)) (.fork (leaf 72022507954179) (leaf 1252872095844639916863203786938)))) (.fork (.fork (.fork (leaf 4243837) (leaf 412769706753)) (.fork (leaf 51407077454) (leaf 4473317))) (.fork (.fork (leaf 42334217707533) (leaf 623)) (.fork (leaf 53205321) (leaf 53330676293661))))) :=
  ⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(incC false 19 39 6 (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 105014032031895) (.fork (leaf 1064685864255900868649226977326) (leaf 141304224751841))) (.fork (.fork (leaf 123709622509781) (leaf 4210971)) (.fork (leaf 461496689413) (leaf 70927023349823)))) (.fork (.fork (.fork (leaf 4489679) (leaf 44535388905489)) (.fork (leaf 1242966761957119472988094644342) (leaf 100617059377319))) (.fork (.fork (leaf 58203051) (leaf 4334095)) (.fork (leaf 457201197817) (leaf 4522423))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 647) (leaf 55528894341157)) (.fork (leaf 827006209980988204657079271438) (leaf 136905641205941))) (.fork (.fork (leaf 57662313) (leaf 575)) (.fork (leaf 4530727) (leaf 52254933)))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 464852542219)) (.fork (leaf 99515801968661) (leaf 48051224604))) (.fork (.fork (leaf 127008828317795) (leaf 4292907)) (.fork (leaf 137997233119323) (leaf 1049843277800734667185862017064))))) :=
  ⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC false 29 10 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (missingC h 13 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384725) (.fork (leaf 4276565) (leaf 140204578660475))) (.fork (.fork (leaf 95115071037453) (leaf 688339998553290462583100424198)) (.fork (leaf 117111747322053) (leaf 50601672770)))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 1079557465668652625655670014100)) (.fork (leaf 53008689) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 57105189) (leaf 141304358969569)) (.fork (leaf 4407767) (leaf 68727060930605))))) :=
  ⟨⟨⟨(endC h 41 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (.fork (leaf 45636067449) (leaf 443643552467)) (.fork (leaf 1143928535577249675705230868558) (leaf 124805644050563)))) (.fork (.fork (.fork (leaf 58022805) (leaf 4235779)) (.fork (leaf 4489725) (leaf 53823291506))) (.fork (.fork (leaf 641) (leaf 128106594902153)) (.fork (leaf 123709890896077) (leaf 69827109511271))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 29 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 52232104501263) (.fork (leaf 4588017) (leaf 57613155))) (.fork (.fork (leaf 136904298930329) (leaf 4432411)) (.fork (leaf 4456905) (leaf 16228415060087103611)))) (.fork (.fork (.fork (leaf 464449839883) (leaf 4325697)) (.fork (leaf 129207986053219) (leaf 448207512287))) (.fork (.fork (leaf 137997098901619) (leaf 408071512821)) (.fork (leaf 72020360519683) (leaf 4588027))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 11 22 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(incC false 16 33 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70927023825015) (.fork (leaf 52212482138) (leaf 56630687948871))) (.fork (.fork (leaf 118208171548823) (leaf 631)) (.fork (leaf 437334549187) (leaf 68727597867061)))) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 4506031)) (.fork (leaf 4227417) (leaf 123709622509721))) (.fork (.fork (leaf 18143888236565) (leaf 69826572574823)) (.fork (leaf 16516663028424859803) (leaf 105015642808479))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124801482776611) (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 62127843385361)) (.fork (leaf 4473335) (leaf 58399683)))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 85214097530891)) (.fork (leaf 132506789388457) (leaf 655))) (.fork (.fork (leaf 53959077) (leaf 4211023)) (.fork (leaf 473577759523) (leaf 583))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 101716972740661) (.fork (leaf 52615425) (leaf 1223161534422098876556561989742))) (.fork (.fork (leaf 56908557) (leaf 133605897822307)) (.fork (leaf 55073325) (leaf 935920755438411884356153589818)))) (.fork (.fork (.fork (leaf 4497955) (leaf 4424105)) (.fork (leaf 58384761) (leaf 4555177))) (.fork (.fork (leaf 140204713140347) (leaf 101716973494325)) (.fork (leaf 593) (leaf 138003407855771))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),⟨(monoC false 31 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1223161534459014884902752075886) (.fork (leaf 4432411) (leaf 419078710031))) (.fork (.fork (leaf 85214231748619) (leaf 16079778123998781467)) (.fork (leaf 136905372803273) (leaf 101716973658265)))) (.fork (.fork (.fork (leaf 665) (leaf 473846227747)) (.fork (leaf 72022508199939) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4424149) (leaf 69827243729007)) (.fork (leaf 414380516099) (leaf 66527500755017))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC false 23 46 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [17, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨(incC false 20 40 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 52883652708) (.fork (leaf 455456154355) (leaf 35737953558581))) (.fork (.fork (leaf 437603017411) (leaf 68727329169461)) (.fork (leaf 57449295) (leaf 123709622493385)))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 132507057627309)) (.fork (leaf 56531679) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 4424161) (leaf 54532587)) (.fork (leaf 4227449) (leaf 72019286728707))))) :=
  ⟨⟨⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(monoC true 10 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004481663099) (.fork (leaf 4227373) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 56631493189671) (leaf 51138609226)) (.fork (leaf 4424165) (leaf 55401045)))) (.fork (.fork (.fork (leaf 615) (leaf 767577834835439090877182820374)) (.fork (leaf 434515632827) (leaf 35736342732817))) (.fork (.fork (leaf 114912724033613) (leaf 4309361)) (.fork (leaf 1064700371365736244199323451438) (leaf 68726792233005))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(carry (missingC h 36 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16516627844052246619) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (.fork (leaf 54303183) (leaf 4407759)) (.fork (leaf 99517413531813) (leaf 58186665)))) (.fork (.fork (.fork (leaf 4301323) (leaf 141304358985975)) (.fork (leaf 54494462076) (leaf 457066963705))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 645)) (.fork (leaf 53778831) (leaf 4506061))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 827006209981051255601953816590) (leaf 57645927))) (.fork (.fork (leaf 68725718556749) (leaf 569)) (.fork (leaf 99509627953173) (leaf 4497955)))) (.fork (.fork (.fork (leaf 4587977) (leaf 1015176725534081272640691126410)) (.fork (leaf 464718308107) (leaf 129208120270947))) (.fork (.fork (leaf 54876693) (leaf 4210987)) (.fork (leaf 137997233119347) (leaf 48934106603603))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 58384717) (leaf 140204578857083))) (.fork (.fork (leaf 124808194449539) (leaf 55253571)) (.fork (leaf 139103322218701) (leaf 52822711)))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 911196408632676376074215096368)) (.fork (leaf 57088803) (leaf 66526426865737))) (.fork (.fork (leaf 123710025179351) (leaf 67627146567723)) (.fork (leaf 16408510665058967587) (leaf 56171187))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(incC true 1 2 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel)),(monoC true 19 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138001394393243) (.fork (leaf 45501833335) (leaf 69823350956063))) (.fork (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166)) (.fork (leaf 49239909) (leaf 58006419)))) (.fork (.fork (.fork (leaf 107211175518211) (leaf 4440573)) (.fork (leaf 4587989) (leaf 69827243532351))) (.fork (.fork (leaf 43432789811215) (leaf 1084509830362490931464203714614)) (.fork (leaf 639) (leaf 140202833862815))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 8 16 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC false 13 2 (by decide)),(monoC true 29 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 48699171) (.fork (leaf 4530727) (leaf 136904298930377))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4325661)) (.fork (leaf 16480616639220310139) (leaf 120407194820635)))) (.fork (.fork (.fork (leaf 46843117578) (leaf 4260161)) (.fork (leaf 4588001) (leaf 448073278175))) (.fork (.fork (leaf 58384685) (leaf 4522491)) (.fork (leaf 51944013910) (leaf 436126442177))))) :=
  ⟨⟨⟨(monoC false 10 2 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(incC true 11 22 5 (by decide +kernel))⟩⟩,⟨⟨(endC h 21 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(incC true 3 7 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53330676293649) (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892))) (.fork (.fork (leaf 122608365592731) (leaf 4456879)) (.fork (leaf 123709622509769) (leaf 4342043)))) (.fork (.fork (.fork (leaf 16228362279233740827) (leaf 461765157637)) (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 114912858317001) (leaf 931005867666333555936184696888)) (.fork (leaf 58383297) (leaf 85214231765019))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 15971660945005240323) (leaf 136905372803301)) (.fork (leaf 55958169) (leaf 4210959))) (.fork (.fork (leaf 101717107974313) (leaf 653)) (.fork (leaf 4456927) (leaf 53942691)))) (.fork (.fork (.fork (leaf 134705544077493) (leaf 99513654485013)) (.fork (leaf 4596271) (leaf 52435179))) (.fork (.fork (leaf 4571547) (leaf 56892171)) (.fork (leaf 48588161060) (leaf 129207851311203))))) :=
  ⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(monoC false 30 10 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩,⟨(carry (missingC h 17 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55056939) (.fork (leaf 95111044505643) (leaf 137996964552795))) (.fork (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)) (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771)))) (.fork (.fork (.fork (leaf 95115071070253) (leaf 4325755)) (.fork (leaf 411158897403) (leaf 4596271))) (.fork (.fork (leaf 61029942616163) (leaf 4555235)) (.fork (leaf 452368769771) (leaf 599))))) :=
  ⟨⟨⟨(monoC true 13 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC false 18 36 5 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 4 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709890928845) (.fork (leaf 911196409186092209084383756336) (leaf 112707257376845))) (.fork (.fork (leaf 85218258313243) (leaf 67627280851043)) (.fork (leaf 15935627749403353115) (leaf 132506789159081)))) (.fork (.fork (.fork (leaf 56138415) (leaf 26939175854089)) (.fork (leaf 136901614280857) (leaf 671))) (.fork (.fork (leaf 69823350956087) (leaf 54122937)) (.fork (leaf 473980461859) (leaf 4440493))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩,⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473301) (.fork (leaf 414514750211) (leaf 455590388467))) (.fork (.fork (leaf 123710025162911) (leaf 53582199)) (.fork (leaf 4456945) (leaf 470758843163)))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 67626341195803)) (.fork (leaf 51894441) (leaf 4227357))) (.fork (.fork (leaf 16476099295160590435) (leaf 139104127393965)) (.fork (leaf 463241732871) (leaf 125909315919971))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),⟨(incC false 20 40 8 (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC false 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 21 42 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 46440415236) (.fork (leaf 792339655980340863884071403552) (leaf 4522465))) (.fork (.fork (leaf 4571535) (leaf 54680061)) (.fork (leaf 4301323) (leaf 58384669)))) (.fork (.fork (.fork (leaf 97318390243373) (leaf 4407803)) (.fork (leaf 4309293) (leaf 4268551))) (.fork (.fork (leaf 51541311568) (leaf 56630151028807)) (.fork (leaf 4506085) (leaf 55433817))))) :=
  ⟨⟨⟨(carry (missingC h 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 39 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 24740957888517) (.fork (leaf 41877512257) (leaf 4391281))) (.fork (.fork (leaf 48317141) (leaf 122606218076311)) (.fork (leaf 57269049) (leaf 1064700371882249584611865968782)))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 812149115899509319876720771140)) (.fork (leaf 123709622067353) (leaf 56351433))) (.fork (.fork (leaf 4211007) (leaf 113811198828687)) (.fork (leaf 54335955) (leaf 4506063))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel)),⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC false 8 17 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 49436541) (.fork (leaf 476799378221) (leaf 70927023808625))) (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 55827081)) (.fork (leaf 43488321625) (leaf 440690401997)))) (.fork (.fork (.fork (leaf 69826975162423) (leaf 400554402529)) (.fork (leaf 827006209390692394298373619726) (leaf 136905641074869))) (.fork (.fork (leaf 472369652513) (leaf 68725718491165)) (.fork (leaf 4538755) (leaf 132507191861423))))) :=
  ⟨⟨⟨(monoC false 14 3 (by decide)),⟨(incC true 30 61 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel)),(incC false 11 23 3 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 27 55 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4489627) (.fork (leaf 48185458718) (leaf 127008828055651))) (.fork (.fork (leaf 55024167) (leaf 4309291)) (.fork (leaf 4276563) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)) (.fork (leaf 125907840344261) (leaf 50735906884))) (.fork (.fork (leaf 117110136316053) (leaf 452771472107)) (.fork (leaf 14844413698051) (leaf 4227441))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),(carry (missingC h 33 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 467805692693) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349))) (.fork (.fork (leaf 15935667331822084195) (leaf 138001260044443)) (.fork (leaf 681) (leaf 124805778268291)))) (.fork (.fork (.fork (leaf 475322802985) (leaf 4522493)) (.fork (leaf 4235779) (leaf 55777923))) (.fork (.fork (leaf 43085619283) (leaf 53746059)) (.fork (leaf 54428711542787) (leaf 69827109511255))))) :=
  ⟨⟨⟨(incC true 24 49 9 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 29 59 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005152948451) (.fork (leaf 40133315338245) (leaf 136903761928345))) (.fork (.fork (leaf 4440451) (leaf 52074687)) (.fork (leaf 4473289) (leaf 16223910910703919227)))) (.fork (.fork (.fork (leaf 56711925) (leaf 47245819920)) (.fork (leaf 4358465) (leaf 133606032564323))) (.fork (.fork (leaf 137997098901611) (leaf 72022508003331)) (.fork (leaf 103915459813421) (leaf 1158778375661147563935220793428))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(monoC false 28 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70927023825007) (.fork (leaf 66528037642343) (leaf 42414448713))) (.fork (.fork (leaf 53401953) (leaf 130305886822477)) (.fork (leaf 66528306044981) (leaf 48502539)))) (.fork (.fork (.fork (leaf 62129856897103) (leaf 16512158879041675419)) (.fork (leaf 4571545) (leaf 56498907))) (.fork (.fork (leaf 4227345) (leaf 124802288148579)) (.fork (leaf 133) (leaf 1188499817268455153417690808416))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 4 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(monoC false 9 1 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 131405532487823) (.fork (leaf 54483429) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 4522487) (leaf 478410187567)) (.fork (leaf 37933755179011) (leaf 70926889590897)))) (.fork (.fork (.fork (leaf 4407751) (leaf 136904835899593)) (.fork (leaf 55990941) (leaf 106115288703145))) (.fork (.fork (leaf 44025258081) (leaf 35738221977645)) (.fork (leaf 442032743119) (leaf 49076049))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel)),⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 4 (by decide +kernel)),(monoC false 12 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4260175) (.fork (leaf 57826173) (leaf 134702322065461))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 451160662759)) (.fork (leaf 139105066262651) (leaf 4522489)))) (.fork (.fork (.fork (leaf 4456873) (leaf 58384765)) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051))) (.fork (.fork (leaf 136904298930389) (leaf 1129071441200555326253214793800)) (.fork (leaf 463107498759) (leaf 4342033))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel)),⟨(monoC true 28 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(incC true 21 42 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 734096635537178628) (.fork (leaf 792339658304644129070137147424) (leaf 4456929))) (.fork (.fork (leaf 4260217) (leaf 58384657)) (.fork (leaf 72020360470531) (leaf 138004481400955)))) (.fork (.fork (.fork (leaf 4243757) (leaf 4260119)) (.fork (leaf 886434585716887172541300916262) (leaf 4440549))) (.fork (.fork (leaf 55417431) (leaf 24740957921293)) (.fork (leaf 4555189) (leaf 41743278143))))) :=
  ⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (.fork (leaf 53188935) (leaf 4334095))) (.fork (.fork (leaf 87421577519247) (leaf 57252663)) (.fork (leaf 1064700371882249584611865968686) (leaf 851768033450251791294456725528)))) (.fork (.fork (.fork (leaf 141304224751857) (leaf 51517563)) (.fork (leaf 120406925860891) (leaf 16512123694669062235))) (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 56335047)) (.fork (leaf 124801751228515) (leaf 54319569))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),⟨(monoC true 3 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),(monoC false 25 9 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62127843418185) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117))) (.fork (.fork (leaf 476665144109) (leaf 141304358985967)) (.fork (leaf 122609976631495) (leaf 416125559561)))) (.fork (.fork (.fork (leaf 54628696190) (leaf 55810695)) (.fork (leaf 43354087511) (leaf 440556167885))) (.fork (.fork (leaf 29140078338053) (leaf 400420168417)) (.fork (leaf 139104933028021) (leaf 472235418401))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)) (by decide +kernel)),(incC false 21 43 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),(incC false 11 23 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 51132995575837) (leaf 38521659407)) (.fork (leaf 99513654517813) (leaf 4505987))) (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 4407707)) (.fork (leaf 133606166782051) (leaf 54893079)))) (.fork (.fork (.fork (leaf 4243755) (leaf 137997233119339)) (.fork (leaf 4211027) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 58384719) (leaf 140204578791547)) (.fork (leaf 688339999733882083300511727622) (leaf 124808731320451))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 38 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 65428391780451) (.fork (leaf 128108474425541) (leaf 452637237995))) (.fork (.fork (leaf 134702322327605) (leaf 432904823479)) (.fork (leaf 911196409186092210184164016176) (leaf 467671458581)))) (.fork (.fork (.fork (leaf 141304358969585) (leaf 136905775325399)) (.fork (leaf 51337317) (leaf 85218258280459))) (.fork (.fork (leaf 62129722662957) (leaf 16404006515675783203)) (.fork (leaf 460154348287) (leaf 138001528610971))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC false 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩,⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 679) (.fork (leaf 54155709) (leaf 727958915513773156287776047110))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 49256295)) (.fork (leaf 475188568873) (leaf 846815668756404478836625522758)))) (.fork (.fork (.fork (leaf 4465183) (leaf 945862961526514563876414799934)) (.fork (leaf 53689057392) (leaf 455858856691))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)) (.fork (leaf 66524816023605) (leaf 1138976170883411369896697168012))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 8 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 27, 3, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),(monoC false 13 3 (by decide))⟩,⟨(incC true 29 59 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555249) (.fork (leaf 123709622395033) (leaf 4407683))) (.fork (.fork (leaf 4342045) (leaf 4424137)) (.fork (leaf 16476112489837125755) (leaf 56695539)))) (.fork (.fork (.fork (leaf 127008962797667) (leaf 54712833)) (.fork (leaf 132506252353741) (leaf 137997233135739))) (.fork (.fork (leaf 72019286777859) (leaf 4555259)) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 52078248024) (.fork (leaf 42280214599) (leaf 4260151))) (.fork (.fork (leaf 53385567) (leaf 67627683438643)) (.fork (leaf 4489647) (leaf 141303956250849)))) (.fork (.fork (.fork (leaf 4374811) (leaf 16223858129850556443)) (.fork (leaf 138004750229731) (leaf 4522393))) (.fork (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952)) (.fork (leaf 985452865374135659451705769998) (leaf 123709085573325))))) :=
  ⟨⟨⟨(carry (missingC h 43 (by decide)) (by decide +kernel)),⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 4 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 931005867666333557035696324664) (.fork (leaf 4456951) (leaf 478275953455))) (.fork (.fork (leaf 7147429601283) (leaf 70927023743041)) (.fork (leaf 85214097530899) (leaf 132506789388489)))) (.fork (.fork (.fork (leaf 55974555) (leaf 4260111)) (.fork (leaf 43891023967) (leaf 441898509007))) (.fork (.fork (leaf 49059663) (leaf 62129856716879)) (.fork (leaf 57809787) (leaf 39058595863))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 18 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨⟨(monoC false 12 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 762606125262424593148619816980) (.fork (leaf 881482221023039860632889884708) (leaf 48722395174))) (.fork (.fork (leaf 133605898084451) (leaf 451026428647)) (.fork (leaf 409682322167) (leaf 4473337)))) (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)) (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699))) (.fork (.fork (leaf 4358523) (leaf 411293131515)) (.fork (leaf 124807791796355) (leaf 50064736314))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,⟨(incC false 17 34 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel)),(incC false 18 36 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55237185) (.fork (leaf 134702859460661) (leaf 52642485))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 112705378295821)) (.fork (leaf 57072417) (leaf 1163730740281207899548793618518)))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 56154801)) (.fork (leaf 44531361898505) (leaf 45099130993))) (.fork (.fork (leaf 57990033) (leaf 1257824460501553204927940493436)) (.fork (leaf 66528037642341) (leaf 53286355050))))) :=
  ⟨⟨⟨(monoC true 14 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 55630449)) (.fork (leaf 66524279136309) (leaf 4489713))) (.fork (.fork (leaf 123705863954585) (leaf 67626072694811)) (.fork (leaf 119311307448473) (leaf 4243741)))) (.fork (.fork (.fork (leaf 127008827564131) (leaf 46574649350)) (.fork (leaf 4538849) (leaf 447939044063))) (.fork (.fork (leaf 123709085556937) (leaf 4440571)) (.fork (leaf 4358445) (leaf 412903940865))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel)),(incC false 19 39 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4260199) (.fork (leaf 51675545682) (leaf 4555237))) (.fork (.fork (leaf 42334217674757) (leaf 866625127531766708720460546078)) (.fork (leaf 625) (leaf 53221707)))) (.fork (.fork (.fork (leaf 130306155323469) (leaf 67627817787491)) (.fork (leaf 141304224686305) (leaf 62126769446957))) (.fork (.fork (leaf 461630923525) (leaf 673482905652448238364382052364)) (.fork (leaf 2163392811492445440261135065858036871672676356) (leaf 4260159))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide)) (by decide +kernel)),⟨(carry (missingC h 40 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538831) (.fork (leaf 404984128237) (leaf 58219437))) (.fork (.fork (leaf 50960439) (leaf 457335431929)) (.fork (leaf 649) (leaf 827006209981051255601953849414)))) (.fork (.fork (.fork (leaf 139104664461493) (leaf 99509359386645)) (.fork (leaf 4563499) (leaf 34636696870927))) (.fork (.fork (leaf 4407755) (leaf 112706183602251)) (.fork (leaf 4522395) (leaf 56875785))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel)),⟨(incC false 14 29 3 (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩,⟨⟨(monoC false 22 8 (by decide)),(incC true 17 35 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 46734412161093) (.fork (leaf 133606435217507) (leaf 55040553))) (.fork (.fork (leaf 4358443) (leaf 137996964618331)) (.fork (leaf 1247920940039705221737177874552) (leaf 1049843277800703140339202981928)))) (.fork (.fork (.fork (leaf 138005018534011) (leaf 97318389293101)) (.fork (leaf 125908377215173) (leaf 65427854876743))) (.fork (.fork (leaf 50870140998) (leaf 23641312026627)) (.fork (leaf 69825364418639) (leaf 53025075))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 34 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4260209) (.fork (leaf 112707257475149) (leaf 141304358904033))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 26940249612297)) (.fork (leaf 4366867) (leaf 46173003905)))) (.fork (.fork (.fork (leaf 443777786579) (leaf 4260135)) (.fork (leaf 124806046703747) (leaf 58039191))) (.fork (.fork (leaf 4268551) (leaf 4555261)) (.fork (leaf 4260223) (leaf 643))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 8 16 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53762445) (.fork (leaf 4440525) (leaf 138005287166179))) (.fork (.fork (leaf 57629541) (leaf 53332555702301)) (.fork (leaf 99509896421429) (leaf 4465183)))) (.fork (.fork (.fork (leaf 4506057) (leaf 464584073995)) (.fork (leaf 29139004465157) (leaf 47380054034))) (.fork (.fork (leaf 4374849) (leaf 125909316690019)) (.fork (leaf 54843921) (leaf 737863646672391243276268879882))))) :=
  ⟨⟨⟨(monoC true 6 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997098901595) (.fork (leaf 836910939368709853920291733522) (leaf 58384705))) (.fork (.fork (leaf 72020360585219) (leaf 1158785629363652716749034913876)) (.fork (leaf 70927023824991) (leaf 62129454243913)))) (.fork (.fork (.fork (leaf 52480950366) (leaf 4325727)) (.fork (leaf 633) (leaf 110512261243017))) (.fork (.fork (leaf 437468783299) (leaf 112713163448397)) (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 46 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57432909) (.fork (leaf 141303419248833) (leaf 423642669853))) (.fork (.fork (leaf 51129505521691) (leaf 1129071441495734758279226654792)) (.fork (leaf 16408563441617887363) (leaf 132507057823917)))) (.fork (.fork (.fork (leaf 56515293) (leaf 4260113)) (.fork (leaf 1188490447982663666200514658400) (leaf 54499815))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 7129)) (.fork (leaf 1262776220732490710621275799678) (leaf 85218258296859))))) :=
  ⟨⟨⟨(monoC true 26 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel)),(incC false 26 53 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 21 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(limitC h true)⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4456903) (leaf 136904835899561)) (.fork (leaf 657) (leaf 33538661785629))) (.fork (.fork (leaf 53975463) (leaf 473711993635)) (.fork (leaf 4227381) (leaf 138003542139035)))) (.fork (.fork (.fork (leaf 112705378295877) (leaf 56924943)) (.fork (leaf 49259331630) (leaf 4407779))) (.fork (.fork (leaf 95115071037483) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4473257))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 5 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 95111044505637) (leaf 4211067)) (.fork (leaf 49393565744) (leaf 39729766433)))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 66526426882121)) (.fork (leaf 4407807) (leaf 70926889590849))) (.fork (.fork (leaf 51157071) (leaf 85214231748627)) (.fork (leaf 16084282273381965851) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 56007327) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (.fork (leaf 442166977231) (leaf 57842559)) (.fork (leaf 72022508068867) (leaf 55597677)))) (.fork (.fork (.fork (leaf 4342111) (leaf 53418339)) (.fork (leaf 397467017943) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 470490374939) (leaf 97318524526761)) (.fork (leaf 1129071441495734758279360872520) (leaf 69826572574799)))))) (.fork (.fork (.fork (.fork (leaf 16404059292234702979) (.fork (leaf 139104396091565) (leaf 140200551768223))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1188499817268455153417691201632)) (.fork (leaf 54516201) (leaf 132505178595529)))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 49616787)) (.fork (leaf 72018749857795) (leaf 138005018271867))) (.fork (.fork (leaf 130303738617901) (leaf 65426780774423)) (.fork (leaf 125908377247941) (leaf 51004375112))))) (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 41233498071043) (leaf 41206341687))) (.fork (.fork (leaf 434381398715) (leaf 4292977)) (.fork (leaf 112706183602189) (leaf 141303419363561)))) (.fork (.fork (.fork (leaf 105014166282395) (leaf 57236277)) (.fork (leaf 59930162339885) (leaf 56318661))) (.fork (.fork (leaf 689) (leaf 787387293610796814962434359326)) (.fork (leaf 124806583574659) (leaf 475457037097))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260183) (.fork (leaf 415991325449) (leaf 54225993848))) (.fork (.fork (leaf 135804115935383) (leaf 55794309)) (.fork (leaf 43219853397) (leaf 1183547452574598831010953281630)))) (.fork (.fork (.fork (leaf 440421933773) (leaf 138005018599635)) (.fork (leaf 472101184289) (leaf 38118957065))) (.fork (.fork (leaf 99509627953189) (leaf 4473219)) (.fork (leaf 34636831121435) (leaf 4538825))))) (.fork (.fork (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 46732801187861))) (.fork (.fork (leaf 4399639) (leaf 125909316427875)) (.fork (leaf 54860307) (leaf 95119231787051)))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 1247920940039696207939779362936)) (.fork (leaf 58384713) (leaf 139105066770555))) (.fork (.fork (leaf 95115071037477) (leaf 4407763)) (.fork (leaf 124807926014083) (leaf 57731273482311)))))) (.fork (.fork (.fork (.fork (leaf 50198970428) (.fork (leaf 452503003883) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 467537224469) (leaf 70926621089857)) (.fork (leaf 85218258280467) (leaf 460020114175)))) (.fork (.fork (.fork (leaf 673) (leaf 54139323)) (.fork (leaf 44535523155985) (leaf 4424189))) (.fork (.fork (leaf 4538837) (leaf 69827243663423)) (.fork (leaf 53420589164) (leaf 455724622579))))) (.fork (.fork (.fork (leaf 42817151055) (.fork (leaf 123710025097375) (leaf 53598585))) (.fork (.fork (leaf 48682785) (leaf 4506097)) (.fork (leaf 470893077275) (leaf 132503030833321)))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 99509627953203)) (.fork (leaf 136903762026649) (leaf 107213323526147))) (.fork (.fork (leaf 4292893) (leaf 102815008776219)) (.fork (leaf 4227393) (leaf 4563499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54696447) (.fork (leaf 132505178579145) (leaf 97318390046765))) (.fork (.fork (leaf 4374829) (leaf 1158785629363652716748094996564)) (.fork (leaf 51809779796) (leaf 4588005)))) (.fork (.fork (.fork (leaf 55450203) (leaf 42334217805837)) (.fork (leaf 435992208065) (leaf 114912723574861))) (.fork (.fork (leaf 122606218076303) (leaf 57285435)) (.fork (leaf 4407727) (leaf 851768032564776548909739212824))))) (.fork (.fork (.fork (leaf 62125695672337) (.fork (leaf 4325659) (leaf 56367819))) (.fork (.fork (leaf 106115691307167) (leaf 124801751244899)) (.fork (leaf 54352341) (leaf 62127843418129)))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 476933612333)) (.fork (leaf 140204578889951) (leaf 70927023808577))) (.fork (.fork (leaf 50976825) (leaf 15976165094388424707)) (.fork (leaf 43756789853) (leaf 139104664330421)))))) (.fork (.fork (.fork (.fork (leaf 99513654485029) (.fork (leaf 4571523) (leaf 112707257344075))) (.fork (.fork (leaf 48453926946) (leaf 129207851573347)) (.fork (leaf 450892194535) (leaf 4374827)))) (.fork (.fork (.fork (leaf 49993665) (leaf 1049843277505555235159850156072)) (.fork (leaf 58384741) (leaf 4571561))) (.fork (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)) (.fork (leaf 49796268086) (leaf 55220799))))) (.fork (.fork (.fork (leaf 134702591025205) (.fork (leaf 40132468775) (leaf 138003407790235))) (.fork (.fork (leaf 52617515) (leaf 112706183635021)) (.fork (leaf 4407791) (leaf 57056031)))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 15940131898786537499)) (.fork (leaf 136905372803241) (leaf 18143082831881))) (.fork (.fork (leaf 136901614280873) (leaf 44964896879)) (.fork (leaf 44535523156041) (leaf 846815668756404478286534066198))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440533) (.fork (leaf 69827243728991) (leaf 55614063))) (.fork (.fork (leaf 53565813) (leaf 4424177)) (.fork (leaf 57465681) (leaf 132503030849709)))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 123709622493337)) (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 69826438291535) (leaf 16480603444543774819)) (.fork (leaf 130307497500845) (leaf 56548065))))) (.fork (.fork (.fork (leaf 7194383321030331514884) (.fork (leaf 792339658304644129070137147440) (leaf 4489697))) (.fork (.fork (leaf 54663675) (leaf 4276601)) (.fork (leaf 72022507954179) (leaf 1252872095844639916863203786938)))) (.fork (.fork (.fork (leaf 4243837) (leaf 412769706753)) (.fork (leaf 51407077454) (leaf 4473317))) (.fork (.fork (leaf 42334217707533) (leaf 623)) (.fork (leaf 53205321) (leaf 53330676293661)))))) (.fork (.fork (.fork (.fork (leaf 105014032031895) (.fork (leaf 1064685864255900868649226977326) (leaf 141304224751841))) (.fork (.fork (leaf 123709622509781) (leaf 4210971)) (.fork (leaf 461496689413) (leaf 70927023349823)))) (.fork (.fork (.fork (leaf 4489679) (leaf 44535388905489)) (.fork (leaf 1242966761957119472988094644342) (leaf 100617059377319))) (.fork (.fork (leaf 58203051) (leaf 4334095)) (.fork (leaf 457201197817) (leaf 4522423))))) (.fork (.fork (.fork (.fork (leaf 647) (leaf 55528894341157)) (.fork (leaf 827006209980988204657079271438) (leaf 136905641205941))) (.fork (.fork (leaf 57662313) (leaf 575)) (.fork (leaf 4530727) (leaf 52254933)))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 464852542219)) (.fork (leaf 99515801968661) (leaf 48051224604))) (.fork (.fork (leaf 127008828317795) (leaf 4292907)) (.fork (leaf 137997233119323) (leaf 1049843277800734667185862017064))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 58384725) (.fork (leaf 4276565) (leaf 140204578660475))) (.fork (.fork (leaf 95115071037453) (leaf 688339998553290462583100424198)) (.fork (leaf 117111747322053) (leaf 50601672770)))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 1079557465668652625655670014100)) (.fork (leaf 53008689) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 57105189) (leaf 141304358969569)) (.fork (leaf 4407767) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (.fork (leaf 45636067449) (leaf 443643552467)) (.fork (leaf 1143928535577249675705230868558) (leaf 124805644050563)))) (.fork (.fork (.fork (leaf 58022805) (leaf 4235779)) (.fork (leaf 4489725) (leaf 53823291506))) (.fork (.fork (leaf 641) (leaf 128106594902153)) (.fork (leaf 123709890896077) (leaf 69827109511271)))))) (.fork (.fork (.fork (.fork (leaf 52232104501263) (.fork (leaf 4588017) (leaf 57613155))) (.fork (.fork (leaf 136904298930329) (leaf 4432411)) (.fork (leaf 4456905) (leaf 16228415060087103611)))) (.fork (.fork (.fork (leaf 464449839883) (leaf 4325697)) (.fork (leaf 129207986053219) (leaf 448207512287))) (.fork (.fork (leaf 137997098901619) (leaf 408071512821)) (.fork (leaf 72020360519683) (leaf 4588027))))) (.fork (.fork (.fork (leaf 70927023825015) (.fork (leaf 52212482138) (leaf 56630687948871))) (.fork (.fork (leaf 118208171548823) (leaf 631)) (.fork (leaf 437334549187) (leaf 68727597867061)))) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 4506031)) (.fork (leaf 4227417) (leaf 123709622509721))) (.fork (.fork (leaf 18143888236565) (leaf 69826572574823)) (.fork (leaf 16516663028424859803) (leaf 105015642808479))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124801482776611) (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 62127843385361)) (.fork (leaf 4473335) (leaf 58399683)))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 85214097530891)) (.fork (leaf 132506789388457) (leaf 655))) (.fork (.fork (leaf 53959077) (leaf 4211023)) (.fork (leaf 473577759523) (leaf 583))))) (.fork (.fork (.fork (leaf 101716972740661) (.fork (leaf 52615425) (leaf 1223161534422098876556561989742))) (.fork (.fork (leaf 56908557) (leaf 133605897822307)) (.fork (leaf 55073325) (leaf 935920755438411884356153589818)))) (.fork (.fork (.fork (leaf 4497955) (leaf 4424105)) (.fork (leaf 58384761) (leaf 4555177))) (.fork (.fork (leaf 140204713140347) (leaf 101716973494325)) (.fork (leaf 593) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (leaf 1223161534459014884902752075886) (.fork (leaf 4432411) (leaf 419078710031))) (.fork (.fork (leaf 85214231748619) (leaf 16079778123998781467)) (.fork (leaf 136905372803273) (leaf 101716973658265)))) (.fork (.fork (.fork (leaf 665) (leaf 473846227747)) (.fork (leaf 72022508199939) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4424149) (leaf 69827243729007)) (.fork (leaf 414380516099) (leaf 66527500755017))))) (.fork (.fork (.fork (leaf 52883652708) (.fork (leaf 455456154355) (leaf 35737953558581))) (.fork (.fork (leaf 437603017411) (leaf 68727329169461)) (.fork (leaf 57449295) (leaf 123709622493385)))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 132507057627309)) (.fork (leaf 56531679) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 4424161) (leaf 54532587)) (.fork (leaf 4227449) (leaf 72019286728707)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004481663099) (.fork (leaf 4227373) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 56631493189671) (leaf 51138609226)) (.fork (leaf 4424165) (leaf 55401045)))) (.fork (.fork (.fork (leaf 615) (leaf 767577834835439090877182820374)) (.fork (leaf 434515632827) (leaf 35736342732817))) (.fork (.fork (leaf 114912724033613) (leaf 4309361)) (.fork (leaf 1064700371365736244199323451438) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 16516627844052246619) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (.fork (leaf 54303183) (leaf 4407759)) (.fork (leaf 99517413531813) (leaf 58186665)))) (.fork (.fork (.fork (leaf 4301323) (leaf 141304358985975)) (.fork (leaf 54494462076) (leaf 457066963705))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 645)) (.fork (leaf 53778831) (leaf 4506061)))))) (.fork (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 827006209981051255601953816590) (leaf 57645927))) (.fork (.fork (leaf 68725718556749) (leaf 569)) (.fork (leaf 99509627953173) (leaf 4497955)))) (.fork (.fork (.fork (leaf 4587977) (leaf 1015176725534081272640691126410)) (.fork (leaf 464718308107) (leaf 129208120270947))) (.fork (.fork (leaf 54876693) (leaf 4210987)) (.fork (leaf 137997233119347) (leaf 48934106603603))))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 58384717) (leaf 140204578857083))) (.fork (.fork (leaf 124808194449539) (leaf 55253571)) (.fork (leaf 139103322218701) (leaf 52822711)))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 911196408632676376074215096368)) (.fork (leaf 57088803) (leaf 66526426865737))) (.fork (.fork (leaf 123710025179351) (leaf 67627146567723)) (.fork (leaf 16408510665058967587) (leaf 56171187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001394393243) (.fork (leaf 45501833335) (leaf 69823350956063))) (.fork (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166)) (.fork (leaf 49239909) (leaf 58006419)))) (.fork (.fork (.fork (leaf 107211175518211) (leaf 4440573)) (.fork (leaf 4587989) (leaf 69827243532351))) (.fork (.fork (leaf 43432789811215) (leaf 1084509830362490931464203714614)) (.fork (leaf 639) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 48699171) (.fork (leaf 4530727) (leaf 136904298930377))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4325661)) (.fork (leaf 16480616639220310139) (leaf 120407194820635)))) (.fork (.fork (.fork (leaf 46843117578) (leaf 4260161)) (.fork (leaf 4588001) (leaf 448073278175))) (.fork (.fork (leaf 58384685) (leaf 4522491)) (.fork (leaf 51944013910) (leaf 436126442177)))))) (.fork (.fork (.fork (.fork (leaf 53330676293649) (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892))) (.fork (.fork (leaf 122608365592731) (leaf 4456879)) (.fork (leaf 123709622509769) (leaf 4342043)))) (.fork (.fork (.fork (leaf 16228362279233740827) (leaf 461765157637)) (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 114912858317001) (leaf 931005867666333555936184696888)) (.fork (leaf 58383297) (leaf 85214231765019))))) (.fork (.fork (.fork (.fork (leaf 15971660945005240323) (leaf 136905372803301)) (.fork (leaf 55958169) (leaf 4210959))) (.fork (.fork (leaf 101717107974313) (leaf 653)) (.fork (leaf 4456927) (leaf 53942691)))) (.fork (.fork (.fork (leaf 134705544077493) (leaf 99513654485013)) (.fork (leaf 4596271) (leaf 52435179))) (.fork (.fork (leaf 4571547) (leaf 56892171)) (.fork (leaf 48588161060) (leaf 129207851311203)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55056939) (.fork (leaf 95111044505643) (leaf 137996964552795))) (.fork (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)) (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771)))) (.fork (.fork (.fork (leaf 95115071070253) (leaf 4325755)) (.fork (leaf 411158897403) (leaf 4596271))) (.fork (.fork (leaf 61029942616163) (leaf 4555235)) (.fork (leaf 452368769771) (leaf 599))))) (.fork (.fork (.fork (leaf 123709890928845) (.fork (leaf 911196409186092209084383756336) (leaf 112707257376845))) (.fork (.fork (leaf 85218258313243) (leaf 67627280851043)) (.fork (leaf 15935627749403353115) (leaf 132506789159081)))) (.fork (.fork (.fork (leaf 56138415) (leaf 26939175854089)) (.fork (leaf 136901614280857) (leaf 671))) (.fork (.fork (leaf 69823350956087) (leaf 54122937)) (.fork (leaf 473980461859) (leaf 4440493)))))) (.fork (.fork (.fork (.fork (leaf 4473301) (.fork (leaf 414514750211) (leaf 455590388467))) (.fork (.fork (leaf 123710025162911) (leaf 53582199)) (.fork (leaf 4456945) (leaf 470758843163)))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 67626341195803)) (.fork (leaf 51894441) (leaf 4227357))) (.fork (.fork (leaf 16476099295160590435) (leaf 139104127393965)) (.fork (leaf 463241732871) (leaf 125909315919971))))) (.fork (.fork (.fork (leaf 46440415236) (.fork (leaf 792339655980340863884071403552) (leaf 4522465))) (.fork (.fork (leaf 4571535) (leaf 54680061)) (.fork (leaf 4301323) (leaf 58384669)))) (.fork (.fork (.fork (leaf 97318390243373) (leaf 4407803)) (.fork (leaf 4309293) (leaf 4268551))) (.fork (.fork (leaf 51541311568) (leaf 56630151028807)) (.fork (leaf 4506085) (leaf 55433817))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24740957888517) (.fork (leaf 41877512257) (leaf 4391281))) (.fork (.fork (leaf 48317141) (leaf 122606218076311)) (.fork (leaf 57269049) (leaf 1064700371882249584611865968782)))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 812149115899509319876720771140)) (.fork (leaf 123709622067353) (leaf 56351433))) (.fork (.fork (leaf 4211007) (leaf 113811198828687)) (.fork (leaf 54335955) (leaf 4506063))))) (.fork (.fork (.fork (leaf 49436541) (.fork (leaf 476799378221) (leaf 70927023808625))) (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 55827081)) (.fork (leaf 43488321625) (leaf 440690401997)))) (.fork (.fork (.fork (leaf 69826975162423) (leaf 400554402529)) (.fork (leaf 827006209390692394298373619726) (leaf 136905641074869))) (.fork (.fork (leaf 472369652513) (leaf 68725718491165)) (.fork (leaf 4538755) (leaf 132507191861423)))))) (.fork (.fork (.fork (.fork (leaf 4489627) (.fork (leaf 48185458718) (leaf 127008828055651))) (.fork (.fork (leaf 55024167) (leaf 4309291)) (.fork (leaf 4276563) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)) (.fork (leaf 125907840344261) (leaf 50735906884))) (.fork (.fork (leaf 117110136316053) (leaf 452771472107)) (.fork (leaf 14844413698051) (leaf 4227441))))) (.fork (.fork (.fork (leaf 467805692693) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349))) (.fork (.fork (leaf 15935667331822084195) (leaf 138001260044443)) (.fork (leaf 681) (leaf 124805778268291)))) (.fork (.fork (.fork (leaf 475322802985) (leaf 4522493)) (.fork (leaf 4235779) (leaf 55777923))) (.fork (.fork (leaf 43085619283) (leaf 53746059)) (.fork (leaf 54428711542787) (leaf 69827109511255)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005152948451) (.fork (leaf 40133315338245) (leaf 136903761928345))) (.fork (.fork (leaf 4440451) (leaf 52074687)) (.fork (leaf 4473289) (leaf 16223910910703919227)))) (.fork (.fork (.fork (leaf 56711925) (leaf 47245819920)) (.fork (leaf 4358465) (leaf 133606032564323))) (.fork (.fork (leaf 137997098901611) (leaf 72022508003331)) (.fork (leaf 103915459813421) (leaf 1158778375661147563935220793428))))) (.fork (.fork (.fork (leaf 70927023825007) (.fork (leaf 66528037642343) (leaf 42414448713))) (.fork (.fork (leaf 53401953) (leaf 130305886822477)) (.fork (leaf 66528306044981) (leaf 48502539)))) (.fork (.fork (.fork (leaf 62129856897103) (leaf 16512158879041675419)) (.fork (leaf 4571545) (leaf 56498907))) (.fork (.fork (leaf 4227345) (leaf 124802288148579)) (.fork (leaf 133) (leaf 1188499817268455153417690808416)))))) (.fork (.fork (.fork (.fork (leaf 131405532487823) (.fork (leaf 54483429) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 4522487) (leaf 478410187567)) (.fork (leaf 37933755179011) (leaf 70926889590897)))) (.fork (.fork (.fork (leaf 4407751) (leaf 136904835899593)) (.fork (leaf 55990941) (leaf 106115288703145))) (.fork (.fork (leaf 44025258081) (leaf 35738221977645)) (.fork (leaf 442032743119) (leaf 49076049))))) (.fork (.fork (.fork (leaf 4260175) (.fork (leaf 57826173) (leaf 134702322065461))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 451160662759)) (.fork (leaf 139105066262651) (leaf 4522489)))) (.fork (.fork (.fork (leaf 4456873) (leaf 58384765)) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051))) (.fork (.fork (leaf 136904298930389) (leaf 1129071441200555326253214793800)) (.fork (leaf 463107498759) (leaf 4342033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 734096635537178628) (.fork (leaf 792339658304644129070137147424) (leaf 4456929))) (.fork (.fork (leaf 4260217) (leaf 58384657)) (.fork (leaf 72020360470531) (leaf 138004481400955)))) (.fork (.fork (.fork (leaf 4243757) (leaf 4260119)) (.fork (leaf 886434585716887172541300916262) (leaf 4440549))) (.fork (.fork (leaf 55417431) (leaf 24740957921293)) (.fork (leaf 4555189) (leaf 41743278143))))) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (.fork (leaf 53188935) (leaf 4334095))) (.fork (.fork (leaf 87421577519247) (leaf 57252663)) (.fork (leaf 1064700371882249584611865968686) (leaf 851768033450251791294456725528)))) (.fork (.fork (.fork (leaf 141304224751857) (leaf 51517563)) (.fork (leaf 120406925860891) (leaf 16512123694669062235))) (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 56335047)) (.fork (leaf 124801751228515) (leaf 54319569)))))) (.fork (.fork (.fork (.fork (leaf 62127843418185) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117))) (.fork (.fork (leaf 476665144109) (leaf 141304358985967)) (.fork (leaf 122609976631495) (leaf 416125559561)))) (.fork (.fork (.fork (leaf 54628696190) (leaf 55810695)) (.fork (leaf 43354087511) (leaf 440556167885))) (.fork (.fork (leaf 29140078338053) (leaf 400420168417)) (.fork (leaf 139104933028021) (leaf 472235418401))))) (.fork (.fork (.fork (.fork (leaf 51132995575837) (leaf 38521659407)) (.fork (leaf 99513654517813) (leaf 4505987))) (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 4407707)) (.fork (leaf 133606166782051) (leaf 54893079)))) (.fork (.fork (.fork (leaf 4243755) (leaf 137997233119339)) (.fork (leaf 4211027) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 58384719) (leaf 140204578791547)) (.fork (leaf 688339999733882083300511727622) (leaf 124808731320451))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65428391780451) (.fork (leaf 128108474425541) (leaf 452637237995))) (.fork (.fork (leaf 134702322327605) (leaf 432904823479)) (.fork (leaf 911196409186092210184164016176) (leaf 467671458581)))) (.fork (.fork (.fork (leaf 141304358969585) (leaf 136905775325399)) (.fork (leaf 51337317) (leaf 85218258280459))) (.fork (.fork (leaf 62129722662957) (leaf 16404006515675783203)) (.fork (leaf 460154348287) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 679) (.fork (leaf 54155709) (leaf 727958915513773156287776047110))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 49256295)) (.fork (leaf 475188568873) (leaf 846815668756404478836625522758)))) (.fork (.fork (.fork (leaf 4465183) (leaf 945862961526514563876414799934)) (.fork (leaf 53689057392) (leaf 455858856691))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)) (.fork (leaf 66524816023605) (leaf 1138976170883411369896697168012)))))) (.fork (.fork (.fork (.fork (leaf 4555249) (.fork (leaf 123709622395033) (leaf 4407683))) (.fork (.fork (leaf 4342045) (leaf 4424137)) (.fork (leaf 16476112489837125755) (leaf 56695539)))) (.fork (.fork (.fork (leaf 127008962797667) (leaf 54712833)) (.fork (leaf 132506252353741) (leaf 137997233135739))) (.fork (.fork (leaf 72019286777859) (leaf 4555259)) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293))))) (.fork (.fork (.fork (leaf 52078248024) (.fork (leaf 42280214599) (leaf 4260151))) (.fork (.fork (leaf 53385567) (leaf 67627683438643)) (.fork (leaf 4489647) (leaf 141303956250849)))) (.fork (.fork (.fork (leaf 4374811) (leaf 16223858129850556443)) (.fork (leaf 138004750229731) (leaf 4522393))) (.fork (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952)) (.fork (leaf 985452865374135659451705769998) (leaf 123709085573325))))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557035696324664) (.fork (leaf 4456951) (leaf 478275953455))) (.fork (.fork (leaf 7147429601283) (leaf 70927023743041)) (.fork (leaf 85214097530899) (leaf 132506789388489)))) (.fork (.fork (.fork (leaf 55974555) (leaf 4260111)) (.fork (leaf 43891023967) (leaf 441898509007))) (.fork (.fork (leaf 49059663) (leaf 62129856716879)) (.fork (leaf 57809787) (leaf 39058595863))))) (.fork (.fork (.fork (leaf 762606125262424593148619816980) (.fork (leaf 881482221023039860632889884708) (leaf 48722395174))) (.fork (.fork (leaf 133605898084451) (leaf 451026428647)) (.fork (leaf 409682322167) (leaf 4473337)))) (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)) (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699))) (.fork (.fork (leaf 4358523) (leaf 411293131515)) (.fork (leaf 124807791796355) (leaf 50064736314)))))) (.fork (.fork (.fork (.fork (leaf 55237185) (.fork (leaf 134702859460661) (leaf 52642485))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 112705378295821)) (.fork (leaf 57072417) (leaf 1163730740281207899548793618518)))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 56154801)) (.fork (leaf 44531361898505) (leaf 45099130993))) (.fork (.fork (leaf 57990033) (leaf 1257824460501553204927940493436)) (.fork (leaf 66528037642341) (leaf 53286355050))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 55630449)) (.fork (leaf 66524279136309) (leaf 4489713))) (.fork (.fork (leaf 123705863954585) (leaf 67626072694811)) (.fork (leaf 119311307448473) (leaf 4243741)))) (.fork (.fork (.fork (leaf 127008827564131) (leaf 46574649350)) (.fork (leaf 4538849) (leaf 447939044063))) (.fork (.fork (leaf 123709085556937) (leaf 4440571)) (.fork (leaf 4358445) (leaf 412903940865)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260199) (.fork (leaf 51675545682) (leaf 4555237))) (.fork (.fork (leaf 42334217674757) (leaf 866625127531766708720460546078)) (.fork (leaf 625) (leaf 53221707)))) (.fork (.fork (.fork (leaf 130306155323469) (leaf 67627817787491)) (.fork (leaf 141304224686305) (leaf 62126769446957))) (.fork (.fork (leaf 461630923525) (leaf 673482905652448238364382052364)) (.fork (leaf 2163392811492445440261135065858036871672676356) (leaf 4260159))))) (.fork (.fork (.fork (leaf 4538831) (.fork (leaf 404984128237) (leaf 58219437))) (.fork (.fork (leaf 50960439) (leaf 457335431929)) (.fork (leaf 649) (leaf 827006209981051255601953849414)))) (.fork (.fork (.fork (leaf 139104664461493) (leaf 99509359386645)) (.fork (leaf 4563499) (leaf 34636696870927))) (.fork (.fork (leaf 4407755) (leaf 112706183602251)) (.fork (leaf 4522395) (leaf 56875785)))))) (.fork (.fork (.fork (.fork (leaf 46734412161093) (.fork (leaf 133606435217507) (leaf 55040553))) (.fork (.fork (leaf 4358443) (leaf 137996964618331)) (.fork (leaf 1247920940039705221737177874552) (leaf 1049843277800703140339202981928)))) (.fork (.fork (.fork (leaf 138005018534011) (leaf 97318389293101)) (.fork (leaf 125908377215173) (leaf 65427854876743))) (.fork (.fork (leaf 50870140998) (leaf 23641312026627)) (.fork (leaf 69825364418639) (leaf 53025075))))) (.fork (.fork (.fork (leaf 4260209) (.fork (leaf 112707257475149) (leaf 141304358904033))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 26940249612297)) (.fork (leaf 4366867) (leaf 46173003905)))) (.fork (.fork (.fork (leaf 443777786579) (leaf 4260135)) (.fork (leaf 124806046703747) (leaf 58039191))) (.fork (.fork (leaf 4268551) (leaf 4555261)) (.fork (leaf 4260223) (leaf 643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53762445) (.fork (leaf 4440525) (leaf 138005287166179))) (.fork (.fork (leaf 57629541) (leaf 53332555702301)) (.fork (leaf 99509896421429) (leaf 4465183)))) (.fork (.fork (.fork (leaf 4506057) (leaf 464584073995)) (.fork (leaf 29139004465157) (leaf 47380054034))) (.fork (.fork (leaf 4374849) (leaf 125909316690019)) (.fork (leaf 54843921) (leaf 737863646672391243276268879882))))) (.fork (.fork (.fork (leaf 137997098901595) (.fork (leaf 836910939368709853920291733522) (leaf 58384705))) (.fork (.fork (leaf 72020360585219) (leaf 1158785629363652716749034913876)) (.fork (leaf 70927023824991) (leaf 62129454243913)))) (.fork (.fork (.fork (leaf 52480950366) (leaf 4325727)) (.fork (leaf 633) (leaf 110512261243017))) (.fork (.fork (leaf 437468783299) (leaf 112713163448397)) (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)))))) (.fork (.fork (.fork (.fork (leaf 57432909) (.fork (leaf 141303419248833) (leaf 423642669853))) (.fork (.fork (leaf 51129505521691) (leaf 1129071441495734758279226654792)) (.fork (leaf 16408563441617887363) (leaf 132507057823917)))) (.fork (.fork (.fork (leaf 56515293) (leaf 4260113)) (.fork (leaf 1188490447982663666200514658400) (leaf 54499815))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 7129)) (.fork (leaf 1262776220732490710621275799678) (leaf 85218258296859))))) (.fork (.fork (.fork (.fork (leaf 4456903) (leaf 136904835899561)) (.fork (leaf 657) (leaf 33538661785629))) (.fork (.fork (leaf 53975463) (leaf 473711993635)) (.fork (leaf 4227381) (leaf 138003542139035)))) (.fork (.fork (.fork (leaf 112705378295877) (leaf 56924943)) (.fork (leaf 49259331630) (leaf 4407779))) (.fork (.fork (leaf 95115071037483) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,118368613908542942973959,984185451737702101558333459,120139825651574157971477,984185451792022408108281879,120139825651606370488345,525234645943982421581497756935098405,7965368879938467618546880556,8151543455024211180292771902,7150500046082505088912561639490,15575365796859972,198069007849241469819353306711420375109,14183886583664710,293691324573691975853414862607587234384451833950,127596536662731886691,7824188272165554867971133548,7850784640197076709814669421,14383355602767986,293746265202860218650100617160632342501962911863,127596536630518583422,24056914305658166284417,116292382422731106390146,8451416384296620163979120773,8448998237527640862274719879,8448998237509485726276882568,38133178422389894449331625460338828,8451416384296690532723298446,559878120757257931113495510918467758,35851022341493411824233292908132866730332340,126803903128046244030,8212023098997335974059544775,8151540208397254207411687624,8313575523995877288760840402,3347527697054273456135469600980,3822993396831870252159535780053,36775956694,38386766039,40534511832,43219194073,44830003418,49125495003,51273240796,51810177245,53420986590,53957923039,55568732384,56105668833,56642605282,57179541731,57716478180,58253414629,59327287526,59864223975,60401160424,62548906217,64159715562,64696652011,66307461356,66844397805,68992143598,8653571245969781760964746436682851122103324911,65205646988452064053429968933104,1895449268465,1901354979570,1907260625139,122296415765287768311,1363649007937712887266588346776527112797759328612246064916959500,127989809984170758414,70363060031578063471875343061272,15624128417435929,15575371702440218,1038482444534174224814365,8451416384314775299976958265,303476245283290184458277182,14334971185566018,1761687081285,65232436786385990002377797505354,146312696139,145238757708,147384996173,65232467945002783868287072440658,64115557366208791591405985304916,281811021314179117142555161706762604885,144700641622,18635876193074213877875209137768585404259670880796740325730,133426352483,37971087502987729356439623719227751,121467850038112489832,118260847290719539562,121467608145554379120,117432083801528930687,2463393257448241758764003238327989992810406324834701,1546346762942753162776418475827936876466576,4377205961516552059888713082933560316305,244597424051107799771622916636940865939,252573684006177816238196290913606439316,8153984033592630577723019671,125910552985,8560440773122258826367439262,63878578895476778484060454490528,148461097377,146850484642,150606221732,1840079802789,20317811505567605945190696984036569070893031815450300865,959924146214113622600290755,36206147532748063771022606091110640269758917,36445706319060404449300821814742605090623943,36565485712216574788439929676558587501056456,7356828727185507732824659269435200897831558848760349331914,1550529381902575967237829418221900650523489432513155533,3644632100508856551023087981006,69471743202997441995268015886801,89162127092199144606650601701643293897115918668244,166443439833707032866224140924596245444483104078324285149657,8482855539588811134073934300,15324652449206749,1797660381664,1803565961697,133426549219,15320253865824740,4030714447504727398618663820887205913982313763798709013777314191380979,1404232378686008677394343035111608559561966772833679956740215295]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 6311693348090283218381341819308508930809299582726353726578113337669002508592063456600640668836605716250730148909020931340546647267538269721605014618266034035288228499714474155868645582139796548850387960621690586344011986835677790601557622582662724876484999484877788406723191067395639032683017263633410804268293582750620757163202778488352111233809306335040685457807502219442751064241381122709671799830718071807099905821299928550243756738655905883859489276593326908052740462223895286862845527670619490007673067095932026097275298399107753826586964267471144508981469576238491194558719322355619006268927372901622513042683118732989844003858740773143410264643060746633980019176529467485825262340412495130801078190081256206825725181605960508952268748085927479291336821758155529731081024300390228555821122662396972657803298298169725301486701000183551092668836862803277836741796598204719129840238370437630620134897738647964840097144831527151496749930997637343746973546360363833884196552251689791594533978953438460216644572210152234503599479730849406212858579534987665577964998887149848832055742294539557912249193832532200476177525003736123567453719329027290562302623459535837921242394866153105305176788823863956026790714519310140778649234224748886759498821766022333126273299186442656153196927810417876053914539207385611604453053929241295944756029930615019510890932585703746827777408407009749429529455472620611938037064030985196656879668309947972705520772711535088619689258985138488662505749261696881177625901177056072353169180404181600144241633221874612361176334488928902408010663705457178438806343627157847806094663379962821320803776009542807754437622423261998357811290906124826658360911847316115677606251096669994001001850665273353270864747132225607106090143235828372029640822506271215511381289790909838412187240810829185993606847645727074571529177836607824581379952439199778028098850329370978571848165926867456603951235595928932511521475534038033737251065130961509943178628966122407771677558672460163846187094288566257906667322919412658789003237999247127225624947448586138356586734725237540195222061692617744893133834818384103175603639180305321517857024213785153241017045944200541767250362241945168844090353644150437649014678964786346475456743294637672227989149595827827802682791277936798247067382690076595902730379670413009790433950588781438106899858432883582516062997990420056892877541127066067991090056450200270650141539062736727533355775535553623283741555371039486853285902336896535516754331937974218344191348127119189443292174911053757728420108289280848516413635181832406271102867262943032114364125255924733347196727204888868078723968910251341886785842665852667185056834183398327369308520621769249805173982127012219022545369849473851825101331165489512635496197450000440585032400711949355734775991059703526493955952562864565363180002755739860908272412712645685912570687431220208184350077886887950649531122026440109642462920225968619406612222221085529495239263925921236333327031552609779388120736660716498626681942702321264040160798340057629620328247819158366488579143061047096084035808946143013420481005763910027739039311361268460266227452212830197680941775856728251273524229883323825444265233710042987588324294854)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [20924676680011631832902557127866735406971905080929620482,1031704150026294503215621,69236481321630906087779769586184,145237709321,1798198039051,1804105060876,14832005203464717,14831999297884686,311057201673539447808240220712296157714,150605697555,508478110548655623260287066846956243549983503884856349366130352967216029985962507516435002859787793830477,148997968470,126769088193474859608,122729011869162672729,133427401308,1846523040349,1852427899487,68798059615363537617294771622506,121503641340619854443,1834710438508,15126698479161967,306806014093868873628156406454549713856738529906,20589403064082991154012231945250448887428264634657444495,5527315678647250998669207925208816168820859613985619716536337588720277,15478992077165208,1028742545615871454319259,1022249291701925692150429,62070081854084437166562893688300538764561762909467739007604216758557092629006080846158816684022010549,170286705187007209466670502815578628074722152188298680505031,1898760146807521203432079016517943418373995423383598942158812857068904372754168747545443898538493842143,15223485031092960,765278711061918277143169680839257075647771919874163128364781472540581433857226883243976532914008060616305634607443456985638559019824832466490169,25151980588367353846827924534793018,168668389900968666360492027559800050745976938224490457076557,759614897908830123801755065243700565647927829606605462573256116206195872608,1395032113757450245243755493335406415737718273478858999198126947,303082239347012352869539428751481508708,1390571247226628880847233734066704707510384303670037798853448562,1786386158451,14682447462110069,90937089852088271714388882520258857779482170692646168242543430249583488,129132893058,39025891684520515013292450950026116,93349228405067553192398705231561427944952463548869814597770494520333212,321692323872509076782742176863010034589,221991379978436481854760193775177634723,124842096953944927827027016758514888183880559459072277993761308109308247497619953358738363,124566241661439956209635158663450640994802677021831512616328701066566814907383894107955562736786958415658914781,44055691537003017866827342471762911,417602706449460565368843880114914544021567055619680564903790594899545968112347884721146,8451718616184010128357430268,134473048839004391865198345694923741438059707110399]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 10634417590071780257599460828999264158660349342028606169384032911582611332971319445941243650000699511551230329411013370464695172135186363117179686875175128044134102635410623697704525782593180019396619493586990962083377786975366136312006840792420176553771862353450300515072658826687200894828887452693913496858059092400896491118689025187679328521553863407532591143208197309360898507342832643303689219497066488707693424927108539383986856161327402804034928844780710429130984181525580754959720735419247793835290348896024823910297047217900428020775649180160617771187733588577506671268657358262234286272420766869709050726311697370833922416915499757318643458729540157540022340494107808273493436084714887076525965297301874278625033894115327914868357867729076560010542198880876213600140149507880179804548147564700136558194104123776012071269441125852334657688312700016248080849273867634912210610641193558742310785413169101872861862295517087196788598082881849028569091078316804500022070995734647779274194350445320125702633849142419754445180010064645203228001872375467830432996608200832762783705680932298050443088290525814625304786802157746335246486894604095996113064145084642800694886631831071090596135743916520653675357219700981076527331417920474022331020333637151748987682044996278586556039810102419988670600482531673778208784303331932797329964455864830307650786315964970083335808061446194791818731885675260647791290021845661544821496034766465981661005029770798826968042335879967963887662564756422005569634539568636292597397751492420588688816331413462914870363750226892853558484327466546455223711687164033033061601586932311021509774735134419810708721914851766148249901829006657197476754576746863034221285850594174700801039775500450082261273232277142004636778908232925440080895112059342739749448450640200428201402365243331943014305658281857537054127230327454006376036849818631249303742441281836900440813875230741146932073178274637830613150283600070383661347788751423300840461545425460736391872730945805734756511108758717983340300947092517077514474611457725910245170272267155687095924661417759616745864353073865240921440133479994127020593612558425853360039460039109444775025494114308637262801653228523609590626654053225314204245462591604547550123111809049714588567879121194291457947190784640704720092337762452090797156391110696875530424522611236015088182255491483420212263567819787976378888936383893623197534026839461281628852001414783476059387442732651415004488040043990876859444524330468282681809678284934601361969902868996429008487653335773115708170624203582244822076476880989037544582312348228052784009806350553322368315569136014138497379470526229339460939106077979708249895174871972253115494547037210748414104938709027781413649901659227518383834877470370079828602555248129562529851453923294373718697681870710930807308654616025209826456421142520)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [6269163201019234526347368631254461614381379892436567779625868661827671356633835174601886858862602515436204180154900703093301802155247810963723883854,125910160719,171839577828384675767348232324055052676848906689961211921990757104832497247968230962771276668596823944600836973259079041951888447203124194478437537129,249914984625687904230979151188438193514,1856181646308898273071817319308153621291080872797565578307448248726486480599770230181016952699918914933,15406820500823477604448322871792539836702113497870810277666417561839793825193449547632770323135137536480658,281811021314183953288591506789509633427,93547390294870794842073838645457079940758870955415,337644682622688423273093138116352284056,4702456429917809470342354694682452139862617593853283434470224810209224981462780833670297719170661359426075609011733621828532770226,124107002178624448248662224681337484961378194846825332305952128101005162602049484807815318523400495190381794750,121467801659600868799,1610410396110087154636547836663911734400338752238458306,1101603216089123978159704847960623535298879574400046533,757024099358192247639132604437446809519000308685437454733993743815,6398135774445275267285882248542054340859382658099065575210828791526413693421717469981525711530462689156587555249702742476416648850175139018542233788434530909411677935103]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 56868319269038590804672303899042788523959307399744627677563868089611322096597423646787960134863243350096634733912855324410299178067259510283921830277142677663127537419255521209286458123476473816336955418147819485558314253271441524886038182525877312284853888764655427245207030372197707763130774411786261276328875337964014726439557736130983389971107653388908301714286285474461100824400325272099835622832141368009623434858722745092290913745085851069770697767885112638611233193508081056040901216755388864467336806790737229125570733218945553969357063305392494406447677720870423436917176411028298916549205474282950434533044630509717150991116797856885117260287716064902842194650457180238628688803547496719264485902050531689246160292378420411699633950947361035358369176266499309891273021083463382861404169716019478048697561928617267721510776325493081919554925166688369257591841055923785077706026346313804036728048834416988142931804899485783133657174771998169323313794866986065866668922655952289115443492801437836382376862432811565337662711836929940360863924936187855238165487985889246189428188143203391833275771162524709976329522070505074831646561691884212646481180224593613061523662305689623339400299178780659047825118105349770472547412328270696932700479897994173842108401492704995088091576990834171265974757072618238342184244898791363760890157556466802046128778602871225322034292067927370138539149547282948150245254195188110234852402436292960056623496886206842433172228135993826020596637530384956918986691086391788211129902131178731902846652277764366818804990238486715849419915007665749180917446024511372945941614438499869581176834197042689836164273955255971505257539081496196164179582780407588273204659068753286774237327637510304229696642496549274352572280023138483970936942946832352065162947190133026959715956615808552169108735085724154825495608045569629834041966791657041713316198507402225202662052304782820471122365080609220695420069025736605618744852026049317145417225384103560025395465002781437905860884641696571059957710027918623708956582423882492015439141305271740145282190253881727168182452857681177239572927863764263179289006491687821111193446395226696905694273892545213420550052356673506320268477821280500573780660548207095178594878015043374692093136105435500734000592185290171769803486297979393659829132312593617547497388656513578954358813684024067809963585945533215636331654516921281669549222698710058158181369960961153866952603630928027684194614223192584397118862879001930927867896174933526053050105127626634782938911272858007245163757999699703774551383872520232544665330777574440310967500288635883401808906679933428687094310300402315727116647813057488754047462269844017710499983533359112766333613247684284194)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [166461060539271592683909710299869022648258902849980047923004,15474204284393280,15421421283809089,309838915647583138403764465936823521795236960079,15623744308811602,125940452402005907284,148459788117,174588875854147419787741111789546942608850369435555990525847956548411917798327849257626414460272253399513488584776002220833583907593490233291577759609,14880365998348156,123125328636371277693,15255528269179729263531745190806503339837822860,145776220045,4595004256520940483453048895298895813154076278671073791944644690653066725268540181373995708750877466006190237193759657027134658455,721436678945659073170893001800667029246266930610050970,15406820519046593717317685242552138360219570962633598418597079612677186649416474266781033754391837976926109,81943059944776220535424090805011864909359616792193955008614557915999541151,51356984942749569239931927459002702530976267798042749563907921330462734706233865312058126198060092349763517073632788280656464512881479078348778234812365,286186745468378967959657112403597731979361098845897241641810550267425569719020394750225023218307756342773568148656691224933525924778343281922453227770493633439182782971777834231450234309164471351333569167405010397491292468783716344,37642274869419544486006848110276622843746862400583287325266958687623705079057707858647898492358318537761639921921316016033345950554108,124566241800604117358593810476723949955273595590511515504113407712474818903494868107386786359438351992266332159]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1460466425025239548629946355764535578768506653772452964262507982840147100881081916432881395255405457623153345363504419240149983061298545208042900486854299913517149439761954462025375951887164941316729098462033473638610780859976736777226334377344119091282395171702570283902742688248183617604718076088527218838796763499247269935995912990046351308660222452481392639630362813800276509475461633235987257328897762923394819539862117558269983586300071197159067209512156173595571043502104949455519704852898813334291869312879997315221692369728238656048915895516903500537560170717121722156245230645213715257413256411494262540298955455373863782130842285537526480529074755950832246810499388609566714360461531545149378653961550106877568124579146092862156796422828984307060355457240672568535480949149513094461448640162381336947341379140034432698769044132896145766782568453360410781323669589563817127131278749718969318040143641671286973978432581749571026507997576407842689493825643325114306733002965514418061118565770353950737858145366229060930190499103845800349985484361671501580028837709465397827838784844215618414186531173472457636017602239118165286852923528170968538078588715502505734873000917786173879089047658453743261733491424819846187906107866841697949540953388432573691381016770137568457971044201033985953594339991026781936007722510943617472224289602980429247443141908322088210561259863909580804965688497849290286530532159833233591155390659490810938147647658287844498659707460594174081119961098062161240943946488962833097493698005663404155165317643739052095786132803887257217764282584550561129961651465679053176845937511748214045548037577850957614762497897468942965623443082585929869959463210991370694957983715118609056179483393887285104146355846374110893855777038367085228094761967292856196910072294818903571815880332943067715951637905537766689136577400900594151555550212938137018242652640499826043649048411893556076145256281739753608109024518494237517181600850958213710159533477046540860897897644927574697224847445352675037958947556741520024613934481213304797994792799913975978351822124210497173429289436873938506136394357381907446661969779894117132060862597817427429783067075689878278404390070898664727935380359451557568100998996774627311807522423692514302011300697982089818424244430588958461536749158924492260388784070917273438848428870581651728462413757595192167506222156443330477234983356711100876465442952157754220394436652844761590823708120575565043566802575419962209723484777382350978223468175912147462745709434991008290569826099551382978010488360914479919072287785414698756209078808583948619575985688648334645621197387600285141610806323418227580898453054887277631928707450577939327496019309754108371168171781172930618608398436447215612608954979865592229085441546513040612)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [15131114779875583,69235813989854400959545846601999,567185007398778506051506683612305680,4595004256520940490367268351398938096257686177730607704123694847043646994764195202477442664817666410487438609183120423116586719510,166466546995960232461711263698740542633282470004702451079477,119089606531404503350,68144427271964525685552381040955,93417811408918122822526222326479741131240200179075538387695909764817431505014152335097295724189268757504962647122400927379435118087916067282,237122219986549603574788189131265877023127788471179105398751723749420114955076146558874025272711663,126764729727234611696,15814508742990576089702503368545095176169033852481508224869387524552617347297779185873837351972279821015548,1048491299605332163959294,70363060030397472112841968163327]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 192744129033235641067268752568553594278518423156441807334348455967419461099301070498333364701146149913004238802334250146036875187484755911045605526249704851441007348837790929525581017497064925793167582491058519635432585790163703615909327741403669683851037051248400527595800386289328254165411690053920682350351993233180099121086171351050253302556766334958269075130376227749318439129020814806383239284903356754388349390621768444392211183978909401649270674991211187947351419627841660657071653224042225844584805233423392475237384278820269410291313189192949368215741740648296603456630784311443855422289542211219680334927914690548913805477310747424441001111947773191450768591347710453776037692950374427030332785663347737642429742507164325878196206862017959882044071713706653969598609993990060203986156793730396469389920357289759023192919766197670485815939970307552785410303296148246207009948574124894817758055276815216607511450508213556606136420488219604337646081871125156987516678166442439580085035623884551487629969912610182267523788623052305644541362557465627417398856120256561556257831720351964796159064508169350120053858200065042093302343640536108457073554202501803425891547503755508360998584957153973511826652826364239754402020453512516891295780791106836957708392469077216184866870476941036071041133182301321120732486522989499176861858824735917902127662270781243364854971694209569561640746094863223811841503068751856283511359649411033239624340347774635078873867386638501052180842085857344585615871327496542798227996558752387455126809344814764881159426125214191283564958501073466802613238278514097503194243452394364997211590885030098762956786939085662725941145408292855624804825004581701635560047738878088235516784214020704970283780141074165915115303240030982647902799188270326643378001237758905126241700948284621745590976537881522847325082087069094438789799356352039936990162413078504466977253443220688770028350956261303986158132355851906724152177154548765679875487325582941887297616571148681036762795138159729066106991368487198935082448011974392567289341410340206345660617858196446754522797975852776066183791707789946735319895915084151792094141843143273265927204168790048831511675192593571917393831458696245086292346611657053880970023186311491681902029220743534299682006152693844103278621064442343404971787455101645939604485529705343434956440474768688530313561432836129522098372996429309648650595714527326722650291230404548628263151585383518957822163698884343731812248886917564558638851343890304922016140288541726631325659791467093197644575277543884443662082991874437447786237486016951017428499674461935150957943755689555165241240215896808272329621360589883650772575742458863751216420786947739069170439423856)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [38682501290526603175637321275183071092644354,4721985020816235739213540194724495858182,28945583494451855904220554239273740573620414533135910921624910238211130104989690152324383283719,52325821684317940265685506871038965068172083602793684664744789649653688422224894503,1544543071196068588884867125147094755274978732817127981,221997789259465972898250749747359193647,88066000847858773580431274631656733483131696585264,730416145139295392617681729139864373028979547398478385,70581075010332554258768285506101,57003381317803621266705598980817587093056845650573,57004139461467950948881932758473788029012697029264,15205846608314611963042802345359507713924830443189736559720844027470345576705069386681662401958561921997476,1051739546661867618933416,567179788214572678761046820105853616,147386047153,1381733068419945430461196097402779358891710642227574595229752084,765278711061918277142012772369929396084959419152033407088026197289080116467481600294816775508188882675092247097860517156980251263491825438137155,431322805978448249369472328662049734270278454078616909125077437633988618392895226125163,1067903541572692034583264044475599655879561876514570370354241984436053790987191204606865110818916766621403972475801,8748265814196692622416851413989015478470848974548044383010925479560677973044636016867660620486991919381972182376750028,148995611597,122688936910,225985959985051634747715398348646783952,3598844621783194859138081103142782896268385015568251977519151979535847228919453939495786509976824679471013458540076976403301028817259817644308839528336294749550813106973285567011839]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 14642948756367250857057904055915782969757537199842820106271961774506971030568328446459370597746847259879392369379618884151329425344459830770082490749049921219807935527326564956815035877194631388202017807157386027161574656347258635903693518899456036867387748283940633916197302893302398325481952598840000122623230225377630396612360467074132200968526737081175517823634790995682137556432783633681794026960248006076179517610991094753826941371376227572190477586232616773216648709281331431431308221027024135815695460364036726994912485379332420997586949912897272487644170271993908982209953903692777806898371401974036115290712562227006266900193253731556550241009320294162920073215595631679185566504145344537308720811616781576351521538400664786259517375247747566056769904611476937436598900683263978820404058582731224080165680363281911119162148301310347228848041900038885764505695487811684988168556509853623620944541899579687687807651175841078849993665996449414454201233605800301595841613465424232893700247921557449989798178708269003631296774813242144929315984976271026592884924918662216249753757873416249639037537155849636040253156245801223691517900381911873598046998129886911854001840412696515887273486175211787229771770818146573037927376869237340306678781738136316517807739827446169139391698900109187671652680322158182472000898315099899813064036709848305669961894651606103319617884920105698989664351865961754886707656817197282988858570502873601276288810465242460848071973337259356012284376301521084247914551002671444355506860084132306965938994085156981179611858680358787179684452464184637424497385595368329986543284018273599015350895576674080594812786405639518865730666976931671824987423945896353658891688300101952650809690694067316868049413907177791525513320843492576386421104051650609384798242043871753733928308656153964719372783263947547589040928816942213621270239353046703539724525103387330610128545615952017781165763901660857263218838638959176976141121312803474359402520791433182982652048266689945764029823030614770145407935386859980306162434164063391466054962396592395888220683558907423386387008033608652907038318864028597946102466911895051687253274177077169033279409585687750776836112566618500577563364940077198046422570535634592147321110149222244824558793598050888820851359138038862691332141571614269051535297665423287771066030235632295362058806672153190481860834671180277393406034115885190987986255981778077150962502667283692988471139175136238002283576172301824540818388208804794111080975050839088983171117102026056610526850485043346727892579638499296579782410198773957303911419185823300973621132974793787349925526088773576796047630449714777593253952586288903958257908882460240647015924397256355067970229001338066222708513914940845846577181)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3307929333751311697785712352343,1051739511868956834995289,1020436963898603930392825459929318462652959021732166707477969311116709643322725209529071762502451157027577940515987,21332293111556207734601726883917981499227096578043288753,15025548778314930,11403541431752700539859157998837859024809594748422306932091785859963065369264422892467931606956681505510589039775922231797583146962230544,2394658755651790345576782378744409626555558394831838483,169747596196652240120671406765220070277860686271458962414947,11503440549039736865057431888659921356002316601615374770935678279012,94236185083590617118936012900248912380154928491264544478347909010201957,1742416543987134599365168437053393128660326,93643066261941188665144148815335029135587834060235012608197200858848616,417602706449460565409283800115640503713567578250214663212201843338428273273523565927788,15175076990786925,995358191357626127555950,576414167305527414603870466802523509,576414167304315092601760240004046200,419787071856282456351014832762122670629726301129031829381680144833245755921819813120311385632467652239918041094241723552035500096510050922818366617149886123397298279316587650532,51806990137273529932045570446527921345467704010247393387623996664756593674755874294,95981249644111948747747812069853104102243087152245105092282403074673520703551617415778494263149466268259500942618334342122465460849176851574937866767090516598270,567164952753232323010875665369112063]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 688358966140120237761821523136746730510127647769965301871069762600396233906495689729374490521924108985478870217195674988093904946828038117177527545262127144954530118105037778654979172436927708389431663432255690407207647641823521824005203861163235585442783457848682121375311898065157416044162167750526012285641698662154822496508063850071373088540052601793565680796576075795551684696807990741878462027364748939302610485364781142109771558715930822358960198512221972707706928869429364708721436441627904987237888351296921481910976771990513173107929003712887893354744034381484286075736127766340604515579967364684312195812248719648534030124324148185500838519918950921090321651566289752612521965123951070028702659798057751631243949861306926147336448641982324373724653386982132958942821938537047084074577104016528865111374231035086214470557042061252535338561641299520573253469507597620931470600549053635812741793797732985755201192464855427964305174605613225498211698670536565283225238339490152860720975718930658372219507399969061629565870582772523950651538081218558278137682679020922446094690291604170538287703621836093403701079596729751467093489540869888240515039715975356312764235950520076754423727628958230882170159386801793386918618085244255362552065910120976982106439055860368724347288829691826662747705076077160387553148362337530323800371601167368369285242593627947641520273467732718447685097358445851023450192306525673048845306456591223531577880011864228756698784318118532555032796058707589149737622618089722719037153809065758426698814341517312279444277403115665810366359648814954480953922134472845679030554930898078910366097302545017053829849026394552391644939848384416723466729709111154689457017886265698436402645981567825500216577984573473514397019837220448204388714859608433171789179844774299870156086233886565615509491357246040538604420055160970448514463846007937036910100824800805687978744011954638343640529467701570915410892392318023303134075905992225749230114642766356221165150961556254974314700173156883798068378206671803144870409701285446188955751890649505008266142676911462045949209135819738556150907192758121695736814441311555454097424447728423553786754177775027279683906949832134636554720371936179199795326639086261760188961977066478560175648294336797538789134022061745293685407381970931146124994668517391138811985856857941355846899301178523066854325439869642620986445711056077726338644643875587368231221485632183964853270283348006603600151665151121498704229884500614735452618318071126790493378998036412066177703476144730487134651827358311557379682389488520934091977497020673549918060888328819580254456858435748269372013445233572379829700185989348712825192483628872687610207004130101577130583018465957846588618058560462940134731757940083751247077919112857913008)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [37078542594655460998596040481578714,8536047980341835442569944797,763581590287761978826359781677965532507590694787725290207478827306954198208785104076387711821771722191970696795791016692688655877302399867466757469295393388602957823]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 6585573432926044906386510892456742974017586351520080975988894970422079668590113552676712350394212364324176659371825587057708507692094336355254641438858040869807671958235356301261091338773363218768344587408555129737579685805914570442982607308406522915584053749922298661559914649665722196223901213576485819510432961503021960375232007450839179271018977196203754024300958489164729734507119221751551522369496492263304936921247347664149307173477469022705246880587302446365226301785062874966965375180555366809096748623374867450858894235661189530723721330052272573589518120848848429802080565005163428336061476787403244185883208439614440752556153889855067450431131474623055714098783410731142023695577857159613163320803310028074354074196108076738686645106514014334755299434608773847094739959622990649534699859524276558795656123328506112065610377386541148256545188320236037895436092752598338678234708522325973207796859172779133737926260590151608492495645931274189659659312540656178449544035337894363101661383715765139093762655680729739482497125942189405579018173733780536241722406579985277916009343616576147066116820535227033478403153439583739941652062409454827259388891319579100005235748763017259247616351909125918863445522073704465918560011764759732274758420637296070795951309942736924228825227418874960553500464429640888407397290724301248412018909340560508945302750571507863132728188448888851447822793874139204774600881512356908315350191382758115396494411887550938773988923281532707738506557768403772355994282822942907629985913136785186797194565610640866913798457999880236771288793581583504282525872117798022730890386949336010566894885724460169834151914684470179682509260181187131374829460140048386906500740860760961018514339325879262588194831324178352078379915826881859517517903214249369505635929654102180404956706232636061394358947702782573521857047120993699742922893091593311732847536366020521406619718872217496083998944694079240276316646101614975276571596708096074023917231436828174570453928273635201427130755762225746457110520647170373253575672411098012571294746548316721929152436606591443616300660398508541812994456556166924307630978025191259635653109523791966911100858045183001508800877943932773494546652859402198645916400131146285849003927929382894885096771656637136551628685807810048433728350125198282066789806698185228665734959135971203156922451996762182209992504258710686562046822458900035291096229259718363570108514487567998828186970392658095301074113577132563972493035820607435794677086607660146496121234384637040193374832360063275257340764881757026692933330293633491993070245567275759005166357354474700652520520577298629668270386424941881125509835844035456890264152666963576711753292665454891743650570729465)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [148458741796,122296565148254543928,1392033866180749577619225436033344370532564088906849038145712332744992642991695947282469181576769001403893371446111892590886069051460,135573839942,84776730019711454914702035512877163176652828844103,127161046494980153417,1051739115552189626392650,8398524109233535368553406540,8345329897430965788102205517,126372767029025153102,297674348734314108140807616336554097478564159567,38682441475266792854423040603865357403103321,128386126751916302444,8451413137669663191098040431,1041729071504341245632629,121503834854666346615,126764681347112181880,123918058929422540922,4971874301383395579727426822267,124314230557874659452,8451413137669733559842218110,244591987909763624186192053007472304260,127161042247548444805,68800059097207241285037682958471,88066000728069408861265608118170708138271052144784,303082807363423605350829432214898614418,69235813985132034476676201390228,8533844405090736984523907226,1870148247707,41945271053836209382297112546189469,15122317612916894,271180767299596173564473761249782145207,70581075010332608579074835456187,1392033866180749577619225436033344370532564091891031312455280749565979917976129282081191889056178093967240590665032190521381054685373,20589403074207529472151292857833917951619998830137352385,15623750214066372,69235813991036703948119510982864,4736615763168766612058005986942802567378,38052217102712429733446032191791316,14730843690868949,135576199382,69235815202176403069772645081305,69235818830280045900932190642396,549169008486529847832570688017604839,147387621608,14590089022251241,15623756119843050,129132830955,679528484558416112003433817416777509577858674813739248,329669233399475295934678516137870139636,334986226591506927531424716490396049654,285804709538530755002259443106014765307,14827588903346435,127596536656289440008,249914985150582943811691784691282256138,19715303693885518870080348889796616168854800650140229907,2462921061469408071349604361029284936403878695510292,2463368236012129007404838435252088081348796614811950,1038482426519775446147377,1798197322047,1804102902080,1785849225537,1051739561584473791111490,576495316749756603471949587488776533,20182243343722920945369385205991978233274294221957865855,37484250259842012524943799266419074,1845984665988,1038482372476579113148805,1845986107782,20179921358421184814077945683694106730606387797474517385,1857798709642,42269611266746657269405941041078672,1031663868564554741031316,271180036934751020713509114522490380701,1031694024579704590016928,2308641085631612934034811810755975228694948,36843219267795362675362925625846749074661812,99063210421,294727840996886766618170547903805557081420964282,8451637450077511537241465278,14836409692430783,69927251863552292394157164569025,311059554541992192645243296406311117254,294727710328457868977800577967956303282427765196,64551321932034152465048713404882,6385568164164132403720240246891864717219396118666950644685402773321000813699579,106550753803287281115645,4333295112552882097006221561446306783743]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 14245776755521617091236410365093015524311203817165355379398229090944278235007051869145213379471294907403588388226700829219504781122961540981681904692276086090904187510206171484132591857542990081808552409983463566214057476417356426755752629139957903669747787922942333010156403999076139199788315169593909512663827064545344616143670007868006483631242043385704637787602395139274555729510453120031069570282846649158090579412720300136028313784867248743292603353738456415004379529774848816869296982533409266012067399287891965327663034395686261726231584406444094816346888778229123370307262319646842118375166026234976817622696516703339418290568782034085393292794401598053732029422736733829169506957885411762149160821970716405849543767454980470956361938230100366315580703046710076030073030896741003116876108730520967444384582341847462999386739576002367875893690670512497546812010713766832223060292608036006893244903618796632939334403881719237909345064912207342745450239698814413550514042312247950533429055714392115231727546537524061061754807047151714493847735750482036225897683560720304973634106683767819132975614507841856270840316362756275886713353703896650533137391677766996145745630689021234675252407663171926743001608904380398741375844801579101772982884093648884403455800964545531999954667650922974051992895365192302231119246834622792050004213774786645036624259091061972518093855972597708670858600514993008057778262344421010157992063095238135273950453698740186698538860608565352841288410530914585849452834043507696276345054994179771137006873212534906693275427796334589814200893914208084912501208798368808780135278902317897627983556992131714162478889536030768103777568460347469343746644241269586190705807142379756346023430354765833696199615042265310914570101181743467094932445490010030204093830127485292561774295495104488233546194046793344522607646360620437475335162391892607782497273484163232819098714333814701875842115864613953071691315536233047497994016852520191924417024680052921445199752143832009867773738039428287090084326850386222590556294497931061248299313052898985568921412820330480221431503843271678779600861937842445585821382346983361931347105345136636987551783474844286462929203991498402186566490977354200258221433888057334050682712613253644282441621247885436322241708518975032624610241462817640570099711107134102561511281548217628950824716250498024805472984102284423199612995764920712267645821926685576935921430779901941442335380501591646511550338463473348105454997829007145772484427391135729910546269297250608069679621427282580073481346413121234507602642113510335214745342775508589331919396433856216030122509608731761100814298290036794603193247416807730377986205768356009003432376137248954760446415698662279678614331188383678880437168962645115277798323795204582337735115951439298826266436464028703552596950107797707301793359403292718647380660126440107464890282297106913607061857799769194244071621026982197683503970604695049793920050913638629770790357485532635921731698001068215905171295240688545955133014323625721036021318194020153012209880757709092509189857765771905903762644376522302368861972251815345294869836512216133014827342301433564041604789354842703790636)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [528966688544052990357204779376157184,2463369707861312110425965776609494076140656009519617,528804429267223776993690056063558150,2463367968397736124991567964250965247118198108693001,536268356001367591709825789839122958,528966688544052990357134410631979544,128386078372599276058,124314375698778890824,2480178047126387023455218945900208417988051520823909,4338039321449963725856814867046,4337971620718603565688125334119,274454940333379726998610542,37971137029051781328765050830299759,148459987574,123918058931033350776,4912455596463784758257938604665,303467979844908465599128190,69235813991036703948121926902399,165314110323284307486723002315347092219219832030778297000576,8451637449356935600889209473,150883199098559647361244460374883934850,38682441475266792854423040459743572257481347,27585869709377320450984302746444422,30506536735829361033118351235916423,40891873363221060489675868710019721,37970849813664483375029323816411786,29857420399141067405525622757696139,36997413008230420575052420924678796,3941811461496542637806823088782,25962742118342495460176383590802063,3307908778618033211142551577234,3307889435804919377075756278419,3644650234838908665829292253845,3248480404358026903089244676758,3644650234838872628229737816727,3644650234838908665822849802904,3307908780684086572791647117977,3723878398533908756916214702746,3723869935610413541557664490139,4991683760158784831759117460124,4991683760158820886948710458013,3723878398533908756920509670046,4516266421989107470946063884959,4516285765982812925730270487200,4753961791930654664802058642081,4753999269073784576075503772322,4753999269073820604872522736291,4753999269073820613670763242148,4991675297235325671585865278117,3723878398533872701730916672166,4575694797429831507103957066407,4575714140242945341170752365224,4575714142308998702820923482793,4753999269073820613668615758506,4753999269073820613670764815019,4912455596463820795851050590892,27585275498158020602459598824809133,82950254462697279297294167165133973337140950114990,10883961594388411895531333902915021234911191728,1762224022197,1774036624054,1810011366071,1810548302520,1834173506233,1881960850106,1894310388411,5486784809631421341623958741692,44785719597174923942692205560668861,44461201043516497215909049540092606,44786076203709068153779755927020223,45435113311025921607346067968172736,42999599746691952033254819246711489,42837340469862738669863241236423362,4736716620114328340358944851130610754243,342953480047288922475410613373931758276,352258076017783333585737262795894170309,578212002633638396551788109022765766,38803245693227757678421519636638503999546055,2918428407213271075427887035313955492242120,5397653126802873961831221797578,44217990394058842542234905365324492,44218168734806821381909232891011790,7883151592712914041070691025,346276550036751212157670131024632619731,2836760639152245844196677129530331121492693,138791592662,41944914447302065171209562179838680,43893293574614250444038526504084186,359576944572955039761373216648038556380,150605374173,5556109451831402637018309698271,45515886342906384077954306606965473,142549754594,43080907650892724086363831092519652,43081085991640702926038158618206950,144160367335,43567507215594198805125342282719977,43567685481380364176538565123384043,147387556588,5437267208060006130627993772782,148458939119,5476881289317138299424765747953,45029346254945352744076045538370291,45029465118952888198867122942452469,140940976886,142014456567,42918648374063510722972253082231545,126332283006326481658,69235813992955435547764557423357,20449310455469747498121462584957283719874838875707908863,124314472455802135296,127989809983096890113,8615846824533484254498005762,118693294010553803523,119053577582696932101,123125280256248849159,36843219267795729181776880734129774940726027,20581011483265365818241010338130263375210319290977854221,554523564621893003380777224298439439,20581013675517821814595387643657513335078564312935146257,124710789224084611860,125539504332078916374,125539552713275220760,4586521565253371375722615702271308931867,127125013299914679069,127989761602974458654,118296880485785019170,119053577583770805028,119089610778836280102,120710959421247791911,7991968198422224904444125993,2446561502400708388580451456533089154010647420314411,120674974607915557677,120711007802981032751,543652193074331871110774166021546801,36472992052585609469737219363277668569785141,3049092192575986951805936803254530429002551,2967424424514961720574726897470906058253114,2989202495997901782236382872346539223786301,3010980567480841843898038847222172389319488,3021869603222311874728866834659988972086083,2308641085631612934034369088898206199456580,7879798859867561728193733447,281815159004980933183323050765440000840,281815159004980933183323050757386937161,281815159004980932740529128797250003786,281811264752620426047860531181550576459,25962128096456232452716146101068621,25962752021863695240988312292729679,25962752021863695186934120842273617,25962752021862809743218582783796051,25962752021863695240988311486997333,3149471793893482829642153796438,28396621437383982880448229996864344,38782482959815115313539482408297306,40729594281769365617581106337096540,40729594281769217737377141439013725,40729564567581497429406656335913823,4912454387537766925862673228641,3005544026357473576047363135114132470997859,2967432401262328468139465179081774431314792,346277929379259589648127793932678800235,343619473387689757902320179812118111086,352924069358184169012646829234080523121,356911753345538916631358250414921556852,3021877579969678622293605116270857345147767,351594841362399253139743022173800178554,528966668737012359719339208074208126,528966688544052988321452403479159682,10750244229500660261384961928487635270782690179,730416145139295399929084812394907570286338637953082245,84776730019711454914702050021020106358311085155207,1327738125577743312779859290998268757343849352314044088030700429,5566508748943100929109324459474396632894875589267488351121,7991961705168306560635380626,1327738125676517439437231033822146593078146623914470633015190422,227086119329023653512808891022901596577868764444211141050299165698130995946404,2447661063330048512720323292452462393105861922890662,19721992341941682805469672339437155862404489917728138156,8533844406189608695457751985,8262787652649976369115898802,8262774666142148477591561139,3383846868002769154979769491789345500660137820256661285864217176548281,576495772311708179106422151288791994,6141343851360133896503157656727496664767694309008421528525393380199993721332671,294727497991595566068328188764628870408226055105,1807661689774316348168214275873845123883972,1051738321682768973374412,8424816769656296485252342734,568949567110239497726448377653208015,6181147382035461338680010182824233133092255866237235472413956924702713859646416,8478009210553279853588751315,2554350861391875654152300898329884454935702467027929,64551321932034152465048713405404,69909257002875334939249959609310,8615847119681389467405231071,68344497162750221343874805244898,7965372125988961606546858979,317876058045839865010221306329915910777189344228,2496254565137026955555459479060087531204266778797029,2528404791258961304851631939311562766457294918099944,20853406162713365319780503333169018030812220006555821046,68998129505411795862654979417087]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1799339213585255582615747100491213268159588227243460114359076159434524774637310200100072551239126010411409190746015073436169684163653756742659905565470416542427617974607430863170929870493404363713249845364251428592757477686377303464592588911972237275915379082069201655428318315516956560883475442588664022766663846357240555514481119799836645896144962589942523923612467385127152705848279233872907818450778842929077424820191913511581790696260501296177389320074087760061768286039326307100564396510630079047458435448525091645057963080088430863861499317285723963092460782822819785967628043920816130753091032599912394282307915511717269530889889306156029629598571215291472541950566653644584428075878509837110005940668683731279823517873956196285576327050501687539423758111398010895876507302149474460463926683342510260349966445997678770881090426296100151929148211817342360264017574705935615050516413979532797562554923626087535203754975095653919415356974087208224666968000917656003051994760846572558794626674980225290204495673545322332342437191171743749291591544481828124079141762257397438108216914844844194936025743625954905561174939109000330420441498670207498082572487653230072449360824487317182927763824893271383956162829109618726685765822825458118565742123155758702722239967959900664658695071359229140750002974474016199859282381651644238228445800589377194229187159039735973576391190462452911320502358232419942848809317710399291155566873563806038886349848083092170418874193111901158371772495594126434271025757804803595006089191909617132596864490533079284727732378593318220618230921484651693257323289083072125017914158450780292398808700736676333739188814062952127237826011525450459644291010954344600285512982785003881077370220492351132118368033842270418731621157383313280574613608432075102212601479760665871687712859345896854001953261344769764304616578922675476887438294994439007930021093259914757107605634561711464759662025978233910570723746880868508820203027935034386377238629772381910387265288087415855014421434925189412015945076968243808540037138552746466973936279342040564318448881295623142093188943341142095813560881015394909333705403088019848428422726001471593122400683584148445686403534037664925432337288255325161962219964672814393949589521262856979827209341127167583680035870615553845283181867908048571078640196878127832455767486273859700751662445054332347178490145774575866089283185314610684341508547934025247951454296824878339682390236789393028734042054296203294975430351596900265108203232996634198908070655262088183661906960267525176062434671587187066944220811912035546596524727555680456019148512195911385426746975225082266002289541501602341057940137384796672043941509357177660302317265555011140012884971472156142502775539433298544560533612817546828538734722968703507735529808390697098099752736271363361215135379835013518840068714925530361836171510684269972282329022242696566966352784246197007003337911484823790973713865187418769029419524153277010850831977418425399822037820495873240400381224094177108719610914734853194577213715374188565131702032617117039359333288053985311939771349631251305748536709612518914488660163011494488991127823177171564671282521634969877779054680473019245700011713879644809197223735763320523511746606301401193192628042730073292351521551375673976195529154665019905112058787924990760802310261844121219761083769124793710510108052563254957503156923749932507770062568246809167484733684201944091382607382633460853630836900325896940809981380582589050276113588808557285775001806662811258654491802733993114939533110520562256627685789916840648133788274530669400236824943537093955526340832735854582490690916091269251016830488974741130414547602262743761579233704568411418528532)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [565232676908339335781865885956940804,165332871432365451564684941305585397709162430101485902734349,528804350034225114711421344706307086,7965365632212632336587400210,20054209199227553594273880350515387361955861205444830230,1051739150345117590463512,65252272845513889497166174069788,8534839054684247048303485984,65252272841234244674155075642402,4379005904080484620377037738366309278755,7989543853420790799844025381,4736713131391332170481079675160967390246,294851344444254284824846961162718391932029084715,300738741176666369334212390786697559369607914541,857411727762561814590796659363316056285594255651556475044760986671,281811264752620426047860531173229077552,5517642517301966728059692296844162063531939482030020764732,11317825545709041448804864616639590988359678888223094439633221690431,70580908382810644895949970023491,169727544830055051460647041215066535220357011297858205361226,4722649634814009722271933780220228707404,40242836246231324307301269732041805,40242836246231324307301269463540814,559878120758468183801602772959044692,1393962083591657975272665940582864705299542,559878120776602071095822210579637337,281816538684202956582497904739791152218,3010980567156293577258751758876491555906652,2308629782568823617723482925987616550823005,8424816769656296485252342878,8478009210553350222332929121,93281828535586750171189678548685110963814028737007094283108870080537702,420274534271377243191186840304056909985976257128637519233164193709387279239615912977511,51297048954965043616548484523655236409438589189580443487691326381548813580027143277,35502558575447011871031264880881769170183280,4333295112612308055039073065625939190897,124710547331526501492,124710498953014879349,766340221607835545585900110838484698430331395510215799,35498353562033210068550038496152346094150777,1041729107541934894621818,7965372125466544049503446139,1048517509358860717892732,69909257002875335211928843461758,1327893502873184906148781245700821669083687278591882826380059776,162077407919496846952233910601652842746594961856949131519108,576495772315336434556851234006443141,8507248038050211569595917448,38803245693227757678421519348375142499001482,8507248038050141200851739798,38803245693227757678420338630653635521324184,162831233692358643883218695065281761889749250420021991825774297144929732290648504128368893491311934383901567292639272092329943047471025982328700773533,1051739150345126180398239,6447142319150858909399628435975629517950908339986335366589624984773392699860142,694494991807790821156140226281227604784756183474119857,567244099596145945448374876422087863,10125600088190162515357003677597290469053801656,124710595710038123706,19876851765526515703873993046262867019926611583480854393933716165216093389709445495771038852319372081005317856097932340576568310946363145732597000,8533844848983537250784552202,19721992341941900602135886924655322919983420502758761739,2604337348567827428574917052485071349235388896388367,123125280257859659028,36997363477330665144080502691767575,3544840308598977146423064248666688519806291622941008504917940895191609658182859605932549409,5496763295006520285603437225250,1354808666516445528244534307616977230412156633074309179174397223,21522520623581709029627196636444670371210343462894473991219004300374536090086823514282918531350046868795362598665509220972090926235293180672189770,52822234310781544925448019328092446705115690643845730207322285922620519686730786126,1845983225169,8369173125208409307160061267,68560266232999867395110442214741,82948916053143509981292812075308981021340789220695,21268923138627950267276329494016416511377334763762230620,8524415509204765276198234914866231974192696719942237298669299559510921100154083185955193512550429483515880020996367770,694494991450978897979650256016656112422382399378433435,721433389496457629376796836004068331404790378974684573,1309861528508219086112880831505665932816460311896257952368141727,38067225435891838160488710591369944214873505,93417811408918123979434689190932542963826744190868643346524658308094121834582570157609239819035125092079333408698368161216504521949024724442,36467510310570391955236606095553901751281128,6462399352950843610500241782146759839895916472420142636383953041660643865876431404322524462978484525808379472942786243046248580495970395695465629664465415780820920149503]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2234789821330988975221564360325879782759502910148108442546988895111141188337813540390899637747641682169849932008599268440830416014257181647865376567815009625194294595938153485314460478916273815499080800705420368367827325763299404858488586657841692587638119719142924250388456566596057373008813052304104758815949184762180844920482958550128598606127570130138761062582920778245312246075643640658004935089208511544119431410750619478397939805964733160707686412200232011569428272885135868615009432118787981861638217722493560967100285850558892415019545617897128719403152287977294309735491517772329163611156937200730325081762471692947534252087490979876661843083982730692705663878359665211265935976716691921231642950985611722876626431204226315431829077897157261667663542194855788241535577934229290544864168622563758131401255460873953861778388535887958463993718352019287138480581198064975637139466947902199274568947550104943597427360140669163779713863614285592290756013071961751453581463691758433442922493764244868298015963672364088442982317278446284084796701148645204054964513797330562085960274543295248973963996619220212976803445682960338208667433530201534041713484907003457198902643302962918074246895087758236247542183945275943521258903271546664532410960830552716860259918807238717667973037433978023840301499766415825188550511031540581506757101464836357102804775295981861484059978136355552676325536552903868671678149166284742246522986462092901358032897353563668028961643857266590536425078652115947327775757127972553574047453026036196910148118156736807321086057413366619122483744992740375673894688988541172543529748403107141189229902504179587145814492209871043493217061549521279642054592237627210780521373937997263691784004797027551596488388105635100721773112925339138693044964118034904592705922064513580381653632856419048909951555002492769050325996807791858617102418168099964387248251151074044942592095746465139762365836331013556135408462697859925952995650418748858150311115498564747461496885940853370691668750203501356113141109617785389445957366275381753492619131121631768903077167899609952925632026938936886767838989112324788225693812412930891576225173282504769294363009521250503308060622415390714234266590143925199208214657878986409399887090319734797369172340773793564597006721503164272179714263831983161330709401466410591964302134825251137225695657644132321329595444857140147885296526889354843246202581155114577829022105467444101685220391791586995832883366573962456807808253222075810331656066640478289723489116435493380390145341271490895579430428287240853330165253867590456443766939899599410601463555316557745152061853693671287971591239589505672728611261020372699577195250369259369603661297846142323819040840744288104257726443899654445093235367506117149678988057049540332028416346940252863642234350156538490717999521032940147722092188651333002211729202985526875428237021557343969733299719318818312816090555551459404076853216094437103497165955961023998956136863635793758376306327443742967062531182553)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [29039353690265400672568648303792317026510450238933232117378431659783934586014931877899677509144,1392033866180749594858805674179383262386128026744638721312751642193964764015174071109901265791261495350435764486261697362079682504250,329669314529093158654852810641228867131,4585639426092480403277681796668,51297048954965043606675457179728000156508774094236340457794910302303618861877012035,308768000409546273543840592496211931698878588489,30506011845625926320801134388356682,51303043912110558136314535890401183149545290489037310170398001776821727819984905804,4692071856823952525224060317288225384021,307787725939031870797081562267364207701066950231,319035490701515105785146853529234712241,20721706229928632769135362788915068366131907546857350835,578212478032840907416926284342535863,766340221607808317678741907752102808027208518245131971,570911811031784087796875900380325574,38803245692984348953718776664379711219476289,570911811031785120832558426624698200,38390554510805857813007251456447160808109926427549100810591023632650651433517355826542505658686470187911067568529559442807825992099686,118693197253530560359,2967432401262328474184094277154920304846696,2308641085631187082661297712012173678782314,2459867189058455203321776482875071275960181437025478030479510010599447927690417051800554985456290262466332376248244717431789071128732675188592,721433390388487437318021761665497062310762222609246065,6261846796260351678350472271230950822370588494340960453448884943456086444320632,303082401695420864911396062368702244732,317868653633804803570082687012907479300544931713,237863106239577372666401625788917310293921202262927231431814123905544684100526235089952308560242580,70581019603985004606720223258519,3544842931317586663358511115319789628867690686765339618315220651142851275363470859785316249,88065599412657157875705361722293005713809916307354,2426374460642913637805263624568011788871128118336528417852137940301444117585547329908145867158650374161761579591863111599011345292253462636447,317706100406807843828518506391665485728,177990380623527674921724787182861022207503074496763683123922288746807489502953643185904698799472425670718245495097572869799271805804067879281640974267,11391492407305896451288183440732132285619158667153734767846791161792,570977825789833797331625842996750273,8533845291507447745933617091,127005341600894991654205673333695477576739058997130484175468112514949240711189366546768178799562721464712013764,6262558921670171588690512164620234873002671283645514003424801447666043085498309,70581019604872646338391249364980,29573046788405746239764759775440928136265285847598078908226282513378794272575317531785193863022986978874833079265821111707164840614350082621600287853103562970159081981890413652932143103]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 178032152860681641876929150034044121232903636210192706315989093033552866128146534549607558214135515285144138200587243838451448636676269540022971968374421424670657289400932642019717951252683691480408072080823563952959316818385152027389437706653974730059385640561282876257359937371568829365001320086644860562442868498524743412277036114688306587231159413993334367454475147605076138325496603049476123694974818004131914838833607442075563148957487139126448315739699874409732414485038913310565094295736925713957120716526535742624414925215013901560227062644214834045548280071127667011959179466701198302819343622661462257964409456736628385802407560359917171130760228276656567217925136709416108948495083540566058598921288634074282715235903869243010141983512978639677823443904997933574455202980977626418973897654768019463205432869913489989511964815075137789845128114645547491211073716977189402949567224041713450588218158437343494065080706827542891305004707985374761483261791200840389290278046247419363171776122637300045800171759884452455892061043624766276849095199728057153655792907247366342765885499920982874783366207856039850715024371004988756937496483381629407506713354751933209068951941833255364034706010454915600016963326882440305184059351148665526515423625635637155088355234994298433031158441479466562624861097498734528238037210170603917309840678968211524978852351827553999362667094968128936152781708964600755763112906124480777108284207613628343897004920874063985411784025006091810310689120141035070366660786010523554485392997578109067916678515059352393773621066300925909707368756617856187892035685713089940401631843911441769022950858800936251021454281540650166719378191821890983120969780039153422048693602804982653717432578943886834826321207569455801174035565067812291907980623490078111273282741365222908450143541623873331390692588448910154052001357579250053201638497196328771346211067980535981667522210833691931466054350922802776745041946121382451570356234428039543299980671136254585285227577215642549314308081011724936527970441793931260883989087497049664639207874634011383507816002684665282933519890288047877163587516217108890095986738563109834790719611541126080558719873960436547053796769935478652289906135988541709890395930467985847356017044185576034192186420515854887812704142036670415847344013303307277931572805110318932729028851643890090798752408468774851708809961481454113869649877713611333306902138011912062052411349234336112442673660650964659024731689255382693953293187956887341266656159149860825477494601303170480709055401610989935839682703072134511513589674331809947234448870778567634629924026819756567554391631873348884527097103610123510738919964946495177127027748311544579106376156050051564221353305716125402522733616304872663143625583587395626087632353813556834442668257634935017246305482724870134726366136461015899903114770748642645090913127749593249584998296093819146011085535787472651631400371606011046344373147016905520973176)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [764472524617940867196006162127572351606461848742227959025236162607258380352,68560266232999867324733376276764,169926009055267284528662802023850329018681895544510780563359460604805640663449931020031768553589574588861557965587263849802869021,4736718648513749867438674265843366766879,69691377136631531492494957652259,68560266232999867324733376014628,6261846796260361551377816198467203752185683838443990349864964188650804594452777,1390563038001208061875342964171568098318275649685976319759853873,175401517386083552689561918865833988542398756399411,694494991450978897979650256016656112422419782773778740,721433389630262100567980574853282641040717931405912373,169926009055267284528662802023850395772351835097066294143605526499750092355546568134184278091709483840095344076564745897356929348,20179921358421184814077945683694106730606387797474519365,11391546193725311955200803144281409634499538848087033152165245987146,4391781955743035540142223644954990848333,311810386104683416773501146569926058254933207382,4753999269073820604871717431640,300704261041002509118614681617367629118920829273,40242836246226749388602029670443354,1363491687976698190085754198604856790509891507235257945918908764,3021869602897763608088399082635996689443166,20179921358510387794872068176260244733234128227401836906,281812643986190080376190481306280536428,8615833542823565050775153016,1363646776549388195427888856467337332260987527578525466869475709,528867088849924242708718820557695377,123125231877737228690,420274534030029909224781624163915702000881076339944852569612484858623578986676716939692,764474913589430763401230256365795663228901132240706998726136040337178732975,8451637450077722649916713400,765284293592228662093965682625180713016884083791431205792914244001219809817085504292466196017789642313028386524597049915798743092535909974911441,69909260629505039908664060520915,69907498015659915682935819315672,69235817621356081910089396627932,70580937397474190655024633326050,70580937397621764607614309738985,180786690877151461277678867228622465515,960866083157786908860118726081225886270143510274714094,306806014093868873568729236397474122205207636466,20457623115645009966107353310146720435391174235580901875,64551321932034152465048713406964,64551321932034152465048713406968,6261846796260341803716337422304074831115320409722618398639459390748160384150010,2579199288339713026758921670122583612676315926243838,2967419105412210899094883944179756536605183]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 210583598890239490733292014594449431146324956414963414829728930955995630221471749177287057394907406365179581264615437422437577674849707449667926879318864187501325341273080089587540922287219490909397285222296438178339910726054308503220149573035582043640610742647482035096376072378867075018478880717867554250627246502877338304776349593556972777079157744239621206507416465431977835831871151219265949098125715843066438867988022081651814889744763612803672822537279365900398892475547254067710197567049998535871522808650716225576443320196280264312735299656809444472080579700790700290066599418707688716558304784248177756841673344930798907509581790317893867551830249129501841388346949975284734790614162959888649678111765864120012132468998099659444583953047372863253934537228904729360946166608360507737300375905295770229061917033644344993370587158323627077403184117289470362878530071796595192690041304860229650858686128552900534116668220353189354539534851001819959747527908267436180387561715764875000129375739548323192994195627960175769356381971472110285504747321433931858763890765943712658329079789921418855280378525645651334990567968733729341336042085801689055638409500109536506983267501161234970349666179389210675760266416340916981567793439123388664713604573909926629721594782229433847162090518484587281637313152874698865699968642192196546828996037301880444070362497806794065669740234130911507963246413303190583274915570203610918570511772973093588288774283060474663322302916880010435833137749666546492563595254857882399121562331943708965842836593557950536479251526304989547924375556665630796276707192106263512388114162248088600202292366554647706730137503970250124383478143185081860309625732042841720344884144750862712099781240514242029434363565457870360329283080283545664673963195886914019341069000122012829724407595509752038945426857972340924155569896681798137502463429550563240367703888677746716608936214632866142934560041188447822592316797717469826216202227972793091106163237609521799603247951028376083941029782386904946298374267889074846202231566711454502519613074057071134666082863813646053465406303107154915859993880184364686552124769478018087623133093420873971175886121154684847254285053216768679371208384969458755377146931069062368545778276084948262663506499015233241327493858730899914739925554696982308707975182889602156666649514076808903798619691126564983100574141768427132688978018209958472674188609464580371350404379479100224992893664180811229088648602502643707200830473108720509747284364459693840776432812596936132522678642858845509754858439724618208744428554097931768025368013077465026885390397296600773112131070975937855562333436075515640914470240366564316977465175755172182297160141352301903293887536679946011792866244754896973850549320969837502103684464859090575420602025739586220596995276623594624770422097664184260514285671522921553783046517153055346723929269154008059649296667155133642928389565914677701255079697016433219738677149626189948158327158410114012215130880216112)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4511928703728337118676194852062971931151,165332871423230798716973915653541896503562826987042165074478,4685670064870314475499016640790231581466854080400409504378775711646275886038820716390899371154376779030089246011556142616416463610,294727508881296651782230207650188703675646585596,4736724327786591513478630894235364535037,8615837084598515163938794238,2497266305552106176286262426895249026196443083418370,4731700714089117065940997865744054764041368221904422197003763544748598502261126982429779830727911152050570892414075848616392633093,4762839094443012935946028884413630411101445396090771699556947641601204112651522192063529543296463500828031828865302548885956307720,64551312260037245448170477038352,8451637450077652281172536081,559878120757253355600389289494293269,4686188167727942224540816493176809113576165130894093474037497923879559506265947006708973045130045965442887277193501858401475472162,36150237397956239406466690341857168973120605856579884877295259782048996357036608190148781847533466729285322050140500445191155071691576,169926009055267283326208999643647716339267829988370222547009995563745866861316953595540747694910051535441625720675684990001982265,6100823422164700608732934751542673048075555161657756359114555224663920377703242,93547211823567016050057733042921903520351226276686,8151539913789796376506346321,4736722380605930410362078749169836010323,1048517509090578806647647,281815158975264327168581900466495171426,766338759793916995195297696270913834044454679795051367,4736724327756878534389499069343697644393,40242836246230734317731287641009041,572760915008339202055508137424530372,162077407919496757743802616433367504037268102279080517413833,162077407919496757743802616433367504037268102296672703458253,4671454717317448969627173001995222793598476952665108017734804996472608410153064977920989597756089849423191204736594921324934179790,38389494454014389375823625039118471756901887958241160270247985895431775988315398367758564092928479108648011573311769331492154775808975,39139175329457977965030068903173516058407990741280802071143944364756215161685182577440815883778428092894119579406261451468138023594960,294861819739838949280120990842162060450134338513,296142744764057513217775127280493928227804003177102416914802768134545378156843894293698820894994159446305358294175729048176924164221938642,38644596311984993332054406986330245670999114992049223925338915156377113812430241348665876738140095716275811979121845187074474083724243,4414224618741787434802746827569468041909880781609072655063678392534090069556753594501507599628229727848651428864987319542457936852,1661572035295557980846387144113765884101359461159361463977871155787753969764273878763715819655199859085027915581969333176225154171235047363947477,1707300773825577398298266009784564218658223691764805377320534587813516251094641539214696866086793979756314442893318063003795192877474621855738838,1682912113276233708990597281426805106894562768775235290204447424066443034385112120307506974656610448731628294993932073762424505567480182126783447,36405323009815354373547002459653674112074213970389129816146031366544737473157476152223005362027900509994869725356184752039356757289944,3061197268318434872257745161568310531050334542226247907154584669376870481664238834804663376218595789239924901622396481272138432621529,3111105322812609539730156616882886037712190409583012605507653301827933665204740096019382915528470301645677943419701745565059967462362,4823762012526722246825437399201930356504374050799104156034904014182489945343515108026891520581042793343485581923199702993368886235,39017177862751398119011056529333241548448594750007164971095372958388009624921399091153231604568058125762614894281511142855709112249308,313496019307292214507434080675321741201175348673848012565323134096958166442757264396332206400385623797168574616391750781428748640051112925,4414224618741787434802746827569468108663550721161628168643924458429034521248850231615660109166349637099890050679243260106710821854,319665597566037973105195476717000394654481284540707901399768891222243285523140286955115575378726924159000741544774986226455676574431816671,791474924502134732480840986056342851899132515139136552563485992693949088811575433952027035431294322928407086129221543016941686524370726373108394929519763343622122480,39025604444950567947985304516930545,4736712725574765744552140082931889712115,296142744764057513217767738201804885289845241933451712030559004632090151426780025609448060654930490726890780540501059595959193549666364404,93319399977775984765136374791959927274637629272123424028599649606675445,20721706229928632765811481404022545304457310263779437565,292764977961634760828176819486757406050760109055]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 149342506126914509584030123946113023434029832608352345469583022815559945701728350229968463302865708954558314230072301667696945147299226041046348134740828021410478708700487597427363031563777286036763334546029858358727873695475359329933135334032514176813510456165649524584999941588694121365664737897843906269802490305222551297850391213429570153421562564877603357613927982452221106705014807132150865872168527620216993183846152092123624371084484253551544789854697499003506523725625196752031621473529079513385512475479897701750056376089738967772226446205869669224253330701035651048554230126719756477993865829619178096401131812704320671104733473696097068948221889809618129552747608609991157679727969222736723511632087522257015803576159532198635735748837522613101551680474477553822482163364523620297741070824352723367928773228680731158187462845180601139067593070007367771111845579291328133834261409458147368405760332736255354739589928520749428896182344491320386994947614547837820894027297490177862329464553626494964636276186174631334407798273704659345090896506591477469916609986673602050253111519746686448500376102225242407703667037423417390868562362887933772884394908688613332297850284953400498666234683170888742416039819942591841788042648139326448799003737590913934308431993069096475342694658997042445945155142202350205792598803099005948746850116814360661788630193134211137853534743142497879903602242584617116334909830476502543987355843294009701537128314729621046319083659260429516554443223547872422200788007231921907527725552726480511689145571073314790974990272575073227818093692183828022398622251261999401399539375366757526897325054766105642688686820535143832359359716653408234840644243706338254917213924616541322253277724788015960698553338030464306124781297183020087206321036050640563654719976217849971997356344532624924225609966241361811330184199382989845592417083669324739056353703291465195010325520784186563296848062165802453033103131184746785400347905505953090775585014329271552129320711271736438151488696223564725199094577731545591006562945302472689709129604869699659339900554401419361520481491437620842034082599861227169429417815742198933880518875810009905516518657838492350661350484756121137423204469371165694561439099621785949400719511196224603251348953471006498777737199599033914719250470122511303022859042122086430342238194971043224054912438646895043767610231694591970483622099034903917479658986925038264079593584244281648927265732206141000291621575061804943574973459780223663608826819870883802504319986728508101711642390462415528352989312841555456947354003948767694594251518021907514149543489175562928009251001938007364688544382871553554395981969764872634948551774452052032267282541041686522710723025713879355993186345922586691122205095697286182885057978910105077662736925962963506884030712424401443131222434832236884759801729947987581883229286925642061965897261607512138755586953578165788792602722085609742552156620314672036954923004053552976141139392379802732859208101336376216900324843994678255005451821070991204667995373442240309472866422763925502824382993413737808156)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [4474470615513455531117085470846385548066249611616679642887488209861559874857303977846616416072421729983166585012530360923998759941,169926009055267284528662802023850329018681895544510780563359460604805640663449931020031768553589574588855512893533145754276834574,25962752089563983969351706162408727,29856974723800044570451421764791618,38385009171417616183288094628078874640703053553398349177440682673489422190901744575296425709874261908754872780062564725661260593605963,791565224436049186165731255167490216413795348265523970417646032604891454239861358405069699820754537511101317645897134337198840088658508136899786946331023057960938930,11793895430894713587773229813552563358284752083012302233375529521947297280947620822856680387866152623079629162137152436570079814473913651410304188171715456436,37148398488913968903655205626110567175217106728544685573685092805118476203211614413777038773623972707639963961882778134690804921380284,21107830109710349830385787452725337545667258701249872984918540836434356097640806462438044078647878845904300636050815765472545373341958452759604717,38944762012251705233226836992634351,1439845408248914351993638974771124099193894194484341352154013005480841621653914107550529681884918374813159641167594157276582368963635377135135511036407295]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 16218939508386438093530566357420365848495939636452791199691223775985510835873826844095600389184875145241731842220915122375736169318093353460079089891206647759143879089385861289409389721757149759395772656928746434166027435422622796728493165596270227356208209851771231410789365840008041465124999762313510206865580308235520409253636218384861720717160861977450809598388754911227013379236534346020982839402460646790008581385668909637233786844123470058839555515459580310231357393464405197490346742756243800588114421040568716621802085793633778048025504985190211113879053140808552824284825519326030839813584900023312201380285500008433484030329357114149907331898855303690530898918911151121024528785324631717648821137168747262921859502789161146354174964473545605277476708814097943568295088681510875042353040507395641928791926253728368405828692733655472690824637168808014004612018711118289895593798312152719326780293249195481070931568485966782504820578030720757736291491804343464491601704998927147350036514624717457888639956927986974181390586273668637980680104865774724028090082759591619262847279191015293135018100663847017012916615955553387303169254102970634472908044670719458874328208454001383918483858395832202753194089685569131326687192664285586248542462545385238580975915584537765953545701638562372497430492714138053055899728058833904057736546669807218757890930088188872438299953584358280854001103658378676399338310071380937587858405330872503552426619005775438275807754512726916581344409413753298343029133684920386007111291408192432840421525598919368830734849466740297884903035762280154815233793596662826643366563316564924219654151821681011107351303234420749911603824473126292860905814292744936228412935814839622525132027215554333768418325667269290425963016634309509237896702908982699501583514701306505241842918568178260479849595878818464230614087375098125026804954326164793189083155147515144609264774434569728771533545458222226426519360492951173205685839869489653128464909132703195014991092079776706208749099427338280231091429080849562994387465301713060548241196505174408625353521087228398350221104153095779903776487192162203691336685838456646765984857449113999220289840562034540381682305543431502522407392719174190452207420444264071306971272241345690917361041159093348096880087387879390687694294919484131061124592665325408725626423805753589512438836527783372518354820941075949611446057764199191403406448950364222582456121744866076858556374630309720993715842505105809329679514551975424835923807805504563063137090277615672711910583738586224138423334993815346337462021979647112704767407078581445871534090415185437237073991738652950206467066352061801569208014819698895705886183456797057065022193573501194254906598147980024208967938295581811368216739937072781222917498972176689401079224373421)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [34401264525766285732600836907085370,313496024868200792926011734834665618822130579076760750410131035714509389611186712526291672595169547686470880054107515338929748798871809612,5467051526318208909730596564561,2341312180540010392155246969108659447475795,1038482426398829167849044,528804429267223776993679060410412629,165332871423230798716973915653541896503562953134011756686934,11403657885235349120180978991194015297027729154593462447597170922418698141609134730703062473712419056704287138094040760684531237890666071,4912455596463226243725028273752,126764632968600563289,2836708798854504470285919526831812658703964,2814930727371564408624263551956179493170782,2923821084786264716932543426334345320836706,4912455596463262281318677261926,24665952808803056385212735564969915102562201191,38268557044595090142035855025793704226983889319848739227464527099926831975322294798214262628216694023390528429190099997450228058926703,323717199973947153065991320039919050872646067584300311384472641981446317789472863222874784118020787390478442001157360238833757204363980406,39143768241303865570744840652248183187886219544280243891105355390737204383901472386002644230435627426083474762986357503286049943694972,4823762012607420021147615442887457220159505801230720096163743105571989253109375566213128703726025768151901776943512577552433655426,4823762012526722246825437399201930356504374050799104156034904014182489945343473199467128819279842141117429927169954130900283403918,4823762012526722246825437399201930356504374050799104156034904014182490748910640897380272208010435022834705854357289941008321195667,1377629859613007761030332581270588246306462,41524357311828503497881665786438613883130658471508303560895097418179849890,11403613522520243187143225736567069007688474171600256434531968194745327409726051320196184379096457361355819950988781031546777373803392694,294816733640161526968879282057106862318121234103,294816733640161526968879282057106862318121234123,2447291717947036585194194205861564621424342316723919,975639840375724058138938211615598427847309740775984738560846789941545684984268754745422637442126810151381062580254412223334935961196601605730141,323717205519965445807767081541805956100922160383337941138608680303228150988165341567242575724197008397690766011750829420021144728209829727,319628721047598008170885843511347136022510077087992663014764693167599481345013763016017258712440974808676820769011056152949996344949452640,4594962609056791723744992088108092106620144933778406517934958351844426422488220291345831562504351802588233130066615222889091280741,21038361724870503410903034035570908135148093113617545587018139978275832552573970426178992547562337923814953001748581329950181566866815801595375464,4333295112612308055039073065625939193711,94163184648241646610095190994131940113785228235511991248129043760102918384602764505632386336682647004251034807235509227402191695013084245881,19784816082781873857364925118647912934232802124405780347,1392044698161444144815453436421392288355785362866171202640216669604667590066817578638233913784872128833402690068055764145178562113409,4824311515542867532675926009340754409336551404769040766979099939434977312707131226395398466921556616062439951603252326467320786818,379773598976148625455249626033145275248393549900181465789798110514532163771025282881495471974450153952379841332079079876634718083,4333295112612308055039073065625939193732,39516258407114720821043703925373768330946581888385181805787109458324414584290007567925668779412165400447655969163065023796886368268169,39516258408436893282571350380370230176599144701601930638074498015376566862983757701638694189430297350492593075977505157841843292057485,37646328268534197470704856251757218299669921727663463801290512005457965104958440380171183481129250728465419962170075055013254786035606,307408744990639420021305653367775283767465432627796530192274179865923913710310416099471212016538499164645851513280341457134660621862809495,374358228479818908932635535829740814890119258737338074041418267583644231529217420336495521962528006338908374123170088525406252952,375035149791860123497962297105166372434903545132693498009965747950005223059443403154620515714018274790592307524283712444309811097,1692056744103588592850883220029875341356600043607136983299317797809010450667360224924971186108679829091962333853444650034604643380906339663458202,37901430126504801426935638198968992213767148761471527456381441266403302929073283361078496126340867336093220367980150910595574093950875,379773598976148625455249626033145275248393549900181465789798110514532163771025282881495471974450153952379841332079079876634718108,368942857983489192410021445626336354531844967574494682293038424652756299287409557791495571950605858725436906914261097174177787805,308397479019809179554957092186827780868505668130310951568735175531270968470417719940455986452112357384103183253481258961669107286146133919,2526392148130276798914208497963180487237470957939787312121590626543429921507616753378831272133025626331285445605822652948839713112902441480096,2543510653764886932400426172286558770030567919266695027077340283714532338021263501269009723759436185827372524514693433971530356085853931024289,30506001939687760614737651921858469,2651891211198645040152434361659851184800756150929048962082252003256473766504793507705847044658588591122274101961001707222611802346293762830280,40242836246231324685605836648918986,39516262470130190912673684922462715051900856355519549547971431431549479143961324295821056828423767947547812009404274386539860849700815,4823762012526722246825437399201930356504374050799104156034904014182489945343473199467128819279842141117429927170098246088359260122,40891863462119040783928672781086684,2836760639152245844197414999293279503560669,11792270192557795207087466797681550511017757057863454924183810552305167633847937146815476643678690650231033922644963319200177867245397671473532431221987061727,2706087566719680980634855198963308071858144,39516258407775837313781101781418314868566373661773525955110216796091918067709351910402382843605108140052877791129913945816819933753315,329669314529127012267150881179784622052,38268557044347194153739511801186735986471600179913087471352921642695088677094392626500645873532248069475635197372253292940844299562990,313496035959558473909417215493380892336574078748672530915900224377250410999068473657097372000343172857914916649869402450014885187845992439,313496052594899552058272960836389497940823733629750739674273510361275593158236510359177318344228159433959506853711522919519685986947805177,4671454717327538348845155249168302732723584006337046810467885942711802817028121098720482108225061001394262992864621718440503259130,24309206231140994731761874490338382261711122428,4671454717327538348845155249168302732723584006337046810467885942711802817028121098720482108225061001394262992864621718440503259133,4671454717478842052639310049343454246708135483348553009266473257916724263700424670323031396972891783813021068925319169923281432574,21038361725143079023192663102786342876762831386334974843024185754147692059185032630872391387926059055245534177943324867581784357268600292726910975]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 6098662942887854998097160022515210664353070362954113089906698765336604505153635375784906150004589451947686911248821615005544284490443875010553169976876389715069193164535969798174223885965852422172690827508843878036188951722216664215799820190976342212982380850876136703973102818511031630295735628322062765095854900520086327204129125928939820096689887280918471990711208195620791247555745759891372048249740053499292895834937439169536611093107707903193116136004256389306289766582781178445832596393512331659348277477389713668318486617821055860281639855081528268129563736251444336984415566950460798197264515338375644572970655758181467422323170593318701273151084189833282251893184018721734652087904038448911808223345465387089429001796651457329657870641019462364574248618529689081554779160286934012415449250567372977661485546856366545084730202663052002303462496028709953079561816655654275245896167016997077959387850414954787646482280192301008671425556743629370881166628112581209173748167400288192494144498263683315708399678863968791798703772354443371230924822074086821472619874192155918641857778551900070596501944303687056057023691390393986162131971299411538572312032566404500726029254720283666649794810071636995104809090369189704000190532951029204678747064216837629480449220856962701394639066959333009562005420680764590377407894765388165618453617046958607439842822061825848157989328767663397119811007194549173421460898014193975934436895676630798146691738101640885358671915167007949655922896843777917886597340469365672292437782532697265887492630849273656254476114510954855131048656816827735715672025159030141196724330889739465386354004296858134693382742821320177252795326511320749041611305530918532684459397788484405066375151714249255479587947654714362947422870995281258454970711371783596170619678524922141926982448557542584588397038142966017698750717401026816841444526851281269930938909390708324904585951766844443193549760641097247725660365836850122939588572325995956577605055425481047150484326833304230298773507526543500505689808665707070661588451180957788709632313897048035873095797604549103958719100913903096507498069509853149456303608115283986997709324920871592682091944644053405499786751483693820872148814799332419261620937505989618709617406991764773851287841303737112261031031320347070343336903905105568163789409940224004035020452366644591771576363877016617376987056124287463382159717294258920834085833821241898784401086376197949463528585469331574662215067756244031489765858949107123394416362608829896447384832649799330357647087589905375811733183048235113174572484058587800555034733688923453579497676649642786350423919081080748268371462184944487846968142538097571771217459790136913913224216531461025387947534437005126294140192948334777595453920183549522128911220691685863586534244480600252047615521146191248285020476435484287196788458585055783738378763013610505144685682598149563161870685183646359415639299795081138929538862474695509630435917392603014652829026484228256355182029407456846047211659222303080321589730104451472420807385503598906376554837889998482458335407462463217)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [38268557045999834075715133298566524256553527779484099178763624690906710668695224008427740136287091742457197154691726384269702283243524,4391782442520866027782313832883161247750,35498353562520027586880086589658481832341511,212686864563100137416446630164515631115,24309140885626566414948165253271219629915746316,39516260439448906958955942571021234875600849656169182267896567419827655149922257315586688378242495172151743869286828040164763095904269,4753999269073784558470430502963,38803245693227757678422257218138090881069111,3005544026357473582090368649492814261760361,39394260941812884908703969457328616240148721232086680708282839400636246919664308011381969745165372411164737986342056234432265791320440,2814966616771087183193542832953711172333945,4823762012526722246825547505054549876598198299082779077093777098744524734461991906313392428777330588024359738799761255034295267706,8589247504806682855256207739,39394261618982092938214878008696859906218555156308727819818413405348358224990899496881568133140988197326523860774995808813979116089724,69691377136633296910143003406717,69691375925493147428529279971710,38313243082525698025324901408893797280100735,39516258406618908645993983174262213480483832224146261246237933684263870385159109990912021302834665678828490743755230668643889104138624,39516262470130110217364994706569288304426731261398476744665405518314703185856432400582868802136435771130522005097042014565736701342081,11539962343646340625543556831699903780032312388462310697330803499220542175317688047276525090564910846910023119330802556380949804786758018,1425322149944022248945698095590302110761477262040394430304545956825555031294124214430575221935126677280431419823939456149344925888899,975640957345266723129153587127929756158202944285889767892719083825194283062676930813697463543900130082034302453009883289084108485385058049438084,39516259762444720833250893559560431014727303171911659104549883054375771214534991892690229441941686943732270723462429946758099579810181,20742921027254306936550519407525999206318370008656856875783885267705981507083736073507810934674779876418629844655480521208292,570911791224741243513593725497487846,37901415234235936520215201010220932851501163507170829637054133221835242987259618389456497376478334550187283321445326410869358215672295,11539962343644605333427025395192735081589696296223053741939451092402582317173151905645479162725477663763017089394188237575087652213993960,1392039281716711667357742914114405749312105889146457650860342691086527354479777975225062695768828362460637169356322255099490954490346,1392044697087207997074265528204609153772464163437620494252091070888983761994138349320326880598942466424423446059422850697163943555574,2559600137342486059618093866248498320519404903743957458136193402684533900954048374253643327669451913152470411458775555771545522144364730626559]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 19042269809018925837277316054004725415713119364264435433778038470122187949325877285448301863580181840791330282804019525017977514185132973596769664328058681697193034264985048034395864072272579075001103155634711633901704100861701600205003545100537645359964002840250528312607515298517001121982339623341010943479131558729015911299546412927468185736734482771001962165735163400481011243389588348054063723007558078168487526373941139504598463737963174743831903770190759608496066497148438120329244730923669144500937760885600722160238076662768274683186666137149309847833210915155493933128700148555850819416591126721662626650043002231604617673294707474487204834806275235712500586294199028378956577803110127102244023198220723881832045903581736243814014245442452460940846235608844234564222080738202126833390872776217836354624149851527964099881557938628770388550387892879480248732219466995232704030646235919275118089782345338085577754804423697527967988174805304350806484751601499460121261153902599265387795497223546855582955538889249088846055783802042974095986986136339493134216967885595574200776110382385456027450936703552155311910016132228467147073675315184720088778546041222359731194820344275194566208276351007727233327260571758373344260919162639842504340538231053809797396740408236673704160696511763616599805704138600000365262700739726634448991809397947462781685674554580179704785977034719938488493794913207699162482634349858633403766106179803129477815642427466052517777948675057756392820132547880668828412184356194760837606766541017787290869990341856329022755250874467982960294853776826859287223569390535531242434020908814279224965777817115317476594925405797457027731821004404627794113936882044733707938353700687902403655179800261374518721754474117972886998604511706766908076085788492906768645610077524588734604075123885923794028119766706306495245038109103789426347053909561068338976674234837947751428820005201130697036525907557826382978067497770705105645917694516623547406568441084755275512981079750513873808069974463079957127598380516024009872063024005539671232184809456845506147526465761338624456678386290590133154133362568789069656188601228088264180184789825190043916902826572269920187971752630396398360334157895801556472402904039535380187653290507845070783989268065393098094948105580262468971430215581154479009997114156328917113075911601528172184255779769528571427299675726410033137304255424588236657700633662664257026114711229685733485818523539200701537864351938507824968677612512368271018157398380482806895019595649649059287003691487233591175861913739946049915260084034398521963521249906092950810384774577197603327359734103229473185370958667766596822279651278325959064889613555867195409278330116563156867668044714121167124262463523968346774455653998582033184624495747675285581429947071822250389619288626518995525638646067359564196978764449971903157123777777820696850128106910914089431585268763087388664)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [4671454717327538348845155249168302732723584006337046810467885942711802817028121098720482108225061001394262992864621718440503259733,38268559077094540272145656188156847209054452972250064809069851608551075561409725785218699895495632362007917824354196432841724724884319,4671454717398146743949094155916706772583041362275749703240560023140766158808529432135005109640715366523016761692947195799133074272,231292310602771865527204297749222959056220050883928037863934915268141251910440239686398288248690467787974440679057637130742268280319270768100719887698537942823328658277,316585083884871457014467470298655008338778447728461863662669030161698332852393746709560283840719660352900541639267366050529791938895393658,11403541431752700539856694771985157083402765040771328511633659901548840859643786425865664551383658649558213810173950350627612826072626045,93417811408918122822506043572102406827235451213998723167302941920726766372613488802347090193595008694732912512582382317784017328154601436071,765278711061857262161969508942662916728712816345077540186545943063022063186681342785313331318412909364654925014140443771937175261468730209711020,20742921027254307046656372026812465373445780027877224432008056099090071638344354686955657677601324650322464077208927539934125,4671454717327538348845155249168302732723584006337046810467885942711802817028121098720482108225061001394262992864621718440503260078,36654863282286227710909059736226551098537429162358418540661998756988668442598670121979041749500430518473326165865607210176925262787503,765278711061857262161969508942662916728712816345077540186546003771424945461624613655438754252860224085860603674300584267361217739555028835873712,765278711061857262161969508942662916728712816345077540186545700088598307206932127527542733945916338246940985153186732034605143381453102970418097,765278711061857262161969508942662916728712816345077540186546003771424945240714809018497919553378741939868645393500482891074979602227642872476594,765278711061857262161969508942662916728712816345077540186545700214593671560080369891433986490117409935231468477117914868789084957380623793763251,93417811408918122822506043572102406827235451213998723167302941904441405544428667270179599740820974370258542266894984085628420075904787657652,765278711061857262161969508942662916728712816345077540186546003771432183350733318093513494790250685511925106361460878326649249429957414068794293,93417811408918122822506043572102406827235451213998723167302978976004905194161566988183873887809076383326100549173562165102083505621982884790,11403541431752700539856694771985157083402765040771328511633664425781606107794160365096828487657838007478258508479146934160356098269361079,4809430484629430246464919443841628700458974186950831832451783210404555163940610621689527632605348185285235825829357025648533681080,37148398487839732755914167914522191479724798569924206256507872212654609365488007081332282326848369472948373936760748325934960639849401,36659137365433644044502312638695254752003578525851299835063419823253947662887257433426960656021419023987234560661824124038787629167546,37897019305252352768003045265296179535531165261923178048059438485716899503086580798754838461390959118980060236585431831111768582763451,45780657933576675231684850720845480002690900942780497404890508600836622155555922698934312071020248614577589727927453670814652,4565710882679911614943979666266663599760198334525023962893175502102997869414577073010168767824710464708234990699744357606364394433,4474470615513455531116828581082342663395682270795705388264404145140218315746907973874394744812064272274575946948569760839132885954,39022723879969903747031370508021686689958072588208368398745569141545998969744945663394211562723033493861473438506167730188896578941891,39022727264576605172360036981791819405215045461981581394285060152965300593067031039681753357849898926229186369545912178780179301249988,46359081906268142755767776615374154662540755040374243471764576296701727222887695126531352630154999488819232038449349109330885,11403541431752700539856694771985157083402765040771328511633659902432399198353154221008337440511053757899341348243039108063244735148569542,1392033866180749577619225436033344370532564091891031312455281302002286571892647425787923590658833445114402700342719944521079062639559,36654863282286227710909059736226551098537429162358418540661998756988668442598326807057465700440994775437547563144360467425541606192072,36654863282286227710909059736226551098537429162358418540661998756988668442598326807057465700440994775437547563144360467425541606192073,11403541431752700539856694771985157083402765040771328511633661711904757270758121665830094844708893506519355281393901789727988853657154506,36654863282286227710909059736226551098537429162358418540661998756988668442598326807057465700440994775437547561934991835881150854837195,46359081906268142755767776615374154662540755040374243471764576296701727222887695126531352630154999488819232038449349109330892,2568159390231886632518449594046069795659248418440634421713177695307466203433538177439799760722161859577959902236294098945249782100551002076109,45698025937477894156815861307341383622712350357409962252479927501427321431651383780706163419715284203971640826424325751026638,11403541431752700539856694771985157083402765040771328511633664425781848753900602324021615008870165611434005085458299992924845591704482767,316585083884871457014467470298655008338778447728461863662669030162029603180611314622825194367051722239229353001531974678555553916346545105,38268557044760354134233417542509380664400185204466064346960393647047834995777476037557680296665302590303829924230433416473847997248466,38268557045421470626970815398553927202019976977854408496283500984815338479196820380034394360858245329909051746197282338493781562733523,2568159662857417131618240239011671750217000573982335638818749890638230410278538418335074979585657420511521933697648923933295347657455517676501,21038426477887670147046629720262891231628116688678022964998495034273277483706687818751389437103793217696099013110769800568452036134632481372615645,300276640008488777407767017359167906599218619698040164685103093817251171881765493399595142163508441438737681178596852658930948045971502049,1676260544810931056515026775153643837512777406735627236,24264604741408547612135159996686886344465265641,39021679390385424152957071315373705054666470434300334979562100379340702310291806433399313257370258698897057183812596072843214569190378,546034762315597302488546760074644964392836144776000310098548484424743204673634533652146247071274790422992239427863880067560429,2568173200228653751781064557008175573913889844627997463581813365952256978066896453548017628564298070871849151506119578136851491102773313909744,2568159390159791126361152258991153117489423741728076933343001507479324532940531376012331610596229423348427912232619157962385765569778736542710,4626619092268315342792061500939360049635147928102816164805319651639792251606060518713973594998902341694701137895502953537962357757,21038473740076038040151259556242592671178614733647683731354371633041748345307371960629611664484909499432893176399718813034304776311182006818026495]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 152271270967690399354824091844423217854997492600556832341213640885765132293411489713169166667489365290447285914872326800481253964093532656134852934534007269350857703301189043304829446419689294353687334918186175159989814072731280895215362225498178032771523600476185650313117367508185394942783847706245034387179255751628102463716217018383024503188776433464350459775287762852611867530197707541643965320484411107707296552872759883629053858409993619598026677406476539358053787053699572071813154955275253585134715255514107365348393994588143851508901869074962699233266692876893766398312788550386724756715553828877306220371261577174868459614158830514392788190945810815755905144227235008076981866534130703034607917906513150753154248846226403541899187397166702793829053803290321691321442797125178204287483478116278743148392135910275888393908588148912309194108969575614659359237763804127101147385461896239245158918610151327296214936677890685693435207708779388346666558697423506333831238544582807592107174218997513168238885111170232598489466753183423218385973927004174384910926422239466335621406977158467680425102808758057681081743818166644086744088579553603559507935967159843395732421084751769895232319059236037919387417029799045232733645634545131747279734109258054426542858382451652634184161861210096801090435128701348809132187050169786393124072540697497766640018480350482737288939105764517733210251977349298284150073326721024592540311130598857052475264885094371223838551365019291260943491094827090731873867787370944580486598353453443490499812130805192311171499943756008539011876228361156522620790124749826941911662435895523265131613482444454809801748661551550333241185624330741791791968470518354314161463674093883645247900942114692680251804787325760515401500263613530769163991241080761904496652521763595929493965195446437377676334337291712427989739105671036371246029085763202912729420107126888620220909277128371910679031425810089740181592033491697000036793386683252268323081100831684583534469002680014682686652941568763502347111163482538917264470448950393608790760259807809960379701475557265991639550018591205049717361062280489345992287805108749935328515898890640044737592945859035261001862795054335421618639885857167321957506424099356656812432847850450974133203459707445225386458308282851977365211901806402517667917228918930511942644145512590577345885623561006905802628718727573637419012935694140163718914948684643127379481295320361152704295819775434977650766454740576856867967784239023065865345873312995743875681840858997797903609271366393157444203734240797592150717521508755568167184533717565116312377860110093230624090066638755691472143082326655910068270485211470986819056016681415617007180842290521809911749323344723849322619455394502926939944442806761026076284541306944174978832642383800034249501172910598755457982616350383175538456188249882710751868905601870556748694556113394396239074823222778931347997017162500886394062374249241491925091158382403479902275010617212731081784738691932022096246214222922953713852635770956342151765355193625704200914495958922282586838285783737467667944)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [538845778655003348974944681099788579334702243848763751838827928776134041693939647766297314407742886700274684997091751046001976,538763146658904567900075691686284482954723693263393216686417347676724740970035108848069165756437922289668736095588623126214143]
def s19 := Replay.carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 30581071054895884200770458387177399941975633845315336370652557009822227722590294834712048840119664737871489250427438299641820418108828186075193850754605924625256592786036392173798269130998267373927705937421175432741553411114105671156334021249445642902368675108842364447499828468153460980320686471150095435586257207747552358438206532921776817678124859976046090086916862831729070200879490138331760932290009530795664167937834551266407390772854147405132755435914281060736603215287643962321286403719927066871183205978089350548233791872539966291645420730877263770466324257070994019090139616003404868107206805970769416520361923649889145107521552868087058303161937144234833822470253923500119467909048734191839225768386194064035540395803427058433293888153127599136977089409614125945613579923477832584554539624030532324895362328285443019293477846393091159503836784565820503711988039846880398943858707080562211131642600580633882223856673659744736332493673906719382162746846462216618814806641243267439571464139729221997053170634130088247544738500097984902782015029489680586331788258612030219123713245339352969922687491929035387428976548441657179446973174335135133884557917187267614611524637754669512359406816716755958467649486324223447799976143149273666337723202005187351373025072235505069963684886622991891664891023666741795380321981989376984076169247101730785966951426449420726550004344591097845816577490812879695394230269164969824645820640346083769989390696751295333785593137974203199574498899698260325462948357352161746170622953278951790901424336705521531971590606234825008067416976654552682188334691896109465738419085321245342126670793534521669372518182506005975562014248140967673878926722612282060228345798033005834855514661199254060896876293395963908498871375508754488393571385810522799158918662001467568922948694080109477071502936585092889784046432236261178404493488053189623630362445670988052875115415260427540399432595351891836264933810792837768850397615951744634410186922464132248831131029452428159692290838864716891641901150287523887463410572862588279586989193898321612187383644241615747388088802225582050279134103577868592766281978725142389902396206640229932720207231062075015720208300471200633679457654175067174179779366178666687618284277309416179920805855131399078740825945849640689182242838652274353789722284371772489888851863047811482419316997020492817502415576470568721243898472654640053248285506273211402721825942853451452705785893900372509992814978887977736655012973956254925642239290451529358138018795922730945783417936017509505798893062781023662196693732580283976270336043332312637898649098003027576971075570494561589450401936824398124552006644401368858743492604645316996899619503200416978064097872355071529607994569447310954305844100777498694070109377455720158467061682683463341261161020436789754408386612864310020429982387373317486262987715819081921182948006142067396408)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2532094851959754264715639576085494573876647504022969428579528084021112441362000539959248069965138881898295194586108245504]
def s20 := Replay.carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 1 s19 13824 (Replay.Compact.unpack 1 13824 54496)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503058265649200513485228020994076021185874138712098377995058753105297992 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 13824
  rw [show get s20 13824 = 3618503058265649200513485228020994076021185874138712098377995058753105297992 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503058265649200513485228020994076021185874138712098377995058753105297992)
    (b1 : f 1 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b23 : f 23 = false)
    (b26 : f 26 = true)
    (b29 : f 29 = false)
    (b32 : f 32 = true)
    (b38 : f 38 = true)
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
    (b102 : f 102 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503058265649200513485228020994076021185874138712098377995058753105297992 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503058265649200513485228020994076021185874138712098377995058753105297992 : Nat).testBit z.val → z.val=3 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=46 ∨ z.val=53 ∨ z.val=58 ∨ z.val=65 ∨ z.val=77 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=134 ∨ z.val=138 ∨ z.val=144 ∨ z.val=146 ∨ z.val=153 ∨ z.val=155 ∨ z.val=156 ∨ z.val=169 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b20,b22,b23,b26,b29,b32,b38,b49,b51,b61,b65,b67,b69,b72,b73,b76,b77,b78,b84,b86,b90,b102,b112,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have b23 : plus l z d 23 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j16.mp (eq.mp a))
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
  have b32 : plus l z d 32 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j14.mpr trivial)
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j17.mpr trivial)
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
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b20 b22 b23 b26 b29 b32 b38 b49 b51 b61 b65 b67 b69 b72 b73 b76 b77 b78 b84 b86 b90 b102 b112 b113 b125
